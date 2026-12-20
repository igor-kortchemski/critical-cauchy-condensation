module

public import CriticalCauchyCondensation.Proofs.RichierProposition62.Generating
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccExplicitListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccExplicitGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccExplicitMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace RichierProposition62

/-- The real generating series of total tree size. -/
@[expose] def totalSizeGF (s : ℝ) : ℝ :=
  ∑' k : ℕ, (2 * RichierPartition.diskTerm k) * s ^ (2 * k + 1)

private theorem sizeCoeff_pos (k : ℕ) : 0 < 2 * RichierPartition.diskTerm k := by
  unfold RichierPartition.diskTerm
  push_cast
  positivity

private theorem sizeCoeff_hasSum :
    HasSum (fun k : ℕ => 2 * RichierPartition.diskTerm k) 1 := by
  simpa using RichierPartition.hasSum_diskTerm.mul_left (2 : ℝ)

private theorem totalSize_summable {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Summable (fun k : ℕ => (2 * RichierPartition.diskTerm k) * s ^ (2 * k + 1)) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (sizeCoeff_pos k).le (pow_nonneg hs0 _))
    (fun k => mul_le_of_le_one_right (sizeCoeff_pos k).le (pow_le_one₀ hs0 hs1))
    sizeCoeff_hasSum.summable

theorem ofReal_totalSizeGF {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ENNReal.ofReal (totalSizeGF s) = treeSeries (ENNReal.ofReal s) := by
  rw [totalSizeGF, ENNReal.ofReal_tsum_of_nonneg
    (fun k => mul_nonneg (sizeCoeff_pos k).le (pow_nonneg hs0 _))
    (totalSize_summable hs0 hs1), treeSeries_eq_disk]
  apply tsum_congr
  intro k
  rw [ENNReal.ofReal_mul (sizeCoeff_pos k).le, ENNReal.ofReal_pow hs0]

theorem totalSizeGF_one : totalSizeGF 1 = 1 := by
  simpa only [totalSizeGF, one_pow, mul_one] using sizeCoeff_hasSum.tsum_eq

theorem totalSizeGF_strictMono : StrictMonoOn totalSizeGF (Icc 0 1) := by
  intro x hx y hy hxy
  unfold totalSizeGF
  apply Summable.tsum_lt_tsum (i := 0)
  · intro k
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy.le _) (sizeCoeff_pos k).le
  · simpa only [Nat.mul_zero, zero_add, pow_one] using
      mul_lt_mul_of_pos_left hxy (sizeCoeff_pos 0)
  · exact totalSize_summable hx.1 hx.2
  · exact totalSize_summable hy.1 hy.2

theorem totalSizeGF_mem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : totalSizeGF s ∈ Ioo (0 : ℝ) 1 := by
  have hz : totalSizeGF 0 = 0 := by simp [totalSizeGF]
  exact ⟨hz ▸ totalSizeGF_strictMono (by simp) ⟨hs.1.le, hs.2.le⟩ hs.1,
    totalSizeGF_one ▸ totalSizeGF_strictMono ⟨hs.1.le, hs.2.le⟩ (by simp) hs.2⟩

theorem continuousOn_totalSizeGF : ContinuousOn totalSizeGF (Icc 0 1) := by
  apply continuousOn_tsum (u := fun k : ℕ => 2 * RichierPartition.diskTerm k)
  · intro k
    exact (continuous_const.mul (continuous_id.pow _)).continuousOn
  · exact sizeCoeff_hasSum.summable
  · intro k s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sizeCoeff_pos k).le (pow_nonneg hs.1 _))]
    exact mul_le_of_le_one_right (sizeCoeff_pos k).le (pow_le_one₀ hs.1 hs.2)

/-- The closed logarithmic form of the total-size series on the unit interval. -/
theorem totalSizeGF_eq_log {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    totalSizeGF s = 1 / s - (1 - s ^ 2) / s ^ 2 *
      ((Real.log (1 + s) - Real.log (1 - s)) / 2) := by
  let A := (Real.log (1 + s) - Real.log (1 - s)) / 2
  let c : ℕ → ℝ := fun k => s ^ (2 * k + 1) / (2 * k + 1)
  have hc : HasSum c A := by
    convert (Real.hasSum_log_sub_log_of_abs_lt_one (show |s| < 1 by
      simpa only [abs_of_pos hs.1] using hs.2)).div_const 2 using 1
    funext k
    dsimp [c]
    ring
  have hc' : HasSum (fun k => c (k + 1)) (A - s) := by
    have hc0 : c 0 = s := by simp [c]
    have hadd := hc.summable.tsum_eq_zero_add
    rw [hc.tsum_eq, hc0] at hadd
    have hshift := ((summable_nat_add_iff (f := c) 1).2 hc.summable).hasSum
    convert hshift using 1
    linarith
  have h := hc.sub (hc'.div_const (s ^ 2))
  have he : (fun k => c k - c (k + 1) / s ^ 2) =
      fun k : ℕ => (2 * RichierPartition.diskTerm k) * s ^ (2 * k + 1) := by
    funext k
    have h₁ : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have h₃ : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
    unfold c RichierPartition.diskTerm
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
    push_cast
    field_simp [hs.1.ne', h₁, h₃]
    ring
  rw [he] at h
  rw [totalSizeGF, h.tsum_eq]
  change A - (A - s) / s ^ 2 = 1 / s - (1 - s ^ 2) / s ^ 2 * A
  field_simp [hs.1.ne']
  ring

end RichierProposition62

end CriticalCauchyCondensation

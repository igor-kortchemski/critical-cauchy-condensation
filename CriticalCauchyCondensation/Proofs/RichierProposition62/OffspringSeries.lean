module

public import CriticalCauchyCondensation.Proofs.RichierProposition62.BoundaryLimits
import BGW.Analysis.RegularVariation.GeneratingTauberianSeriesAux

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccOffspringSeriesListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccOffspringSeriesGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccOffspringSeriesMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace RichierProposition62

open scoped BigOperators Classical

/-- The probability of strictly more than `k` offspring. -/
@[expose] def offspringTail (k : ℕ) : ℝ := offspringPMF.toMeasure.real (Ici (k + 1))

theorem offspringTail_nonneg (k : ℕ) : 0 ≤ offspringTail k := ENNReal.toReal_nonneg

theorem offspringTail_le_one (k : ℕ) : offspringTail k ≤ 1 := by
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using
    (prob_le_one : offspringPMF.toMeasure (Ici (k + 1)) ≤ 1))

theorem offspringTail_antitone : Antitone offspringTail := by
  intro i j hij
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono
    (Ici_subset_Ici.mpr (Nat.succ_le_succ hij)))

private theorem ofReal_offspringTail (k : ℕ) :
    ENNReal.ofReal (offspringTail k) = ∑' m : ℕ, if k < m then offspringWeight m else 0 := by
  rw [offspringTail, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),
    PMF.toMeasure_apply_eq_tsum]
  simp only [Set.indicator, Set.mem_Ici, Nat.succ_le_iff, offspringPMF_apply]

/-- The ordinary generating function of the offspring tail. -/
@[expose] def tailGF (z : ℝ) : ℝ := ∑' k : ℕ, offspringTail k * z ^ k

/-- The derivative of the offspring tail series on the unit interval. -/
@[expose] def tailDerivative (z : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 1) * offspringTail (k + 1) * z ^ k

theorem hasDerivAt_tailGF {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt tailGF (tailDerivative z) z :=
  WienerHopfTauberian.hasDerivAt_coefficients
    (fun k => by simpa only [Real.norm_eq_abs, abs_of_nonneg (offspringTail_nonneg k)]
      using offspringTail_le_one k)
    (by simpa only [abs_of_pos hz.1] using hz.2)

private theorem tailSummable {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    Summable (fun k : ℕ => offspringTail k * z ^ k) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (offspringTail_nonneg k) (pow_nonneg hz.1.le _))
    (fun k => mul_le_of_le_one_left (pow_nonneg hz.1.le _) (offspringTail_le_one k))
    (summable_geometric_of_lt_one hz.1.le hz.2)

private theorem ofReal_realGF {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (BGW.StableTrees.Survival.realGF offspringPMF z) =
      ∑' k : ℕ, offspringWeight k * (ENNReal.ofReal z) ^ k := by
  have hp := ENNReal.hasSum_toReal (show (∑' k : ℕ, offspringPMF k) ≠ ∞ by simp)
  have hs : Summable (fun k : ℕ => (offspringPMF k).toReal * z ^ k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hz.1 _))
      (fun k => mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hz.1 hz.2))
      hp.summable
  rw [BGW.StableTrees.Survival.realGF, ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hz.1 _)) hs]
  apply tsum_congr
  intro k
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
    ENNReal.ofReal_pow hz.1, offspringPMF_apply]

private theorem realGF_nonneg {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ BGW.StableTrees.Survival.realGF offspringPMF z :=
  tsum_nonneg fun _k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hz _)

theorem totalSizeGF_root {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    totalSizeGF s = s * BGW.StableTrees.Survival.realGF offspringPMF (totalSizeGF s) := by
  have ht := totalSizeGF_mem hs
  apply (ENNReal.ofReal_eq_ofReal_iff ht.1.le (mul_nonneg hs.1.le (realGF_nonneg ht.1.le))).mp
  rw [ENNReal.ofReal_mul hs.1.le, ofReal_realGF ⟨ht.1.le, ht.2.le⟩,
    ofReal_totalSizeGF hs.1.le hs.2.le]
  exact treeSeries_root _

private theorem ofReal_tailGF {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (tailGF z) =
      ∑' m : ℕ, offspringWeight m * ENNReal.ofReal (∑ k ∈ Finset.range m, z ^ k) := by
  let Z := ENNReal.ofReal z
  rw [tailGF, ENNReal.ofReal_tsum_of_nonneg (fun k => by
    exact mul_nonneg (offspringTail_nonneg k) (pow_nonneg hz.1.le _)) (tailSummable hz)]
  calc
    _ = ∑' k : ℕ, ∑' m : ℕ, if k < m then offspringWeight m * Z ^ k else 0 := by
      apply tsum_congr
      intro k
      rw [ENNReal.ofReal_mul (offspringTail_nonneg k), ofReal_offspringTail,
        ENNReal.ofReal_pow hz.1.le, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun m => by split <;> simp_all [Z]
    _ = ∑' m : ℕ, ∑' k : ℕ, if k < m then offspringWeight m * Z ^ k else 0 := ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro m
      rw [tsum_eq_sum (s := Finset.range m)]
      · rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => pow_nonneg hz.1.le _), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [ite_eq_left (Finset.mem_range.mp hk), ENNReal.ofReal_pow hz.1.le]
      · intro k hk
        simp only [Finset.mem_range] at hk
        exact ite_eq_right hk

theorem realGF_add_tailGF {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    BGW.StableTrees.Survival.realGF offspringPMF z + (1 - z) * tailGF z = 1 := by
  have h₀ : 0 ≤ 1 - z := sub_nonneg.mpr hz.2.le
  have htail : 0 ≤ tailGF z :=
    tsum_nonneg fun k => mul_nonneg (offspringTail_nonneg k) (pow_nonneg hz.1.le _)
  apply (ENNReal.ofReal_eq_ofReal_iff
    (add_nonneg (realGF_nonneg hz.1.le) (mul_nonneg h₀ htail)) zero_le_one).mp
  rw [ENNReal.ofReal_one, ENNReal.ofReal_add (realGF_nonneg hz.1.le) (mul_nonneg h₀ htail),
    ENNReal.ofReal_mul h₀, ofReal_realGF ⟨hz.1.le, hz.2.le⟩, ofReal_tailGF hz,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← tsum_offspringWeight]
  apply tsum_congr
  intro m
  rw [mul_left_comm (ENNReal.ofReal (1 - z)), ← mul_add, ← ENNReal.ofReal_pow hz.1.le,
    ← ENNReal.ofReal_mul h₀, ← ENNReal.ofReal_add (pow_nonneg hz.1.le _)
      (mul_nonneg h₀ (Finset.sum_nonneg fun k _ => pow_nonneg hz.1.le _))]
  have hgeom := geom_sum_mul_neg z m
  rw [show z ^ m + (1 - z) * ∑ k ∈ Finset.range m, z ^ k = 1 by linarith,
    ENNReal.ofReal_one, mul_one]

theorem tailGF_comp_totalSizeGF {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    tailGF (totalSizeGF s) = 1 - (1 - s) * totalSizeGF s / (s * (1 - totalSizeGF s)) := by
  have h := realGF_add_tailGF (totalSizeGF_mem hs)
  have h' := totalSizeGF_root hs
  have hne := (totalSizeGF_mem hs).2.ne'
  field_simp [hs.1.ne', sub_ne_zero.mpr hne]
  linear_combination s * h + h'

end RichierProposition62

end CriticalCauchyCondensation

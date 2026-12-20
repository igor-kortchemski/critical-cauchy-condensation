module

public import CriticalCauchyCondensation.Proofs.RichierProposition62.TailLimits

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccRichierProposition62ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccRichierProposition62GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccRichierProposition62MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace RichierProposition62

open BGW.Multitype.TwoType

private theorem coe_leafWeight : ((2 / 3 : ℝ≥0) : ℝ≥0∞) = (2 / 3 : ℝ≥0∞) :=
  ENNReal.coe_div (p := 2) (r := 3) (by norm_num)

private theorem offspringWeight_degree (k : ℕ) :
    fillingPartition qStar (k + 1) * (perimeterTilt : ℝ≥0∞) ^ (k + 1) =
      ((2 / 3 : ℝ≥0) : ℝ≥0∞) ^ k * offspringPMF (k + 1) := by
  rw [coe_leafWeight, offspringPMF_apply, offspringWeight, rawDegree]
  symm
  calc
    _ = ((2 / 3 : ℝ≥0∞) * (3 / 2)) ^ (k + 1) *
        (perimeterTilt : ℝ≥0∞) ^ (k + 1) * fillingPartition qStar (k + 1) := by
      rw [mul_pow, mul_pow, pow_succ' (2 / 3 : ℝ≥0∞)]
      ring
    _ = _ := by rw [leafTilt_cancel, one_pow, one_mul, mul_comm]

/-- The scoop parameters for the corrected weights in Proposition 6.2. -/
def identification : Ric17ScoopIdentification qStar where
  a := 2 / 3
  b := 1 / 3
  μ := fun k => 3 * (offspringPMF (k + 1)).toNNReal
  ν := offspringPMF
  ρ := perimeterTilt
  a_pos := by norm_num
  ρ_pos := perimeterTilt_pos
  ν_zero := by rw [coe_leafWeight, offspringPMF_apply, offspringWeight, rawDegree]; simp
  offspring_eq := by
    intro k
    cases k with
    | zero =>
      rw [jsReducedOffspring, coe_leafWeight, offspringPMF_apply, offspringWeight, rawDegree]
      simp
    | succ k =>
      rw [jsReducedOffspring, ← mul_assoc, div_mul_cancel₀ _ (by norm_num)]
      simp only [one_mul, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  degree_eq := by
    intro p hp
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hp)
    simpa only [Nat.succ_sub_one] using offspringWeight_degree k
  finite_ae := finite_ae

end RichierProposition62

open RichierProposition62
/-- Richier, Proposition 6.2. -/
theorem richier_proposition62_qStar_proof :
    ∃ R : Ric17ScoopIdentification qStar, (1 / 6 : ℝ≥0) = R.ρ ^ 2 ∧
      Hμ R.ν (fun x => if x ≤ 2 then 1 else 1 / (Real.log x)^2) := by
  exact ⟨identification, perimeterTilt_sq.symm,
    ⟨offspringPMF_critical, slow_offspringSlowScale, offspringPMF_tail⟩⟩

end CriticalCauchyCondensation

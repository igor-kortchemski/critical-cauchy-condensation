module

public import CriticalCauchyCondensation.Defs
import all BGW.RandomMaps.ScoopLawAuxFree
import CriticalCauchyCondensation.Proofs.RichierPartition
import CriticalCauchyCondensation.Proofs.RichierProposition62

/-!
# Proof of Richier's identification of the boundary of Boltzmann maps

The corresponding statement in `CriticalCauchyCondensation.Statements` is proved by
the theorem of this module.
-/

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccRichierBoundaryLawListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccRichierBoundaryLawGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccRichierBoundaryLawMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

private theorem perimeter_tail_pos (k : ℕ) :
    0 < ric17FreePerimeterMeasure qStar (1 / 6) (atLeastPerimeterEvent k) := by
  have hSubset : perimeterEvent k ⊆ atLeastPerimeterEvent k := by
    rintro (_ | M) hM
    · simpa only [none_mem_atLeastPerimeterEvent] using (none_mem_perimeterEvent k).mp hM
    · exact (some_mem_atLeastPerimeterEvent k M).mpr ((some_mem_perimeterEvent k M).mp hM).ge
  apply lt_of_lt_of_le _ (measure_mono hSubset)
  rw [RichierProposition62.tilted_diskMass, ENNReal.ofReal_pos,
    RichierPartition.diskCandidate, RichierPartition.diskTerm]
  positivity

private theorem cond_smul_eq_of_finite {α : Type*} [MeasurableSpace α] (m : Measure α)
    (s : Set α) {c : ℝ≥0∞} (hc : c ≠ 0) (hcTop : c ≠ ∞)
    (hs : m s ≠ 0) (hsTop : m s ≠ ∞) :
    (c • m)[|s] = m[|s] := by
  have hInv : (c * m s)⁻¹ * c = (m s)⁻¹ := by
    apply (ENNReal.mul_right_inj hs hsTop).mp
    calc
      m s * ((c * m s)⁻¹ * c) = (c * m s)⁻¹ * (c * m s) := by ac_rfl
      _ = 1 := ENNReal.inv_mul_cancel (mul_ne_zero hc hs) (ENNReal.mul_ne_top hcTop hsTop)
      _ = m s * (m s)⁻¹ := (ENNReal.mul_inv_cancel hs hsTop).symm
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_smul, smul_smul, hInv]

/-- Corollary 3.7 and Lemma 4.1 (Richier). -/
theorem richier_qStar_boundary_law_proof :
    ∃ μ : PMF ℕ, Hμ μ (fun x => if x ≤ 2 then 1 else 1 / (Real.log x)^2) ∧
      ∀ k, IsProbabilityMeasure (mapAtLeast k) ∧
        (mapAtLeast k).map boundary = (treeAtLeast μ (2 * k + 1)).map contractedGH := by
  obtain ⟨R, hr, hμ⟩ := richier_proposition62_qStar_proof
  refine ⟨R.ν, hμ, fun k => ?_⟩
  have hPartition := ric17FreePerimeterPartition_eq_inv qStar (1 / 6) R hr
  let hAdmissible : Ric17FreePerimeterAdmissibility qStar (1 / 6) :=
    ⟨by rw [hPartition]; exact pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top),
      by rw [hPartition]; exact ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr R.a_pos.ne')⟩
  let m := ric17FreePerimeterMeasure qStar (1 / 6)
  let s := atLeastPerimeterEvent k
  have hs : m s ≠ 0 := (perimeter_tail_pos k).ne'
  have hsTop : m s ≠ ∞ := by
    apply ne_top_of_le_ne_top hAdmissible.partition_ne_top
    calc
      m s ≤ m univ := measure_mono (subset_univ _)
      _ = ric17FreePerimeterPartition qStar (1 / 6) := by
        simp [m, ric17FreePerimeterMeasure, ric17FreePerimeterPartition]
  refine ⟨cond_isProbabilityMeasure_of_finite hs hsTop, ?_⟩
  have hLaw :
      ric17FreePerimeterLaw qStar (1 / 6) hAdmissible = (R.a : ℝ≥0∞) • m := by
    rw [ric17FreePerimeterLaw, hPartition, inv_inv]
  have hLawMass : ric17FreePerimeterLaw qStar (1 / 6) hAdmissible s ≠ 0 := by
    rw [hLaw, Measure.smul_apply, smul_eq_mul]
    exact mul_ne_zero (ENNReal.coe_ne_zero.mpr R.a_pos.ne') hs
  have hCond : (ric17FreePerimeterLaw qStar (1 / 6) hAdmissible)[|s] = mapAtLeast k := by
    rw [hLaw, mapAtLeast]
    exact cond_smul_eq_of_finite m s (ENNReal.coe_ne_zero.mpr R.a_pos.ne')
      ENNReal.coe_ne_top hs hsTop
  have hTransport := ric17ScoopAtLeastPerimeterLaw qStar (1 / 6) hAdmissible R hr k hLawMass
  rw [hCond] at hTransport
  rw [treeAtLeast, tailPlaneTreeLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_from_top measurable_finiteTreeOrLeaf]
  exact hTransport

end CriticalCauchyCondensation

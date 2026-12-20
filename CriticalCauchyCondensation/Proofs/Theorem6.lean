module

public import CriticalCauchyCondensation.Proofs.Theorem6.Transfer
public import CriticalCauchyCondensation.Proofs.Theorem6.Limit

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccTheorem6ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTheorem6GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTheorem6MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

/-- Theorem 6 (`thm:degrees-tail`). -/
theorem theorem6_degrees_proof (hμ : Hμ μ L) (ha : IsNorming (stepLaw μ) a) (k : ℕ) :
    Weakly (fun n => (treeAtLeast μ n).map (degreeVector a (stepLaw μ) n k))
      (tailDegreeLimit k) := by
  have hμX := Theorem6.hμ_to_HX hμ
  let : IsProbabilityMeasure JLaw := isProbabilityMeasure_paretoMeasure one_pos one_pos
  let : IsProbabilityMeasure expOne := isProbabilityMeasure_expMeasure one_pos
  have hF : Measurable (fun z : ℝ × (Fin k → ℝ) => (z.1, rankedAtoms k z.1 z.2)) := by
    apply measurable_fst.prodMk
    apply measurable_pi_iff.mpr
    intro i
    unfold rankedAtoms
    fun_prop
  let R : ProbabilityMeasure (ℝ × (Fin k → ℝ)) :=
    ⟨tailDegreeLimit k, (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance⟩
  exact Theorem6.transfer_degrees (R := R) hμ ha k (Theorem6.threeBlock_degrees hμX ha k)

end CriticalCauchyCondensation

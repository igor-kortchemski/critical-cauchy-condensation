module

public import CriticalCauchyCondensation.Defs
public import CriticalCauchyCondensation.Proofs.RankedAtoms.Boxes

@[expose] public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccRankedAtomsListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccRankedAtomsGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccRankedAtomsMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

/-- Theorem 3 (`thm:degrees-local`) and Theorem 6 (`thm:degrees-tail`). -/
theorem ranked_atoms_poisson_proof {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → Measure (ℝ × ℝ)} {r : ℝ} (hr : 0 < r)
    (hξ : BGW.Probability.IsPoissonRandomMeasure P ξ (atomIntensity r)) (k : ℕ) :
    P.map (fun ω (i : Fin k) => atomRank (ξ ω) i) =
      (Measure.pi (fun _ : Fin k => expOne)).map (rankedAtoms k r) := by
  exact (RankedAtoms.Boxes.map_sourceRank hr hξ k).trans
    (RankedAtoms.Canonical.map_rank r k)

end CriticalCauchyCondensation

module

public import CriticalCauchyCondensation.Defs
import CriticalCauchyCondensation.Proofs.Theorem3.Bridge

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccTheorem3ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTheorem3GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTheorem3MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

/-- Theorem 3 (`thm:degrees-local`). -/
theorem theorem3_degrees_proof (hμ : HμLoc μ L) (ha : IsNorming (stepLaw μ) a) (k : ℕ) :
    Weakly (fun n => (treeExact μ n).map (degreeVector a (stepLaw μ) n k))
      (localDegreeLimit k) :=
  Theorem3.weakly_tree_residual hμ ha k

end CriticalCauchyCondensation

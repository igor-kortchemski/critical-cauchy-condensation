module

public import CriticalCauchyCondensation.Proofs.CauchyFunctionalLimit

/-!
# Proof of Theorem 27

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
local instance cccTheorem27ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTheorem27GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTheorem27MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

/-- Theorem 27 (`thm:dTVtail`). -/
theorem theorem27_meander_tv_proof (hν : HX ν L) (ha : IsNorming ν a) :
    Tendsto (fun n => tvDist ((meanderLaw ν n).map W) (νn ν a n)) atTop (𝓝 0) := by
  exact cauchyMeander_tv (CauchyFunctionalLimit.indexOneStepLaw hν) hν.centered
    hν.slow.pos hν.slow.measurable hν.slow.variation hν.tail ha

end CriticalCauchyCondensation

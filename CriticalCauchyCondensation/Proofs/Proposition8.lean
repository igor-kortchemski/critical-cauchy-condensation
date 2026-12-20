module

public import CriticalCauchyCondensation.Defs

import all BGW.Looptrees.TailTreeMaximum
import all BGW.Looptrees.TailTreeMaximumAux4

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccProposition8ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccProposition8GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccProposition8MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

private theorem stoppedWord_eq_treeWord_of_prefix {ω : Increments} {t : PlaneTree}
    (h : (List.range t.size).map ω = t.increments) : stoppedWord ω = treeWord t := by
  have hh := walkHitting_eq_size_of_increments h
  apply List.ext_getElem (by simp [stoppedWord, treeWord, hh])
  intro j hj _
  have hj' : j ≤ t.size := by
    simpa [stoppedWord, hh, Nat.lt_succ_iff] using hj
  simpa only [stoppedWord, treeWord, List.getElem_ofFn, PlaneTree.lukasiewicz] using
    TailTreeMaximumGeometry.walkPath_eq_sum_take_tailTreeMaximum h hj'

/-- Proposition 8 (`prop:GWRW`). -/
theorem proposition8_stopped_walk_proof (hc : IsCritical μ) (h0 : 0 < μ 0)
    (hbranch : μ 0 + μ 1 < 1) :
    (treeLaw μ).map treeWord = (walkLaw (stepLaw μ)).map stoppedWord := by
  have hm : LocallyFinite.offspringMean μ.toMeasure ≤ 1 := by
    rw [LocallyFinite.offspringMean_toMeasure]
    exact le_of_eq hc
  have hne : μ 1 ≠ 1 :=
    ((by simpa only [zero_add] using add_le_add_left h0.le (μ 1) :
      μ 1 ≤ μ 0 + μ 1).trans_lt hbranch).ne
  have hsize : StableTrees.Attraction.sizeGeEvent 0 = Set.univ := by
    ext T
    simp [StableTrees.Attraction.sizeGeEvent]
  have htail : (tailPlaneTreeLaw μ 0 : Measure PlaneTree) = treeLaw μ := by
    rw [tailPlaneTreeLaw, ProbabilityMeasure.toMeasure_map,
      DiscreteForest.tailTreeLaw_toMeasure μ 0 (by rw [hsize, measure_univ]; exact one_ne_zero),
      hsize, cond_univ, treeLaw]
  have hprefix : prefixEvent 0 = Set.univ := by
    ext ω
    simp [prefixEvent]
  have hwalk : (conditionedPathLaw (stepLaw μ) 0).toMeasure = walkLaw (stepLaw μ) := by
    rw [conditionedPathLaw_toMeasure _ (n := 0)
      (by rw [hprefix, measure_univ]; exact one_ne_zero),
      hprefix, cond_univ, walkLaw]
  have hlaw : (walkLaw (stepLaw μ)).map firstPassagePlaneTree = treeLaw μ := by
    simpa only [ProbabilityMeasure.toMeasure_map, hwalk, htail] using
      congrArg ProbabilityMeasure.toMeasure
        (map_firstPassagePlaneTree_conditionedPathLaw μ hm hne 0)
  rw [← hlaw, Measure.map_map (measurable_of_countable treeWord) measurable_firstPassagePlaneTree]
  apply Measure.map_congr
  filter_upwards [ae_walkHitting_lt_top_iid_stepLaw μ hm hne,
    ae_all_neg_one_le_iid_stepLaw μ] with ω hhit hskip
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hhit.ne
  have hs := size_firstPassagePlaneTree hk.symm (fun i _ => hskip i)
  have hi := increments_firstPassagePlaneTree hk.symm (fun i _ => hskip i)
  symm
  apply stoppedWord_eq_treeWord_of_prefix
  rw [hs]
  exact hi.symm

end CriticalCauchyCondensation

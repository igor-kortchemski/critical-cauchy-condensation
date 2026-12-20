module

public import CriticalCauchyCondensation.Defs
public import CriticalCauchyCondensation.Proofs.BergerLemma43
public import CriticalCauchyCondensation.Proofs.BergerLemma73
public import CriticalCauchyCondensation.Proofs.BergerEq723
public import CriticalCauchyCondensation.Proofs.CauchyFunctionalLimit
public import BGW.StableTrees.IndexOne.LadderTimes

/-!
# Proof of Proposition 12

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
local instance cccProposition12ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccProposition12GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccProposition12MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}

variable [IsProbabilityMeasure ν]

/-- Proposition 12 (`prop:laddertimes`). -/
theorem proposition12_ladder_asymptotics_proof (hν : HX ν L) (ha : IsNorming ν a) :
    ∃ Λ : ℝ → ℝ, Slow Λ ∧ Monotone Λ ∧
      Asymptotic atTop (entranceTail ν) (fun n => L |b ν a n| / |b ν a n| * Λ n) ∧
      Asymptotic atTop (weakLadderTail ν) (fun n => 1 / Λ n) ∧
      Asymptotic atTop (fun n => ∑ j ∈ Finset.range (n + 1), entranceTail ν j) (fun n => Λ n) := by
  have hs : IsIndexOneStepLaw ν := CauchyFunctionalLimit.indexOneStepLaw hν
  have hsv : SlowlyVarying (cauchyLambda ν) :=
    slowlyVarying_cauchyLambda hs hν.centered hν.slow.pos hν.slow.measurable
      hν.slow.variation hν.tail ha
  refine ⟨cauchyLambda ν, ⟨fun x _ => cauchyLambda_pos ν x,
    (monotone_cauchyLambda ν).measurable, hsv⟩, monotone_cauchyLambda ν, ?_, ?_, ?_⟩
  · simpa only [Asymptotic, entranceTail, div_mul_eq_mul_div] using
      cauchy_entrance_tail_asymp hs hν.centered hν.slow.pos hν.slow.measurable
        hν.slow.variation hν.tail ha
  · simpa only [Asymptotic, div_eq_mul_inv, one_mul, inv_inv] using
      cauchy_firstLadder_tail_asymp hs hν.centered hν.slow.pos hν.slow.measurable
        hν.slow.variation hν.tail ha
  · simpa only [Asymptotic, entranceTail] using
      cauchy_entranceTail_partialSum_asymp hs hν.centered hν.slow.pos hν.slow.measurable
        hν.slow.variation hν.tail ha

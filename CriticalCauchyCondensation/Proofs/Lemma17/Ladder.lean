module

public import CriticalCauchyCondensation.Proofs.Lemma17.Tail
public import CriticalCauchyCondensation.Proofs.Corollary14
public import CriticalCauchyCondensation.Proofs.BergerLemma43
public import BGW.StableTrees.IndexOne.BergerLocalLimit

import all BGW.StableTrees.IndexOne.LadderTimesAuxCenter

/-! Ladder-tail asymptotics from Corollary 14(iii). -/

public section
noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccLemma17LadderListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccLemma17LadderGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccLemma17LadderMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Lemma17

open BGW.StableTrees.IndexOne.LadderTimesAux
open BGW.StableTrees.IndexOne.ArmendarizLoulakisAux

private theorem hx17_ladder (hν : HXLoc ν L) : HX ν L := by
  have hlocal : Tendsto (fun k : ℕ => ν.real {z : ℤ | z = (k : ℤ)} /
      (L k / (k : ℝ) ^ 2)) atTop (𝓝 1) := by
    simpa only [Asymptotic, Set.ofPred_eq_eq_singleton] using hν.localMass
  exact ⟨hν.skipFree, hν.integrable, hν.centered, hν.slow,
    nonstrictTail_div_local_tendsto_one ν hν.slow.pos hν.slow.measurable
      hν.slow.variation hlocal⟩

private theorem numerator_ne_zero17 {f g : ℕ → ℝ}
    (h : Tendsto (fun n => f n / g n) atTop (𝓝 1)) : ∀ᶠ n in atTop, f n ≠ 0 := by
  filter_upwards [h.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn
  intro hf
  simp [hf] at hn

private theorem denominator_ne_zero17 {f g : ℕ → ℝ}
    (h : Tendsto (fun n => f n / g n) atTop (𝓝 1)) : ∀ᶠ n in atTop, g n ≠ 0 := by
  filter_upwards [h.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn
  intro hg
  simp [hg] at hn

/-- The ladder estimates after the exact entrance estimate has been established. -/
theorem ladder17_asymptotic (hν : HXLoc ν L) (ha : IsNorming ν a)
    (hatom : Asymptotic atTop (fun n : ℕ => (walkLaw ν).real {ω | ζ ω = n})
      (fun n => L |b ν a n| / (b ν a n)^2)) :
    Asymptotic atTop (weakLadderTail ν) (fun n => ellStar L |b ν a n|) ∧
    Asymptotic atTop (fun n => ellStar L |b ν a n|) (fun n => ellStar L (a n)) := by
  have hX := hx17_ladder hν
  have hs : IsIndexOneStepLaw ν := CauchyFunctionalLimit.indexOneStepLaw hX
  have hsum := integratedTail_summable hs hν.slow.pos hX.tail
  have hBtop := absCenter_atTop hs hν.centered ha
  have hbig := corollary14_big_jump_factor_proof hX ha
  have htail : Asymptotic atTop (fun n => rightTail ν |b ν a n|)
      (fun n => L |b ν a n| / |b ν a n|) := hX.tail.comp hBtop
  have hsurv := survival17_asymptotic hν ha hatom
  have hcenter := cauchy_absTruncCentering_asymp hs hν.centered hν.slow.pos
    hν.slow.measurable hν.slow.variation hX.tail ha
  have hfactor : Tendsto (fun n =>
      (survivalTail ν n * weakLadderTail ν n) / rightTail ν |b ν a n|) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hbig.inv₀ one_ne_zero
  have hrecip : Tendsto (fun n : ℕ =>
      ((n : ℝ) * L |b ν a n| / (b ν a n)^2) / survivalTail ν n) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hsurv.inv₀ one_ne_zero
  have h := ((hfactor.mul htail).mul hrecip).mul hcenter
  simp only [mul_one] at h
  have hW : Asymptotic atTop (weakLadderTail ν) (fun n => ellStar L |b ν a n|) := by
    apply h.congr'
    filter_upwards [hBtop.eventually_gt_atTop 0, numerator_ne_zero17 htail,
      numerator_ne_zero17 hsurv, eventually_gt_atTop (0 : ℕ)] with n hBn hRn hSn hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hLn : L |b ν a n| ≠ 0 := (hν.slow.pos _ hBn).ne'
    have hJn : ellStar L |b ν a n| ≠ 0 := (integratedTail17_pos hν.slow.pos hsum _).ne'
    have hb : b ν a n ≠ 0 := abs_pos.mp hBn
    field_simp [hBn.ne', hRn, hSn, hLn, hJn, hn', sq_abs (b ν a n)]
    rw [sq_abs]
  refine ⟨hW, ?_⟩
  have h43 := (berger_lemma43_integrated_tail_proof hX ha).2.inv₀ one_ne_zero
  simpa only [Asymptotic, inv_div, inv_one] using h43

end Lemma17
end CriticalCauchyCondensation

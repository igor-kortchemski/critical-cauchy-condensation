module

public import CriticalCauchyCondensation.Proofs.Lemma17.Probability
public import CriticalCauchyCondensation.Proofs.Lemma17.Model
public import CriticalCauchyCondensation.Proofs.Lemma17.Karamata
public import CriticalCauchyCondensation.Proofs.BergerLemma73
public import CriticalCauchyCondensation.Proofs.BergerTheorem24
public import BGW.StableTrees.IndexOne.BergerLocalLimit
public import BGW.StableTrees.IndexOne.ConcentrationAux

import CriticalCauchyCondensation.Proofs.CauchyFunctionalLimit
import all BGW.StableTrees.IndexOne.LadderTimesAuxCenter

/-! Discrete Karamata tail summation for Lemma 17. -/

public section
noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccLemma17TailListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccLemma17TailGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccLemma17TailMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Lemma17

open BGW.StableTrees.IndexOne.LadderTimesAux
open BGW.StableTrees.IndexOne.ArmendarizLoulakisAux

private theorem hx17_tail (hν : HXLoc ν L) : HX ν L := by
  have hlocal : Tendsto (fun k : ℕ => ν.real {z : ℤ | z = (k : ℤ)} /
      (L k / (k : ℝ) ^ 2)) atTop (𝓝 1) := by
    simpa only [Asymptotic, Set.ofPred_eq_eq_singleton] using hν.localMass
  exact ⟨hν.skipFree, hν.integrable, hν.centered, hν.slow,
    nonstrictTail_div_local_tendsto_one ν hν.slow.pos hν.slow.measurable
      hν.slow.variation hlocal⟩

-- Adapted from BGW.StableTrees.IndexOne.DeletedResidual.
private theorem atom_neg_one_pos17 {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) (hmean : (∫ z, (z : ℝ) ∂ν) = 0) :
    0 < ν.real {-1} := by
  by_contra hnot
  have hzeroReal : ν.real {-1} = 0 :=
    le_antisymm (le_of_not_gt hnot) measureReal_nonneg
  have hzero : ν {-1} = 0 := (measureReal_eq_zero_iff (measure_ne_top ν _)).1 hzeroReal
  have hnonneg : ∀ᵐ z : ℤ ∂ν, (0 : ℝ) ≤ (z : ℝ) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hν.skipFree,
      measure_eq_zero_iff_ae_notMem.mp hzero] with z hz hzneg
    have hz1 : -1 ≤ z := le_of_not_gt hz
    have hzne : z ≠ -1 := by simpa using hzneg
    have hz0 : 0 ≤ z := by omega
    exact_mod_cast hz0
  have haezero : (fun z : ℤ => (z : ℝ)) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hν.integrable).1 hmean
  have hnull : ν {z : ℤ | 0 < (z : ℝ)} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [haezero] with z hz hpos
    simp only [Pi.zero_apply] at hz
    linarith
  have hrealzero : ν.real {z : ℤ | 0 < (z : ℝ)} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top ν _)).2 hnull
  have hpos : 0 < ν.real {z : ℤ | (0 : ℝ) < (z : ℝ)} := hν.tail_pos 0
  linarith

/-- Karamata summation transfers the exact entrance asymptotic to its survival tail. -/
theorem survival17_asymptotic (hν : HXLoc ν L) (ha : IsNorming ν a)
    (hatom : Asymptotic atTop (fun n : ℕ => (walkLaw ν).real {ω | ζ ω = n})
      (fun n => L |b ν a n| / (b ν a n)^2)) :
    Asymptotic atTop (survivalTail ν)
      (fun n => (n : ℝ) * L |b ν a n| / (b ν a n)^2) := by
  have hX := hx17_tail hν
  have hs : IsIndexOneStepLaw ν := CauchyFunctionalLimit.indexOneStepLaw hX
  have hsum := integratedTail_summable hs hν.slow.pos hX.tail
  have hBtop := absCenter_atTop hs hν.centered ha
  have hcenter := cauchy_absTruncCentering_asymp hs hν.centered hν.slow.pos
    hν.slow.measurable hν.slow.variation hX.tail ha
  let p : ℕ → ℝ := fun n => (walkLaw ν).real {ω | ζ ω = n}
  let U : ℝ → ℝ := model17 ν L a
  let q : ℕ → ℝ := fun n => U n / (n : ℝ)^2
  let r : ℕ → ℝ := fun n => L |b ν a n| / (b ν a n)^2
  let J : ℕ → ℝ := fun n => ellStar L |b ν a n|
  have hminus := atom_neg_one_pos17 hs hν.centered
  have hfin := ae_hitting17_lt_top hν.skipFree hν.integrable hν.centered hminus
  have hp : Summable p := summable17_excursions hfin
  have hmodel : Tendsto (fun n => q n / r n) atTop (𝓝 1) := by
    have hc := hcenter.pow 2
    simp only [one_pow] at hc
    apply hc.congr'
    filter_upwards [model17_nat_eq hs hν.centered ha, hBtop.eventually_gt_atTop 0,
      eventually_gt_atTop (0 : ℕ)] with n hUn hBn hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hJ : J n ≠ 0 := (integratedTail17_pos hν.slow.pos hsum _).ne'
    have hL : L |b ν a n| ≠ 0 := (hν.slow.pos _ hBn).ne'
    change (|b ν a n| / ((n : ℝ) * ellStar L |b ν a n|))^2 = q n / r n
    dsimp only [q, r, J]
    rw [show U n = L |b ν a n| / (ellStar L |b ν a n|)^2 from hUn]
    field_simp [hBn.ne', hn', hJ, hL, sq_abs (b ν a n)]
    rw [sq_abs]
  have hpq : Tendsto (fun n => p n / q n) atTop (𝓝 1) := by
    have h := hatom.div hmodel one_ne_zero
    simp only [div_one] at h
    apply h.congr'
    filter_upwards [hBtop.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hBn hn
    have hr : r n ≠ 0 := by
      apply div_ne_zero (hν.slow.pos _ hBn).ne'
      exact pow_ne_zero 2 (abs_pos.mp hBn)
    have hL : L |b ν a n| ≠ 0 := (hν.slow.pos _ hBn).ne'
    have hb : b ν a n ≠ 0 := abs_pos.mp hBn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hU : U n ≠ 0 := (model17_pos hs hν.slow.pos hX.tail (by exact_mod_cast hn)).ne'
    have hq : q n ≠ 0 := div_ne_zero hU (pow_ne_zero 2 hn')
    simp only [Pi.div_apply]
    dsimp only [p, r]
    field_simp [hr, hq, hL, hb]
  have hq0 : ∀ n, 0 ≤ q n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [q]
    · exact (div_pos (model17_pos hs hν.slow.pos hX.tail (by exact_mod_cast hn))
        (sq_pos_of_pos (by exact_mod_cast hn : (0 : ℝ) < n))).le
  have hqpos : ∀ᶠ n in atTop, 0 < q n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact div_pos (model17_pos hs hν.slow.pos hX.tail (by exact_mod_cast hn))
      (sq_pos_of_pos (by exact_mod_cast hn : (0 : ℝ) < n))
  have hq : Summable q := by
    have hbound : ∀ᶠ n in atTop, q n ≤ 2 * p n := by
      filter_upwards [hpq.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)),
        hqpos] with n hn hqn
      have h := (lt_div_iff₀ hqn).1 hn
      linarith
    obtain ⟨N, hN⟩ := eventually_atTop.1 hbound
    apply (summable_nat_add_iff N).mp
    have hpN := ((summable_nat_add_iff N).2 hp).mul_left 2
    exact hpN.of_nonneg_of_le (fun j => by simpa only [Nat.add_comm] using hq0 (N + j))
      (fun j => by simpa only [Nat.add_comm] using hN (N + j) (Nat.le_add_right _ _))
  have hqtail : ∀ n, 0 < natTail q n := by
    intro n
    obtain ⟨N, hN⟩ := eventually_atTop.1 hqpos
    unfold natTail
    apply (summable_natTail hq n).tsum_pos (fun j => hq0 (n + j)) (N + 1)
    exact hN (n + (N + 1)) (by omega)
  have hPQ : Tendsto (fun n => natTail p n / natTail q n) atTop (𝓝 1) :=
    tendsto_natTail_div_natTail hp hq hpq hqpos hqtail
  have hK : Tendsto (fun n : ℕ => (n : ℝ) * natTail q n / U n) atTop (𝓝 1) := by
    exact karamata_tail_of_summable (fun x hx => model17_pos hs hν.slow.pos hX.tail hx)
      (model17_measurable hs hν.slow.measurable)
      (model17_slowlyVarying hs hν.centered hν.slow.pos hν.slow.measurable
        hν.slow.variation hX.tail ha) hq
  have h := (hPQ.mul hK).mul hmodel
  simp only [mul_one] at h
  unfold Asymptotic
  apply h.congr'
  filter_upwards [hBtop.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hBn hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hU : U n ≠ 0 := (model17_pos hs hν.slow.pos hX.tail (by exact_mod_cast hn)).ne'
  have hq0n : q n ≠ 0 := div_ne_zero hU (pow_ne_zero 2 hn')
  have hqtail0 := (hqtail n).ne'
  have hL : L |b ν a n| ≠ 0 := (hν.slow.pos _ hBn).ne'
  have hb : b ν a n ≠ 0 := abs_pos.mp hBn
  have hr : r n ≠ 0 := by
    apply div_ne_zero (hν.slow.pos _ hBn).ne'
    exact pow_ne_zero 2 (abs_pos.mp hBn)
  rw [survival17_eq_natTail hfin]
  dsimp only [p, q, r]
  have hqtail0' : natTail (fun n : ℕ => U n / (n : ℝ)^2) n ≠ 0 := by
    simpa only [q] using hqtail0
  field_simp [hn', hU, hq0n, hqtail0', hr, hL, hb]

end Lemma17
end CriticalCauchyCondensation

module

public import CriticalCauchyCondensation.Defs
import CriticalCauchyCondensation.Proofs.CauchyFunctionalLimit

import CriticalCauchyCondensation.Proofs.BergerLemma73.Summation

import BGW.StableTrees.IndexOne.LadderTimes
import all BGW.StableTrees.IndexOne.LadderTimesAuxBerger
import all BGW.StableTrees.IndexOne.LadderTimesAuxCenter
import all BGW.StableTrees.IndexOne.ArmendarizLoulakis
import all BGW.Probability.RandomWalk.NegativeDriftHittingTailAux

/-!
# Proof of Lemma 7.3 of Berger (arXiv:1706.07924)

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
local instance cccBergerLemma73ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccBergerLemma73GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccBergerLemma73MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}

variable [IsProbabilityMeasure ν]

open BGW.StableTrees.IndexOne.LadderTimesAux

-- The strict-tail comparison is adapted from the proof of Berger, Lemma 4.3.
private theorem strict_tail_ratio (hν : HX ν L) :
    Tendsto (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)} / (L x / x))
      atTop (𝓝 1) := by
  let strictTail (x : ℝ) := ν.real {z : ℤ | x < (z : ℝ)}
  have hclosed : Tendsto (fun x => rightTail ν x / (L x / x)) atTop (𝓝 1) := hν.tail
  have hshift : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  have hr : Tendsto (fun x : ℝ => 1 + 1 / x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  have hL := Attraction.TailTransfer.slow_ratio_tendsto hν.slow.measurable
    (fun x hx => (hν.slow.pos x hx).le) hν.slow.variation one_pos tendsto_id hr
  have hshifted : Tendsto (fun x => rightTail ν (x + 1) / (L x / x)) atTop (𝓝 1) := by
    have h := (hclosed.comp hshift).mul (hL.div hr one_ne_zero)
    have h' : Tendsto (fun x => (rightTail ν (x + 1) / (L (x + 1) / (x + 1))) *
        ((L ((1 + 1 / x) * x) / L x) / (1 + 1 / x))) atTop (𝓝 1) := by
      simpa only [Function.comp_apply, Pi.div_apply, id_eq, div_one, mul_one] using h
    apply h'.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have heq : (1 + 1 / x) * x = x + 1 := by field_simp
    rw [heq]
    have hx' : 0 < x + 1 := by positivity
    have hr' : 0 < 1 + 1 / x := by positivity
    field_simp [(hν.slow.pos x hx).ne', (hν.slow.pos _ hx').ne', hx.ne', hx'.ne', hr']
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hshifted hclosed
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    apply div_le_div_of_nonneg_right _ (div_nonneg (hν.slow.pos x hx).le hx.le)
    exact measureReal_mono (fun _ hz => (lt_add_one x).trans_le hz) (measure_ne_top _ _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    apply div_le_div_of_nonneg_right _ (div_nonneg (hν.slow.pos x hx).le hx.le)
    exact measureReal_mono (fun z hz => show x ≤ (z : ℝ) from le_of_lt
      (show x < (z : ℝ) from hz)) (measure_ne_top _ _)

/-- Berger, Lemma 7.3. -/
theorem berger_lemma73_center_proof (hν : HX ν L) (ha : IsNorming ν a) :
    Asymptotic atTop (b ν a) (fun n => - (n : ℝ) * ellStar L (a n)) ∧
    Tendsto (b ν a) atTop atBot := by
  have hs := CauchyFunctionalLimit.indexOneStepLaw hν
  have hcal := center_calibration_basic hs hν.centered ha
  have hM := (upperMean_div_integratedTail hs hν.slow.pos hν.slow.measurable
    hν.slow.variation hν.tail).comp (hs.tendsto_scale_atTop ha)
  refine ⟨?_, ?_⟩
  · apply hM.congr'
    filter_upwards [hcal, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
    change upperMean ν (a n) / ellStar L (a n) =
      truncCentering ν a n / (-(n : ℝ) * ellStar L (a n))
    rw [← neg_neg (truncCentering ν a n), ← abs_of_nonpos hn.1.le, ← absCenter, hn.2, neg_mul, neg_div_neg_eq,
      mul_div_mul_left _ _ hn']
  · apply (tendsto_neg_atTop_atBot.comp (absCenter_atTop hs hν.centered ha)).congr'
    filter_upwards [hcal] with n hn
    change -|truncCentering ν a n| = truncCentering ν a n
    rw [abs_of_nonpos hn.1.le, neg_neg]

-- The disjoint-coordinate argument is adapted from BGW's nonnegative endpoint bound.
private theorem mul_residual_le_intWalk_pos (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (n : ℕ) (u : ℝ) :
    (n + 1 : ℕ) * (ν.real {z | u < (z : ℝ)} *
      (Measure.pi fun _ : Fin n => ν).real
        {x | -u ≤ ∑ i, (x i : ℝ) ∧ ∀ i, (x i : ℝ) < u}) ≤
      (intWalk ν (n + 1)).real (Ioi 0) := by
  let μ := Measure.pi fun _ : Fin (n + 1) => ν
  let A : Set (Fin n → ℤ) := {x | -u ≤ ∑ i, (x i : ℝ) ∧ ∀ i, (x i : ℝ) < u}
  let B (j : Fin (n + 1)) : Set (Fin (n + 1) → ℤ) :=
    {x | u < (x j : ℝ) ∧ (fun i => x (j.succAbove i)) ∈ A}
  have hd : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hi hj => ?_
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
    have hl := hi.2.2 k
    change (x (i.succAbove k) : ℝ) < u at hl
    rw [hk] at hl
    exact (not_lt_of_ge (show u ≤ (x j : ℝ) from hj.1.le)) hl
  rw [← map_sum_pi_eq_intWalk, map_measureReal_apply (by fun_prop)
    MeasurableSet.of_discrete]
  calc
    _ = ∑ _ : Fin (n + 1), ν.real {z | u < (z : ℝ)} *
        (Measure.pi fun _ : Fin n => ν).real A := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, A]
    _ = ∑ j, μ.real (B j) := Finset.sum_congr rfl fun j _ =>
      (pi_real_eval_mem_and_succAbove_mem ν j {z | u < (z : ℝ)} A).symm
    _ = μ.real (⋃ j, B j) :=
      (measureReal_iUnion_fintype hd (fun _ => MeasurableSet.of_discrete)).symm
    _ ≤ _ := by
      refine measureReal_mono (μ := μ) ?_ (measure_ne_top μ _)
      intro x hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      change 0 < ∑ i, x i
      have hjump : u < (x j : ℝ) := hj.1
      have hres : -u ≤ ∑ i, (x (j.succAbove i) : ℝ) := hj.2.1
      have hsum : 0 < ∑ i, (x i : ℝ) := by rw [Fin.sum_univ_succAbove _ j]; linarith
      exact_mod_cast hsum

-- The lower bound in BGW's Berger estimate also works with a strictly larger jump.
private theorem strict_endpoint_big_jump (hν : HX ν L) (ha : IsNorming ν a) :
    Tendsto (fun n => (intWalk ν n).real (Ioi 0) /
      ((n : ℝ) * rightTail ν |b ν a n|)) atTop (𝓝 1) := by
  let hs := CauchyFunctionalLimit.indexOneStepLaw hν
  let B (n : ℕ) := absCenter ν a (n + 1)
  let P (n : ℕ) := Measure.pi fun _ : Fin n => ν
  let f (n : ℕ) := (intWalk ν (n + 1)).real (Ioi 0) /
    (((n + 1 : ℕ) : ℝ) * rightTail ν (B n))
  suffices hf : Tendsto f atTop (𝓝 1) by
    apply (hf.comp (tendsto_sub_atTop_nat 1)).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simp only [f, B, absCenter, Function.comp_def, Nat.sub_add_cancel hn]
  have hB := (absCenter_atTop hs hν.centered ha).comp (tendsto_add_atTop_nat 1)
  have hT (c : ℝ) (hc : 0 < c) : Tendsto
      (fun n => ν.real {z : ℤ | c * B n < (z : ℝ)} / rightTail ν (B n)) atTop (𝓝 c⁻¹) := by
    have hcB : Tendsto (fun n => c * B n) atTop atTop := hB.const_mul_atTop hc
    have h := (((strict_tail_ratio hν).comp hcB).div (hν.tail.comp hcB) one_ne_zero).mul
      ((hs.nonstrictTail_regVary c hc).comp hB)
    simp only [div_one, one_mul, Real.rpow_neg_one] at h
    apply h.congr'
    filter_upwards [hcB.eventually_gt_atTop 0] with n hn
    change (ν.real {z : ℤ | c * B n < (z : ℝ)} / (L (c * B n) / (c * B n)) /
      (rightTail ν (c * B n) / (L (c * B n) / (c * B n)))) *
      (rightTail ν (c * B n) / rightTail ν (B n)) = _
    have hbn : 0 < B n := pos_of_mul_pos_right hn hc.le
    field_simp [hbn.ne', hn.ne', (hν.slow.pos _ hn).ne', (rightTail_pos hs _).ne']
  have hden (n : ℕ) : 0 < ((n + 1 : ℕ) : ℝ) * rightTail ν (B n) :=
    mul_pos (by positivity) (rightTail_pos hs _)
  have hresLower (c : ℝ) (hc : 1 < c) :
      Tendsto (fun n : ℕ => (P n).real {x | -(c * B n) ≤ ∑ i, (x i : ℝ) ∧
        ∀ i, (x i : ℝ) < c * B n}) atTop (𝓝 1) := by
    let A (n : ℕ) : Set (Fin n → ℤ) := {x | ∑ i, (x i : ℝ) < -(c * B n)}
    let D (n : ℕ) : Set (Fin n → ℤ) := ⋃ i : Fin n, {x | c * B n ≤ (x i : ℝ)}
    have hA : Tendsto (fun n : ℕ => (P n).real (A n)) atTop (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
        (residual_centered_tail hs hν.centered ha (ε := c - 1) (by linarith))
      filter_upwards [(tendsto_add_atTop_nat 1).eventually
        (center_calibration_basic hs hν.centered ha)] with n hn
      apply measureReal_mono _ (measure_ne_top _ _)
      intro x hx
      change ∑ i, (x i : ℝ) < -(c * B n) at hx
      have he : B n = -truncCentering ν a (n + 1) := abs_of_neg hn.1
      change (c - 1) * B n ≤ |(∑ i, (x i : ℝ)) - truncCentering ν a (n + 1)|
      exact le_trans (by linarith) (neg_le_abs _)
    have hD : Tendsto (fun n : ℕ => (P n).real (D n)) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => measureReal_nonneg) ?_
        ((mul_rightTail_absCenter hs hν.centered ha (zero_lt_one.trans hc)).comp
          (tendsto_add_atTop_nat 1))
      intro n
      calc
        _ ≤ ∑ _ : Fin n, rightTail ν (c * B n) := by
          refine (measureReal_iUnion_fintype_le _).trans_eq ?_
          exact Finset.sum_congr rfl fun i _ => measureReal_pi_eval_tail ν i _
        _ ≤ _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast n.le_succ) measureReal_nonneg
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hA.add hD)
    simp only [add_zero, sub_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds ?_
      (fun _ => measureReal_le_one)
    intro n
    dsimp only
    have he : (A n ∪ D n)ᶜ = {x | -(c * B n) ≤ ∑ i, (x i : ℝ) ∧
        ∀ i, (x i : ℝ) < c * B n} := by ext x; simp [A, D]
    rw [← he, measureReal_compl MeasurableSet.of_discrete, probReal_univ]
    exact sub_le_sub_left (measureReal_union_le _ _) _
  have hnear : Tendsto (fun c : ℝ => c⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using (continuousAt_inv₀ one_ne_zero : ContinuousAt (fun c : ℝ => c⁻¹) 1).tendsto
  rw [tendsto_order]
  constructor
  · intro r hr
    obtain ⟨l, u, hlu, hsub⟩ := (hnear.eventually_const_lt hr).exists_Ioo_subset
    obtain ⟨c, hc, hcu⟩ := exists_between hlu.2
    have hr' : r < c⁻¹ := hsub ⟨hlu.1.trans hc, hcu⟩
    have h := (hT c (zero_lt_one.trans hc)).mul (hresLower c hc)
    rw [mul_one] at h
    filter_upwards [h.eventually_const_lt hr'] with n hn
    refine hn.trans_le ?_
    have hL := div_le_div_of_nonneg_right (mul_residual_le_intWalk_pos ν n (c * B n))
      (hden n).le
    rwa [mul_div_mul_left _ _ (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0),
      mul_div_right_comm] at hL
  · intro r hr
    have h := (berger_sumTail hs hν.centered ha).comp (tendsto_add_atTop_nat 1)
    filter_upwards [h.eventually_lt_const hr] with n hn
    exact (div_le_div_of_nonneg_right
      (measureReal_mono (Ioi_subset_Ici_self) (measure_ne_top (intWalk ν (n + 1)) _))
      (hden n).le).trans_lt hn

private theorem positive_rate (hν : HX ν L) (ha : IsNorming ν a) :
    Asymptotic atTop (fun n => (intWalk ν n).real (Ioi 0))
      (fun n => L |b ν a n| / ellStar L |b ν a n|) := by
  have hs := CauchyFunctionalLimit.indexOneStepLaw hν
  have hB := absCenter_atTop hs hν.centered ha
  have hcenter := cauchy_absTruncCentering_asymp hs hν.centered hν.slow.pos
    hν.slow.measurable hν.slow.variation hν.tail ha
  have h := (strict_endpoint_big_jump hν ha).mul ((hν.tail.comp hB).div hcenter one_ne_zero)
  simp only [div_one, mul_one] at h
  apply h.congr'
  filter_upwards [hB.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hb hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hj := (integratedTail_pos hν.slow.pos
    (integratedTail_summable hs hν.slow.pos hν.tail) (absCenter ν a n)).ne'
  change (intWalk ν n).real (Ioi 0) / ((n : ℝ) * rightTail ν (absCenter ν a n)) *
    ((rightTail ν (absCenter ν a n) / (L (absCenter ν a n) / absCenter ν a n)) /
     (absCenter ν a n / ((n : ℝ) * ellStar L (absCenter ν a n)))) =
    (intWalk ν n).real (Ioi 0) / (L (absCenter ν a n) / ellStar L (absCenter ν a n))
  change 0 < absCenter ν a n at hb
  field_simp [hn', hb.ne', hj, (hν.slow.pos _ hb).ne', (rightTail_pos hs _).ne']

/-- Berger, Lemma 7.3. -/
theorem berger_lemma73_positive_proof (hν : HX ν L) (ha : IsNorming ν a) :
    Asymptotic atTop (fun n => (intWalk ν n).real (Ioi 0))
      (fun n => L |b ν a n| / ellStar L |b ν a n|) ∧
    Asymptotic atTop (sumTail ν) (fun n => L |b ν a n| / ellStar L |b ν a n|) ∧
    Asymptotic atTop
      (fun n => ∑ k ∈ Finset.Icc 1 n, (intWalk ν k).real (Ioi 0) / (k : ℝ))
      (fun n => -Real.log (ellStar L |b ν a n|)) := by
  have hs := CauchyFunctionalLimit.indexOneStepLaw hν
  have hp := positive_rate hν ha
  have hv := hν.slow
  have hweak := cauchy_sumTail_asymp hs hν.centered hv.pos hv.measurable hv.variation hν.tail ha
  have hcenter := cauchy_absTruncCentering_asymp hs hν.centered hv.pos hv.measurable
    hv.variation hν.tail ha
  exact ⟨hp, hweak, BergerLemma73.logarithmic_sum hv
    (integratedTail_summable hs hv.pos hν.tail)
    (local_div_integratedTail hs hv.pos hv.measurable hv.variation hν.tail)
    (absCenter_atTop hs hν.centered ha) (fun _ => measureReal_nonneg) hcenter hp⟩

end CriticalCauchyCondensation

module

public import CriticalCauchyCondensation.Defs
import CriticalCauchyCondensation.Proofs.Lemma9
import CriticalCauchyCondensation.Proofs.Lemma17
import CriticalCauchyCondensation.Proofs.CauchyFunctionalLimit
import all BGW.StableTrees.IndexOne.LadderTimesAuxCenter
import all BGW.StableTrees.IndexOne.LimitAux
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import BGW.Analysis.RegularVariation.SlowVariation
import BGW.StableTrees.SurvivalDynamics

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccTheorem1HeightListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTheorem1HeightGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTheorem1HeightMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Theorem1

open BGW.StableTrees.Survival BGW.LocallyFinite BGW.Analysis.RegularVariation.SlowVariation

omit [IsProbabilityMeasure ν] in
theorem eventual_tail_lower (hx : HX ν L) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, 1 / x ^ (1 + δ) ≤ rightTail ν x := by
  have hL := slow_rpow_mul_tendsto_atTop hx.slow.measurable
    (fun x hx' => (hx.slow.pos x hx').le) hx.slow.variation hδ
  have ht := hx.tail
  change Tendsto _ atTop (𝓝 (1 : ℝ)) at ht
  filter_upwards [hL.eventually_ge_atTop 2, ht.eventually (Ioi_mem_nhds (half_lt_self zero_lt_one)),
    eventually_gt_atTop (0 : ℝ)] with x hLx htx hx0
  have hLpos := hx.slow.pos x hx0
  have hpow : 0 < x ^ δ := Real.rpow_pos_of_pos hx0 _
  have h := (lt_div_iff₀ (div_pos hLpos hx0)).mp htx
  rw [Real.rpow_add hx0, Real.rpow_one]
  apply (div_le_iff₀ (mul_pos hx0 hpow)).2
  have hh := mul_le_mul_of_nonneg_right h.le (mul_nonneg hx0.le hpow.le)
  calc
    1 ≤ (x ^ δ * L x) / 2 := by linarith
    _ = (1 / 2 * (L x / x)) * (x * x ^ δ) := by field_simp
    _ ≤ _ := hh

private theorem defect_lower (hc : IsCritical μ) (hx : HX (stepLaw μ) L) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), (1 / 4 : ℝ) * u ^ (1 + (1 / 16 : ℝ)) ≤ offspringDefect μ u := by
  have ht : Tendsto (fun u : ℝ => 2 / u) (𝓝[>] (0 : ℝ)) atTop := by
    simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  filter_upwards [ht.eventually (eventual_tail_lower hx (show (0 : ℝ) < 1 / 16 by norm_num)),
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with u htail hu0 hu1
  have hup : 0 < u := hu0
  have hum : u ≤ 1 := le_of_lt hu1
  let m := ⌈2 / u⌉₊
  have hm : 2 / u ≤ (m : ℝ) := Nat.le_ceil _
  have hmprod : 2 ≤ (m : ℝ) * u := (div_le_iff₀ hup).mp hm
  have ht' : rightTail (stepLaw μ) (2 / u) ≤ μ.toMeasure.real (Ici m) := by
    rw [rightTail, Measure.real, stepLaw, Measure.map_apply (measurable_of_countable _)
      (measurableSet_le measurable_const (measurable_of_countable _))]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro k hk
    change 2 / u ≤ (((k : ℤ) - 1 : ℤ) : ℝ) at hk
    apply Nat.ceil_le.mpr
    push_cast at hk
    linarith
  have hpow : (2 : ℝ) ^ (1 + (1 / 16 : ℝ)) ≤ 4 := by
    calc
      _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  have hlower : (1 / 4 : ℝ) * u ^ (1 + (1 / 16 : ℝ)) ≤
      1 / (2 / u) ^ (1 + (1 / 16 : ℝ)) := by
    rw [Real.div_rpow (by norm_num) hup.le, one_div_div]
    rw [mul_comm (1 / 4 : ℝ), mul_one_div]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hup.le _)
      (Real.rpow_pos_of_pos (by norm_num) _) hpow
  exact hlower.trans (htail.trans (ht'.trans (Lemma9.offspringTail_le_defect hc ⟨hup.le, hum⟩ hmprod)))

theorem height_polynomial (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hx : HX (stepLaw μ) L) :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, survivalProb μ n ≤ C / (n : ℝ)^16 := by
  let δ : ℝ := 1 / 16
  let q := survivalProb μ
  have hδ : 0 < δ := by norm_num [δ]
  have hδ1 : δ ≤ 1 := by norm_num [δ]
  have hq := survivalProb_pos hc hne
  have hqf : Tendsto q atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_survivalProb_zero hc hne, Eventually.of_forall hq⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hqf.eventually (defect_lower hc hx))
  let v (k : ℕ) := (q k ^ δ)⁻¹
  have hv (k : ℕ) : 0 < v k := inv_pos.mpr (Real.rpow_pos_of_pos (hq k) _)
  have hstep (n : ℕ) (hn : N ≤ n) : v n + δ / 4 ≤ v (n + 1) := by
    let x := q n
    let y := q (n + 1)
    have hx0 : 0 < x := hq n
    have hy0 : 0 < y := hq (n + 1)
    have hyx : y ≤ x := antitone_survivalProb μ (Nat.le_succ n)
    have hgap := hN n hn
    rw [← survivalProb_sub_succ] at hgap
    change 1 / 4 * x ^ (1 + δ) ≤ x - y at hgap
    rw [Real.rpow_add hx0, Real.rpow_one] at hgap
    have hr : y / x ≤ 1 - x ^ δ / 4 := by
      apply (div_le_iff₀ hx0).2
      linarith
    have htan := rpow_one_add_le_one_add_mul_self
      (s := y / x - 1) (show -1 ≤ y / x - 1 by linarith [div_nonneg hy0.le hx0.le]) hδ.le hδ1
    rw [show 1 + (y / x - 1) = y / x by ring, Real.div_rpow hy0.le hx0.le] at htan
    have hxp := Real.rpow_pos_of_pos hx0 δ
    have hyp := Real.rpow_pos_of_pos hy0 δ
    have he := (div_le_iff₀ hxp).mp htan
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hδ.le) hxp.le
    have hxy := Real.rpow_le_rpow hy0.le hyx hδ.le
    have hgap' : y ^ δ + δ / 4 * (x ^ δ)^2 ≤ x ^ δ := by
      linarith only [he, hmul]
    have hp := mul_le_mul_of_nonneg_left hxy (show 0 ≤ δ * x ^ δ by positivity)
    change (x ^ δ)⁻¹ + δ / 4 ≤ (y ^ δ)⁻¹
    field_simp
    set X := x ^ δ
    set Y := y ^ δ
    linear_combination 4 * hgap' + hp
  have hlinear (k : ℕ) : δ / 4 * (k : ℝ) ≤ v (N + k) := by
    induction k with
    | zero => simpa using (hv N).le
    | succ k ih =>
        rw [Nat.cast_succ, mul_add, mul_one]
        exact (add_le_add_left ih _).trans (hstep (N + k) (Nat.le_add_right _ _))
  refine ⟨(8 / δ)^16, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * N), eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hNn : N ≤ n := by omega
  have hlin : δ / 4 * ((n - N : ℕ) : ℝ) ≤ v n := by
    simpa only [Nat.add_sub_of_le hNn] using hlinear (n - N)
  have hhalf : (n : ℝ) ≤ 2 * ((n - N : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2 * (n - N) by omega)
  have hvn : δ / 8 * n ≤ v n := by nlinarith
  have hqn : q n ^ δ ≤ (8 / δ) / n := by
    have hp : 0 < q n ^ δ := Real.rpow_pos_of_pos (hq n) δ
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
    dsimp [v] at hvn
    apply (le_div_iff₀ hn').2
    have he := mul_le_mul_of_nonneg_right hvn hp.le
    rw [inv_mul_cancel₀ hp.ne'] at he
    apply (le_div_iff₀ hδ).2
    calc
      _ = 8 * (δ / 8 * (n : ℝ) * q n ^ δ) := by ring
      _ ≤ 8 := by linarith only [he]
  have H := pow_le_pow_left₀ (Real.rpow_nonneg (hq n).le δ) hqn (16 : ℕ)
  rwa [← Real.rpow_mul_natCast (hq n).le, show δ * (16 : ℕ) = 1 by norm_num [δ],
    Real.rpow_one, div_pow] at H

private theorem centering_bounds (hx : HX ν L) (ha : IsNorming ν a) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ |b ν a n| ^ 2 ∧ |b ν a n| ≤ n := by
  have hs := CauchyFunctionalLimit.indexOneStepLaw hx
  have hat := hs.tendsto_scale_atTop ha
  have hlow := hat.eventually (eventual_tail_lower hx (show (0 : ℝ) < 1 by norm_num))
  have hratio := LadderTimesAux.a_div_absCenter hs hx.centered ha
  have hmean := truncMean_tendsto hs hat
  rw [hx.centered] at hmean
  change Tendsto _ atTop (𝓝 (1 : ℝ)) at ha
  filter_upwards [hlow, ha.eventually (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
    hratio.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    (hmean.abs).eventually (Iio_mem_nhds (show |(0 : ℝ)| < 1 by norm_num)),
    hat.eventually_gt_atTop 0, (LadderTimesAux.absCenter_atTop hs hx.centered ha).eventually_gt_atTop 0]
    with n hlo hhi hr hm ha0 hb0
  have hb : 2 * a n ≤ |b ν a n| := by
    change a n / |b ν a n| < 1 / 2 at hr
    change 0 < |b ν a n| at hb0
    linarith [(div_lt_iff₀ hb0).mp hr]
  norm_num only [one_add_one_eq_two, Real.rpow_two] at hlo
  have h₁ := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  rw [mul_one_div] at h₁
  have h₂ := (div_le_iff₀ (sq_pos_of_pos ha0)).mp (h₁.trans hhi.le)
  refine ⟨by nlinarith [sq_nonneg (|b ν a n| - 2 * a n)], ?_⟩
  change |(n : ℝ) * truncMean ν (a n)| ≤ n
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg n) hm.le

theorem height_small (hμ : HμLoc μ L) (hne : μ 1 ≠ 1) (hloc : HXLoc (stepLaw μ) L)
    (hx : HX (stepLaw μ) L) (ha : IsNorming (stepLaw μ) a)
    (hmass : ∀ n, (bienaymeLaw μ.toMeasure) (sizeEvent n) =
      (walkLaw (stepLaw μ)) {ω | ζ ω = n}) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (treeExact μ n).real {t | ε * |b (stepLaw μ) a n| < (t.treeHeight : ℝ)})
      atTop (𝓝 0) := by
  let B (n : ℕ) := |b (stepLaw μ) a n|
  let k (n : ℕ) := ⌈ε * B n⌉₊
  have hB : Tendsto B atTop atTop :=
    LadderTimesAux.absCenter_atTop (CauchyFunctionalLimit.indexOneStepLaw hx) hx.centered ha
  have hL := (slow_rpow_mul_tendsto_atTop hx.slow.measurable
    (fun x hx' => (hx.slow.pos x hx').le) hx.slow.variation (show (0 : ℝ) < 1 by norm_num)).comp hB
  have hk : Tendsto k atTop atTop := by
    exact tendsto_nat_ceil_atTop.comp (hB.const_mul_atTop hε)
  obtain ⟨C, hC, hpoly⟩ := height_polynomial hμ.critical hne hx
  have hentr := (lemma17_entrance_asymptotics_proof hloc ha).1
  change Tendsto _ atTop (𝓝 (1 : ℝ)) at hentr
  have hbound : ∀ᶠ n : ℕ in atTop,
      (treeExact μ n).real {t | ε * B n < (t.treeHeight : ℝ)} ≤
        (2 * C / ε^16) / (n : ℝ)^5 := by
    filter_upwards [centering_bounds hx ha, hL.eventually_ge_atTop 1,
      hentr.eventually (Ioi_mem_nhds (half_lt_self zero_lt_one)),
      hk.eventually hpoly, eventually_gt_atTop (0 : ℕ), hB.eventually_gt_atTop 0]
      with n hBn hLn hen hkn hn hb
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    change (n : ℝ) ≤ B n ^ 2 ∧ B n ≤ n at hBn
    change 0 < B n at hb
    have hl : 1 ≤ B n * L (B n) := by simpa only [Function.comp_apply, Real.rpow_one] using hLn
    have hmass' : (1 : ℝ) / (2 * (n : ℝ)^3) ≤ (bienaymeLaw μ.toMeasure).real (sizeEvent n) := by
      rw [Measure.real, hmass, ← Measure.real]
      apply le_trans _ ((lt_div_iff₀ (by
        rw [← sq_abs]
        exact div_pos (hx.slow.pos (B n) hb) (sq_pos_of_pos hb))).mp hen).le
      rw [← sq_abs]
      change _ ≤ 1 / 2 * (L (B n) / B n ^ 2)
      have hh := pow_le_pow_left₀ hb.le hBn.2 3
      calc
        _ ≤ 1 / (2 * B n ^ 3) := one_div_le_one_div_of_le (by positivity) (by linarith)
        _ ≤ _ := by
          apply (div_le_iff₀ (show 0 < 2 * B n ^ 3 by positivity)).2
          have he : (1 / 2 * (L (B n) / B n ^ 2)) * (2 * B n ^ 3) = B n * L (B n) := by
            field_simp
          rwa [he]
    have hmass0 : 0 < (bienaymeLaw μ.toMeasure).real (sizeEvent n) :=
      (by positivity : 0 < (1 : ℝ) / (2 * (n : ℝ)^3)).trans_le hmass'
    have hmeasure : (treeExact μ n).real {t | ε * B n < (t.treeHeight : ℝ)} ≤
        (survivalProb μ (k n)) / (bienaymeLaw μ.toMeasure).real (sizeEvent n) := by
      change (sizeConditionedPlaneTreeLaw μ.toMeasure n).real _ ≤ _
      rw [sizeConditionedPlaneTreeLaw_eq_map, Measure.real,
        Measure.map_apply measurable_finiteTreeOrLeaf (Set.to_countable _).measurableSet,
        cond_apply (measurableSet_sizeEvent n), ENNReal.toReal_mul, ENNReal.toReal_inv]
      rw [← Lemma9.treeLaw_height_eq_survival hμ.critical hne, treeLaw, Measure.real,
        Measure.map_apply measurable_finiteTreeOrLeaf (Set.to_countable _).measurableSet]
      rw [div_eq_mul_inv, mul_comm]
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr ENNReal.toReal_nonneg)
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono
      intro t ht
      exact Nat.ceil_le.mpr ht.2.le
    have hkc : ε * B n ≤ (k n : ℝ) := Nat.le_ceil _
    have hden : ε^16 * (n : ℝ)^8 ≤ (k n : ℝ)^16 := by
      calc
        _ ≤ ε^16 * (B n ^ 2)^8 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hn'.le hBn.1 _) (by positivity)
        _ = (ε * B n)^16 := by ring
        _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hε.le hb.le) hkc _
    refine hmeasure.trans ((div_le_div_of_nonneg_right hkn hmass0.le).trans ?_)
    change C / (k n : ℝ)^16 / _ ≤ _
    have hpos : 0 < ε^16 * (n : ℝ)^8 := by positivity
    calc
      _ ≤ (C / (ε^16 * (n : ℝ)^8)) / (1 / (2 * (n : ℝ)^3)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hmass' |>.trans'
          (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hC.le hpos hden) hmass0.le)
      _ = _ := by field_simp
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) hbound ?_
  have htop : Tendsto (fun n : ℕ => (n : ℝ)^5) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (5 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop htop

end Theorem1

end CriticalCauchyCondensation

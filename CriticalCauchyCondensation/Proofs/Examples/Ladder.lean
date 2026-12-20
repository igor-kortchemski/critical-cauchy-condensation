module

public import CriticalCauchyCondensation.Proofs.Examples.Analysis
public import CriticalCauchyCondensation.Proofs.Measurability
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Weak convergence of the logarithmic ladder index in Example 28
-/

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Probability.RandomWalk
open BGW.StableTrees BGW.StableTrees.IndexOne
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace CriticalCauchyCondensation.Examples

open Asymptotics

variable {μ : PMF ℕ} {c : ℝ} {a : ℕ → ℝ}

/-- The continuous monotone slowly varying scale used in Proposition 15. -/
def ladderLogScale (c t : ℝ) : ℝ := Real.log (2 + max t 0) / c

/-- The shifted logarithmic index ratio. -/
def shiftedLogRatio (j n : ℕ) : ℝ := Real.log (2 + (j : ℝ)) / Real.log (2 + (n : ℝ))

/-- The unshifted logarithmic index ratio, using `log 0 = 0`. -/
def plainLogRatio (j n : ℕ) : ℝ := Real.log (j : ℝ) / Real.log n

/-- The lower comparison factor. -/
def lowerLogFactor (n : ℕ) : ℝ := Real.log n / Real.log (2 + (n : ℝ))

private theorem ladderLogScale_pos (hc : 0 < c) {t : ℝ} (_ht : 0 < t) :
    0 < ladderLogScale c t := by
  apply div_pos _ hc
  apply Real.log_pos
  have hm : 0 ≤ max t 0 := le_max_right _ _
  linarith

private theorem ladderLogScale_continuous (c : ℝ) : Continuous (ladderLogScale c) := by
  have hcont : Continuous (fun t : ℝ => 2 + max t 0) := by fun_prop
  exact (hcont.log (fun t => by positivity)).div_const c

private theorem ladderLogScale_monotone (hc : 0 < c) : Monotone (ladderLogScale c) := by
  intro x y hxy
  apply div_le_div_of_nonneg_right _ hc.le
  apply Real.log_le_log (by positivity : (0 : ℝ) < 2 + max x 0)
  simpa only [add_comm] using add_le_add_left (max_le_max hxy le_rfl) 2

private theorem slow_ladderLogScale (hc : 0 < c) :
    CriticalCauchyCondensation.Slow (ladderLogScale c) := by
  refine ⟨fun x hx => ladderLogScale_pos hc hx, (ladderLogScale_continuous c).measurable, ?_⟩
  intro d hd
  have h := tendsto_log_mul_add_div_log_add_atTop hd 2 2
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_id.const_mul_atTop hd).eventually_gt_atTop 0] with x hx hdx
  dsimp only [ladderLogScale]
  have hdx' : 0 < d * x := hdx
  rw [max_eq_left hx.le, max_eq_left hdx'.le]
  field_simp [hc.ne']
  ring_nf

private theorem ladderTail_ladderLogScale (hμ : LogSquaredHyp μ c)
    (ha : IsNorming (stepLaw μ) a) :
    CriticalCauchyCondensation.Asymptotic atTop (weakLadderTail (stepLaw μ))
      (fun n : ℕ => 1 / ladderLogScale c n) := by
  have hl := ladderTail_logSquared hμ ha
  have hlog : Tendsto (fun n : ℕ => Real.log (2 + (n : ℝ)) / Real.log n) atTop (𝓝 1) := by
    have h := (tendsto_log_mul_add_div_log_add_atTop one_pos 2 0).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    apply h.congr'
    filter_upwards [] with n
    simp [add_comm]
  have hscale : (fun n : ℕ => c / Real.log n) ~[atTop]
      (fun n : ℕ => 1 / ladderLogScale c n) := by
    apply isEquivalent_of_tendsto_one
    apply hlog.congr'
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans hn
    have hln : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)).ne'
    have hln2 : Real.log (2 + (n : ℝ)) ≠ 0 := by
      apply ne_of_gt (Real.log_pos _)
      exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (by linarith)
    dsimp only [ladderLogScale, Pi.div_apply]
    rw [max_eq_left (Nat.cast_nonneg n)]
    field_simp [hμ.pos.ne', hn0.ne', hln, hln2]
  apply asymptotic ((equivalent hl).trans hscale)
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans hn
  exact (one_div_pos.mpr (ladderLogScale_pos hμ.pos hn0)).ne'

private theorem lowerLogFactor_pos {n : ℕ} (hn : 3 ≤ n) : 0 < lowerLogFactor n := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn2 : (1 : ℝ) < 2 + (n : ℝ) := by linarith
  exact div_pos (Real.log_pos hn1) (Real.log_pos hn2)

private theorem lowerLogFactor_lt_one {n : ℕ} (hn : 3 ≤ n) : lowerLogFactor n < 1 := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn2 : (1 : ℝ) < 2 + (n : ℝ) := by linarith
  apply (div_lt_one (Real.log_pos hn2)).mpr
  exact Real.log_lt_log (by positivity) (by linarith)

private theorem tendsto_lowerLogFactor :
    Tendsto lowerLogFactor atTop (𝓝 1) := by
  have h := (tendsto_log_mul_add_div_log_add_atTop one_pos 2 0).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hi := h.inv₀ one_ne_zero
  simp only [inv_one] at hi
  apply hi.congr'
  filter_upwards [] with n
  dsimp only [lowerLogFactor, Function.comp_apply]
  simp only [one_mul, add_zero, inv_div]
  congr 2; ring

private theorem log_shift_le (j : ℕ) :
    Real.log (2 + (j : ℝ)) ≤ Real.log (j : ℝ) + Real.log 3 := by
  cases j with
  | zero =>
      norm_num
      exact Real.log_le_log (by norm_num) (by norm_num)
  | succ j =>
      have hj : (0 : ℝ) < (j + 1 : ℕ) := by positivity
      have h := Real.log_le_log (show (0 : ℝ) < 2 + ((j + 1 : ℕ) : ℝ) by positivity)
        (show 2 + ((j + 1 : ℕ) : ℝ) ≤ 3 * ((j + 1 : ℕ) : ℝ) by
          push_cast
          linarith)
      rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hj.ne'] at h
      simpa only [add_comm] using h

private theorem lower_shifted_ratio {n j : ℕ} (hn : 3 ≤ n) :
    lowerLogFactor n * plainLogRatio j n ≤ shiftedLogRatio j n := by
  have hn2 : 0 < Real.log (2 + (n : ℝ)) := by
    apply Real.log_pos
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hln : Real.log n ≠ 0 := by
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    exact (Real.log_pos hn1).ne'
  have heq : lowerLogFactor n * plainLogRatio j n = Real.log (j : ℝ) / Real.log (2 + n) := by
    dsimp only [lowerLogFactor, plainLogRatio]
    field_simp [hn2.ne', hln]
  rw [heq]
  apply div_le_div_of_nonneg_right _ hn2.le
  cases j with
  | zero =>
      norm_num
      exact Real.log_nonneg (by norm_num)
  | succ j =>
      apply Real.log_le_log (by positivity : (0 : ℝ) < (j + 1 : ℕ))
      push_cast
      linarith

private theorem upper_shifted_ratio {n j : ℕ} (hn : 3 ≤ n) :
    shiftedLogRatio j n ≤ plainLogRatio j n + Real.log 3 / Real.log n := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hln : 0 < Real.log n := Real.log_pos hn1
  have hnum : 0 ≤ Real.log (2 + (j : ℝ)) := Real.log_nonneg (by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith)
  calc
    shiftedLogRatio j n ≤ Real.log (2 + (j : ℝ)) / Real.log n := by
      apply div_le_div_of_nonneg_left hnum hln
      exact Real.log_le_log (by positivity) (by linarith)
    _ ≤ (Real.log (j : ℝ) + Real.log 3) / Real.log n :=
      div_le_div_of_nonneg_right (log_shift_le j) hln.le
    _ = plainLogRatio j n + Real.log 3 / Real.log n := by
      dsimp only [plainLogRatio]
      ring

private theorem plain_ratio_nonneg {n j : ℕ} (hn : 3 ≤ n) : 0 ≤ plainLogRatio j n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  apply div_nonneg _ (Real.log_nonneg hn1)
  cases j with
  | zero => norm_num
  | succ j => exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ j + 1))

private theorem plain_ratio_le_one {n j : ℕ} (hn : 3 ≤ n) (hjn : j ≤ n) :
    plainLogRatio j n ≤ 1 := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  apply (div_le_one (Real.log_pos hn1)).mpr
  cases j with
  | zero => norm_num; exact (Real.log_pos hn1).le
  | succ j =>
      apply Real.log_le_log (by positivity : (0 : ℝ) < (j + 1 : ℕ))
      exact_mod_cast hjn


private theorem shifted_log_cdf (hμ : LogSquaredHyp μ c)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => (walkLaw (stepLaw μ)).real
      {ω | shiftedLogRatio (I n ω) n ≤ x}) atTop (𝓝 x) := by
  let A : ℕ → ℝ := canonicalA (stepLaw μ)
  have hs := CauchyFunctionalLimit.indexOneStepLaw (logSquared_hx hμ)
  have hn : IsNorming (stepLaw μ) A := tendsto_mul_tail_tailQuantile _ hs
  have htail := ladderTail_ladderLogScale hμ hn
  have h := proposition15_ladder_cdf_proof (logSquared_hx hμ) (slow_ladderLogScale hμ.pos)
    (ladderLogScale_continuous c) (ladderLogScale_monotone hμ.pos) htail x hx
  apply h.congr'
  filter_upwards [] with n
  congr 1
  ext ω
  change (ladderLogScale c (I n ω) / ladderLogScale c n ≤ x) ↔
    shiftedLogRatio (I n ω) n ≤ x
  dsimp only [ladderLogScale, shiftedLogRatio]
  rw [max_eq_left (Nat.cast_nonneg (I n ω)), max_eq_left (Nat.cast_nonneg n)]
  field_simp [hμ.pos.ne']

/-- CDF convergence for the unshifted logarithmic ladder ratio, including the left endpoint. -/
theorem plain_log_cdf (hμ : LogSquaredHyp μ c)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Tendsto (fun n : ℕ => (walkLaw (stepLaw μ)).real
      {ω | plainLogRatio (I n ω) n ≤ x}) atTop (𝓝 x) := by
  let _ : IsProbabilityMeasure (walkLaw (stepLaw μ)) := isProbabilityMeasure_walkLaw_proof
  rw [tendsto_order]
  constructor
  · intro b hb
    by_cases hx : x = 0
    · subst x
      filter_upwards [] with n
      exact hb.trans_le measureReal_nonneg
    · have hxpos : 0 < x := hx0.lt_of_ne (Ne.symm hx)
      let y := (max b 0 + x) / 2
      have hmax : max b 0 < x := max_lt hb hxpos
      have hy0 : 0 < y := by dsimp [y]; linarith [le_max_right b 0]
      have hyx : y < x := by dsimp [y]; linarith
      have hy1 : y < 1 := hyx.trans hx1
      have hby : b < y := by dsimp [y]; linarith [le_max_left b 0]
      have hcy := shifted_log_cdf hμ (show y ∈ Ioo (0 : ℝ) 1 from ⟨hy0, hy1⟩)
      have hyr : Tendsto (fun n : ℕ => y / lowerLogFactor n) atTop (𝓝 y) := by
        have h := (tendsto_const_nhds (x := y)).div tendsto_lowerLogFactor one_ne_zero
        rw [div_one] at h
        exact h
      filter_upwards [hcy.eventually_const_lt hby, hyr.eventually_lt_const hyx,
        eventually_ge_atTop (3 : ℕ)] with n hcyN hyrN hn
      apply hcyN.trans_le
      apply measureReal_mono _ (measure_ne_top _ _)
      intro ω hω
      have hlow := (lower_shifted_ratio (j := I n ω) hn).trans hω
      have hr := lowerLogFactor_pos hn
      have hplain : plainLogRatio (I n ω) n ≤ y / lowerLogFactor n :=
        (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using hlow)
      exact hplain.trans hyrN.le
  · intro b hb
    let y := (x + min b 1) / 2
    have hmin : x < min b 1 := lt_min hb hx1
    have hyx : x < y := by dsimp [y]; linarith
    have hy0 : 0 < y := hx0.trans_lt hyx
    have hy1 : y < 1 := by dsimp [y]; linarith [min_le_right b 1]
    have hyb : y < b := by dsimp [y]; linarith [min_le_left b 1]
    have hcy := shifted_log_cdf hμ (show y ∈ Ioo (0 : ℝ) 1 from ⟨hy0, hy1⟩)
    have hlogn : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have herr : Tendsto (fun n : ℕ => Real.log 3 / Real.log n) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := Real.log 3)).div_atTop hlogn
    filter_upwards [hcy.eventually_lt_const hyb, herr.eventually_lt_const (sub_pos.mpr hyx),
      eventually_ge_atTop (3 : ℕ)] with n hcyN herrN hn
    apply lt_of_le_of_lt _ hcyN
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    have hu := (upper_shifted_ratio (j := I n ω) hn).trans
      (add_le_add hω le_rfl)
    exact hu.trans (by linarith)


private theorem uniform_Iic_of_neg {x : ℝ} (hx : x < 0) :
    (volume.restrict (Icc (0 : ℝ) 1)).real (Iic x) = 0 := by
  rw [measureReal_restrict_apply measurableSet_Iic]
  have he : Iic x ∩ Icc (0 : ℝ) 1 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact (not_lt_of_ge hy.2.1) (hy.1.trans_lt hx)
  rw [he]
  simp

private theorem uniform_Iic_of_mem {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (volume.restrict (Icc (0 : ℝ) 1)).real (Iic x) = x := by
  rw [measureReal_restrict_apply measurableSet_Iic]
  have he : Iic x ∩ Icc (0 : ℝ) 1 = Icc 0 x := by
    ext y
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨hyx, hy0, _⟩; exact ⟨hy0, hyx⟩
    · rintro ⟨hy0, hyx⟩; exact ⟨hyx, hy0, hyx.trans hx1⟩
  rw [he, Real.volume_real_Icc_of_le hx0, sub_zero]

private theorem uniform_Iic_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    (volume.restrict (Icc (0 : ℝ) 1)).real (Iic x) = 1 := by
  rw [measureReal_restrict_apply measurableSet_Iic]
  have he : Iic x ∩ Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := by
    ext y
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨_, hy⟩; exact hy
    · intro hy; exact ⟨hy.2.trans hx, hy⟩
  rw [he, Real.volume_real_Icc_of_le zero_le_one, sub_zero]

private theorem plain_log_cdf_all (hμ : LogSquaredHyp μ c) (x : ℝ) :
    Tendsto (fun n : ℕ => (walkLaw (stepLaw μ)).real
      {ω | plainLogRatio (I n ω) n ≤ x}) atTop
      (𝓝 ((volume.restrict (Icc (0 : ℝ) 1)).real (Iic x))) := by
  let _ : IsProbabilityMeasure (walkLaw (stepLaw μ)) := isProbabilityMeasure_walkLaw_proof
  by_cases hx0 : x < 0
  · rw [uniform_Iic_of_neg hx0]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
    have he : {ω | plainLogRatio (I n ω) n ≤ x} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ω hω
      exact (not_lt_of_ge (plain_ratio_nonneg hn)) (hω.trans_lt hx0)
    rw [he]
    simp
  · have hxnonneg : 0 ≤ x := le_of_not_gt hx0
    by_cases hx1 : x < 1
    · rw [uniform_Iic_of_mem hxnonneg hx1.le]
      exact plain_log_cdf hμ hxnonneg hx1
    · have hxge : 1 ≤ x := le_of_not_gt hx1
      rw [uniform_Iic_of_one_le hxge]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
      have he : {ω | plainLogRatio (I n ω) n ≤ x} = univ := by
        apply eq_univ_of_forall
        intro ω
        exact (plain_ratio_le_one hn (lastWeakLadder_mem n ω).1).trans hxge
      rw [he, probReal_univ]

/-- CDF convergence gives weak convergence of probability measures.
Adapted from the corresponding interval-pi-system argument in BGW. -/
private theorem weak_of_cdf_tendsto {P : ℕ → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    (h : ∀ x, Tendsto (fun n => (P n : Measure ℝ).real (Iic x)) atTop
      (𝓝 ((Q : Measure ℝ).real (Iic x)))) : Tendsto P atTop (𝓝 Q) := by
  refine IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem
    (isPiSystem_Ioc (id : ℝ → ℝ) (id : ℝ → ℝ)) ?_ ?_ ?_
  · rintro _ ⟨a, b, _, rfl⟩
    exact measurableSet_Ioc
  · intro U hU x hx
    obtain ⟨a, b, ⟨ha, hb⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hx)
    obtain ⟨b', hxb, hbb⟩ := exists_between hb
    exact ⟨Ioc a b', ⟨a, b', ha.trans hxb, rfl⟩,
      Filter.mem_of_superset (Ioo_mem_nhds ha hxb) Ioo_subset_Ioc_self,
      fun _ ⟨hy, hy'⟩ => hsub ⟨hy, hy'.trans_lt hbb⟩⟩
  · rintro _ ⟨a, b, hab, rfl⟩
    have he (M : ProbabilityMeasure ℝ) :
        (M : Measure ℝ).real (Ioc a b) =
          (M : Measure ℝ).real (Iic b) - (M : Measure ℝ).real (Iic a) := by
      rw [← Iic_sdiff_Iic]
      exact measureReal_sdiff (μ := (M : Measure ℝ)) (Iic_subset_Iic.mpr hab.le)
        measurableSet_Iic (measure_ne_top _ _)
    apply NNReal.tendsto_coe.1
    change Tendsto (fun n => (P n : Measure ℝ).real (Ioc a b)) atTop
      (𝓝 ((Q : Measure ℝ).real (Ioc a b)))
    simpa only [he] using (h b).sub (h a)

/-- Weak convergence of the unshifted logarithmic ladder index. -/
theorem weak_log_ladder (hμ : LogSquaredHyp μ c) :
    CriticalCauchyCondensation.Weakly
      (fun n => (walkLaw (stepLaw μ)).map (fun ω => Real.log (I n ω) / Real.log n))
      (volume.restrict (Icc (0 : ℝ) 1)) := by
  let _ : IsProbabilityMeasure (walkLaw (stepLaw μ)) := isProbabilityMeasure_walkLaw_proof
  let X : ℕ → Increments → ℝ := fun n ω => plainLogRatio (I n ω) n
  have hX (n : ℕ) : Measurable (X n) := by
    dsimp only [X, plainLogRatio]
    exact (Real.measurable_log.comp ((measurable_of_countable fun k : ℕ => (k : ℝ)).comp
      (measurable_lastWeakLadder n))).div_const _
  let P (n : ℕ) : ProbabilityMeasure ℝ := ⟨(walkLaw (stepLaw μ)).map (X n), inferInstance⟩
  have hQ : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  let Q : ProbabilityMeasure ℝ := ⟨volume.restrict (Icc (0 : ℝ) 1), hQ⟩
  have hP : Tendsto P atTop (𝓝 Q) := by
    apply weak_of_cdf_tendsto
    intro x
    have hm (n : ℕ) : (P n : Measure ℝ).real (Iic x) =
        (walkLaw (stepLaw μ)).real {ω | X n ω ≤ x} := by
      change ((walkLaw (stepLaw μ)).map (X n)).real (Iic x) = _
      rw [measureReal_def, Measure.map_apply (hX n) measurableSet_Iic]
      rfl
    simp_rw [hm]
    exact plain_log_cdf_all hμ x
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP
  intro f
  exact h f

end CriticalCauchyCondensation.Examples

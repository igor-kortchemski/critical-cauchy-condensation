module

public import CriticalCauchyCondensation.Defs
public import CriticalCauchyCondensation.Proofs.Lemma17
public import CriticalCauchyCondensation.Proofs.Proposition15
public import BGW.StableTrees.IndexOne.Witness
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Explicit logarithmic estimates for Examples 19 and 28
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

/-- The hypothesis of Examples 19 and 28, with the fields of `LogSquaredLocal` (restated here so that
the statement file can import this module). -/
structure LogSquaredHyp (μ : PMF ℕ) (c : ℝ) : Prop where
  critical : IsCritical μ
  pos : 0 < c
  localMass : Asymptotic atTop (fun n : ℕ => (μ n).toReal)
    (fun n => c / ((n : ℝ) ^ 2 * Real.log n ^ 2))

/-- The ratio formulation of asymptotic equivalence used by the frozen statements. -/
theorem equivalent {ι : Type*} {l : Filter ι} {f g : ι → ℝ}
    (h : CriticalCauchyCondensation.Asymptotic l f g) : f ~[l] g :=
  isEquivalent_of_tendsto_one h

/-- The reverse conversion for the ratio formulation, with a nonzero denominator. -/
theorem asymptotic {ι : Type*} {l : Filter ι} {f g : ι → ℝ}
    (h : f ~[l] g) (hg : ∀ᶠ x in l, g x ≠ 0) :
    CriticalCauchyCondensation.Asymptotic l f g :=
  (isEquivalent_iff_tendsto_one hg).mp h

/-- The logarithmic local model, totalized by clamping its argument above `exp 1`. -/
def logSquared (c x : ℝ) : ℝ := c / Real.log (max x (Real.exp 1)) ^ 2

private theorem log_max_exp_pos {x : ℝ} (_hx : 0 < x) :
    0 < Real.log (max x (Real.exp 1)) := by
  apply Real.log_pos
  exact lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) (le_max_right _ _)

private theorem log_max_ratio {d : ℝ} (hd : 0 < d) :
    Tendsto (fun x : ℝ => Real.log (max (d * x) (Real.exp 1)) /
      Real.log (max x (Real.exp 1))) atTop (𝓝 1) := by
  have h := tendsto_log_mul_add_div_log_add_atTop hd 0 0
  have htop : Tendsto (fun x : ℝ => d * x) atTop atTop := tendsto_id.const_mul_atTop hd
  apply h.congr'
  filter_upwards [eventually_gt_atTop (Real.exp 1),
    htop.eventually_gt_atTop (Real.exp 1)] with x hx hdx
  rw [max_eq_left hdx.le, max_eq_left hx.le]
  simp only [add_zero]

/-- The clamped logarithmic local model satisfies the packaged slow-variation hypotheses. -/
theorem slow_logSquared (hc : 0 < c) : CriticalCauchyCondensation.Slow (logSquared c) := by
  have hmeas : Measurable (logSquared c) := by
    unfold logSquared
    fun_prop
  refine ⟨fun x hx => div_pos hc (sq_pos_of_pos (log_max_exp_pos hx)), hmeas, ?_⟩
  intro d hd
  have hlog := (log_max_ratio hd).inv₀ one_ne_zero
  have hpow := hlog.pow 2
  simp only [inv_one, one_pow] at hpow
  apply hpow.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_id.const_mul_atTop hd).eventually_gt_atTop 0] with x hx hdx
  dsimp only [logSquared]
  have h₁ := (log_max_exp_pos hx).ne'
  have h₂ := (log_max_exp_pos hdx).ne'
  field_simp [h₁, h₂, hc.ne']

private theorem log_max_nat_ratio :
    Tendsto (fun n : ℕ => Real.log (max (n : ℝ) (Real.exp 1)) / Real.log n)
      atTop (𝓝 1) := by
  have h := (tendsto_log_mul_add_div_log_add_atTop one_pos 0 0).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (2 : ℕ)] with n hn
  have hnE : Real.exp 1 < (n : ℝ) := by
    have he : Real.exp 1 < 3 := Real.exp_one_lt_three
    exact he.trans_le (by exact_mod_cast (by omega : 3 ≤ n))
  rw [max_eq_left hnE.le]
  simp only [one_mul, add_zero, Function.comp_apply]

private theorem local_logSquared_asymptotic (hc : 0 < c) :
    CriticalCauchyCondensation.Asymptotic atTop
      (fun n : ℕ => logSquared c n / (n : ℝ) ^ 2)
      (fun n : ℕ => c / ((n : ℝ) ^ 2 * Real.log n ^ 2)) := by
  have hlog := (log_max_nat_ratio.inv₀ one_ne_zero).pow 2
  simp only [inv_one, one_pow] at hlog
  change Tendsto (fun n : ℕ => (logSquared c n / (n : ℝ) ^ 2) /
    (c / ((n : ℝ) ^ 2 * Real.log n ^ 2))) atTop (𝓝 1)
  apply hlog.congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans hn)
  have hlogn := (Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)).ne'
  have hlogm := (log_max_exp_pos hn0).ne'
  dsimp only [logSquared, Function.const_apply]
  field_simp [hc.ne', hn0.ne', hlogn, hlogm]

private theorem local_model_succ_asymptotic (hc : 0 < c) :
    CriticalCauchyCondensation.Asymptotic atTop
      (fun n : ℕ => c / (((n + 1 : ℕ) : ℝ) ^ 2 * Real.log (n + 1 : ℕ) ^ 2))
      (fun n : ℕ => c / ((n : ℝ) ^ 2 * Real.log n ^ 2)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using tendsto_natCast_div_add_atTop (1 : ℝ)
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / Real.log n) atTop (𝓝 1) := by
    have h := (tendsto_log_mul_add_div_log_add_atTop one_pos 1 0).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    apply h.congr'
    filter_upwards [] with n
    simp
  have hprod := (hn.pow 2).mul ((hlog.inv₀ one_ne_zero).pow 2)
  simp only [one_pow, inv_one, mul_one] at hprod
  change Tendsto (fun n : ℕ => (c / (((n + 1 : ℕ) : ℝ) ^ 2 * Real.log (n + 1 : ℕ) ^ 2)) /
    (c / ((n : ℝ) ^ 2 * Real.log n ^ 2))) atTop (𝓝 1)
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn'
  have hn0 : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans hn'
  have hn10 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hln := (Real.log_pos (by exact_mod_cast hn' : (1 : ℝ) < n)).ne'
  have hln1 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1) :
    (1 : ℝ) < (n + 1 : ℕ))).ne'
  push_cast
  field_simp [hc.ne', hn0.ne', hn10.ne', hln, hln1]

private theorem stepLaw_real_nat (μ : PMF ℕ) (k : ℕ) :
    (stepLaw μ).real {(k : ℤ)} = (μ (k + 1)).toReal := by
  rw [measureReal_def, stepLaw, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _), ← PMF.toMeasure_apply_singleton μ (k + 1) (measurableSet_singleton _)]
  congr 2
  ext j
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro h
    have h' : (j : ℤ) = ((k + 1 : ℕ) : ℤ) := by omega
    exact_mod_cast h'
  · rintro rfl
    simp

/-- Example 19's local hypothesis in the `HXLoc` interface. -/
theorem logSquared_hxLoc (hμ : LogSquaredHyp μ c) :
    CriticalCauchyCondensation.HXLoc (stepLaw μ) (logSquared c) := by
  refine ⟨Attraction.stepLaw_lt_neg_one μ,
    Attraction.integrable_stepLaw hμ.critical, Attraction.mean_stepLaw hμ.critical,
    slow_logSquared hμ.pos, ?_⟩
  have hlocal : CriticalCauchyCondensation.Asymptotic atTop (fun n : ℕ => (μ (n + 1)).toReal)
      (fun n : ℕ => logSquared c n / (n : ℝ) ^ 2) := by
    have hsucc : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
    apply asymptotic ((((equivalent hμ.localMass).comp_tendsto hsucc).trans
      (equivalent (local_model_succ_asymptotic hμ.pos))).trans
      (equivalent (local_logSquared_asymptotic hμ.pos)).symm)
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans hn
    dsimp only [logSquared]
    exact (div_pos (div_pos hμ.pos (sq_pos_of_pos (log_max_exp_pos hn0)))
      (sq_pos_of_pos hn0)).ne'
  simpa only [stepLaw_real_nat] using hlocal

/-- The corresponding integrated-tail hypothesis. -/
theorem logSquared_hx (hμ : LogSquaredHyp μ c) :
    CriticalCauchyCondensation.HX (stepLaw μ) (logSquared c) := by
  let h := logSquared_hxLoc hμ
  exact ⟨h.skipFree, h.integrable, h.centered, h.slow,
    nonstrictTail_div_local_tendsto_one (stepLaw μ) h.slow.pos h.slow.measurable
      h.slow.variation h.localMass⟩

/-- The density whose discrete tail is `ellStar (logSquared c)`. -/
def logDensity (c x : ℝ) : ℝ := c * (x⁻¹ / Real.log x ^ 2)

private theorem logDensity_antitone (c : ℝ) (hc : 0 ≤ c) {N : ℕ} (hN : 3 ≤ N) :
    AntitoneOn (logDensity c) (Ici (N : ℝ)) := by
  intro x hx y hy hxy
  have hx3 : (3 : ℝ) ≤ x := (by exact_mod_cast hN : (3 : ℝ) ≤ N).trans hx
  have hy3 : (3 : ℝ) ≤ y := (by exact_mod_cast hN : (3 : ℝ) ≤ N).trans hy
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hxlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hylog : 0 < Real.log y := Real.log_pos (by linarith)
  dsimp only [logDensity]
  apply mul_le_mul_of_nonneg_left _ hc
  apply (div_le_div_iff₀ (sq_pos_of_pos hylog) (sq_pos_of_pos hxlog)).2
  exact mul_le_mul (inv_le_inv₀ hy0 hx0 |>.mpr hxy)
    ((sq_le_sq₀ hxlog.le hylog.le).mpr (Real.log_le_log hx0 hxy)) (sq_nonneg _) (inv_nonneg.mpr hx0.le)

private theorem integral_logDensity (c : ℝ) {N : ℕ} (hN : 3 ≤ N) :
    (∫ x in Ioi (N : ℝ), logDensity c x) = c / Real.log N := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  rw [show logDensity c = fun x => c * (x⁻¹ / Real.log x ^ 2) from rfl,
    integral_const_mul, integral_inv_div_log_sq_Ioi hN1]
  field_simp [(Real.log_pos hN1).ne']

private theorem logDensity_tsum_eq (hc : 0 < c) {N : ℕ} (hN : 3 ≤ N) :
    (∑' j : ℕ, logDensity c ((N + j : ℕ) : ℝ)) =
      ellStar (logSquared c) N := by
  unfold ellStar indexOneIntegratedTail logDensity logSquared
  apply tsum_congr
  intro j
  have hNj : (3 : ℝ) ≤ (N + j : ℕ) := by exact_mod_cast hN.trans (Nat.le_add_right N j)
  have hNpos : (0 : ℝ) < (N + j : ℕ) := by linarith
  have hlog : 0 < Real.log ((N + j : ℕ) : ℝ) :=
    Real.log_pos (by linarith)
  push_cast at hNj hNpos hlog ⊢
  rw [Nat.floor_natCast, max_eq_left (show Real.exp 1 ≤ (N : ℝ) + (j : ℝ) by
    have he : Real.exp 1 < 3 := Real.exp_one_lt_three
    exact he.le.trans hNj)]
  field_simp [hc.ne', hNpos.ne', hlog.ne']

private theorem logDensity_summable (hc : 0 < c) {N : ℕ} (hN : 3 ≤ N) :
    Summable (fun j : ℕ => logDensity c ((N + j : ℕ) : ℝ)) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hint : IntegrableOn (logDensity c) (Ioi (N : ℝ)) :=
    (integrableOn_inv_div_log_sq_Ioi hN1).const_mul c
  have hnonneg : ∀ t ∈ Ioi (N : ℝ), 0 ≤ logDensity c t := by
    intro t ht
    have ht0 : 0 < t := (show (0 : ℝ) < N by exact_mod_cast (by omega : 0 < N)).trans ht
    exact mul_nonneg hc.le (div_nonneg (inv_nonneg.mpr ht0.le) (sq_nonneg _))
  have hanti := logDensity_antitone c hc.le hN
  have hs := (hanti.summable_of_integrableOn_Ioi hint hnonneg)
  rw [← summable_nat_add_iff N] at hs
  simpa only [Nat.cast_add, add_comm] using hs

/-- The explicit integrated logarithmic tail along positive integers. -/
theorem integratedTail_logSquared_nat (hc : 0 < c) :
    CriticalCauchyCondensation.Asymptotic atTop
      (fun n : ℕ => ellStar (logSquared c) n) (fun n : ℕ => c / Real.log n) := by
  change Tendsto (fun n : ℕ => ellStar (logSquared c) n / (c / Real.log n)) atTop (𝓝 1)
  have hupper : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) * Real.log n)) atTop (𝓝 1) := by
    have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp hnat
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (hnat.atTop_mul_atTop₀ hlog))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hlog := Real.log_pos hn1
    have hnonneg : ∀ t ∈ Ioi (n : ℝ), 0 ≤ logDensity c t := by
      intro t ht
      have ht0 : 0 < t := (show (0 : ℝ) < n by exact_mod_cast (by omega : 0 < n)).trans ht
      exact mul_nonneg hc.le (div_nonneg (inv_nonneg.mpr ht0.le) (sq_nonneg _))
    have hsum := logDensity_summable hc hn
    have hsumGlobal : Summable (fun n : ℕ => logDensity c n) := by
      rw [← summable_nat_add_iff n]
      simpa only [Nat.cast_add, add_comm] using hsum
    have hlow := (logDensity_antitone c hc.le hn).integral_le_tsum_comp_add n hsumGlobal hnonneg
    rw [integral_logDensity c hn] at hlow
    have hlow' : c / Real.log n ≤ ∑' j : ℕ, logDensity c ((n + j : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, add_comm] using hlow
    rw [logDensity_tsum_eq hc hn] at hlow'
    exact (le_div_iff₀ (div_pos hc hlog)).mpr (by simpa [mul_comm] using hlow')
  · filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hn0 : (0 : ℝ) < n := zero_lt_one.trans hn1
    have hlog := Real.log_pos hn1
    have hint : IntegrableOn (logDensity c) (Ioi (n : ℝ)) :=
      (integrableOn_inv_div_log_sq_Ioi hn1).const_mul c
    have hnonneg : ∀ t ∈ Ioi (n : ℝ), 0 ≤ logDensity c t := by
      intro t ht
      have ht0 : 0 < t := (show (0 : ℝ) < n by exact_mod_cast (by omega : 0 < n)).trans ht
      exact mul_nonneg hc.le (div_nonneg (inv_nonneg.mpr ht0.le) (sq_nonneg _))
    have hup := (logDensity_antitone c hc.le hn).tsum_comp_add_le_integral n hint hnonneg
    rw [integral_logDensity c hn] at hup
    rw [← logDensity_tsum_eq hc hn]
    have hsplit : (∑' j : ℕ, logDensity c ((n + j : ℕ) : ℝ)) =
        logDensity c n + ∑' j : ℕ, logDensity c ((j + n + 1 : ℕ) : ℝ) := by
      calc
        _ = logDensity c n + ∑' j : ℕ, logDensity c ((n + (j + 1) : ℕ) : ℝ) := by
          simpa using (logDensity_summable hc hn).tsum_eq_zero_add
        _ = _ := by
          congr 1
          apply tsum_congr
          intro j
          rw [show n + (j + 1) = j + n + 1 by omega]
    rw [hsplit]
    have hbound : (∑' j : ℕ, logDensity c ((j + n + 1 : ℕ) : ℝ)) ≤ c / Real.log n := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, add_comm (n : ℝ) 1,
        ← Nat.cast_add] using hup
    have hd : 1 / ((n : ℝ) * Real.log n) * (c / Real.log n) = logDensity c n := by
      dsimp only [logDensity]
      field_simp [hc.ne', hn0.ne', hlog.ne']
    apply (div_le_iff₀ (div_pos hc hlog)).mpr
    rw [add_mul, one_mul, hd]
    simpa only [add_comm] using add_le_add_right hbound (logDensity c n)


/-- The explicit integrated logarithmic tail, with a real argument. -/
theorem integratedTail_logSquared (hc : 0 < c) :
    CriticalCauchyCondensation.Asymptotic atTop (ellStar (logSquared c))
      (fun x : ℝ => c / Real.log x) := by
  have h₁ := (equivalent (integratedTail_logSquared_nat hc)).comp_tendsto
    (tendsto_nat_floor_atTop : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop)
  have h₂ : (fun x : ℝ => c / Real.log (⌊x⌋₊ : ℕ)) ~[atTop]
      (fun x : ℝ => c / Real.log x) :=
    (IsEquivalent.refl (u := fun _ : ℝ => c)).div
      ((Asymptotics.isEquivalent_nat_floor (R := ℝ)).log tendsto_id)
  apply asymptotic ((h₁.trans h₂).congr_left (Eventually.of_forall fun x => by
    simp only [Function.comp_apply, ellStar, indexOneIntegratedTail, Nat.floor_natCast]))
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact (div_pos hc (Real.log_pos hx)).ne'

private theorem logSquared_tendsto_zero (_hc : 0 < c) :
    Tendsto (logSquared c) atTop (𝓝 0) := by
  have hmax : Tendsto (fun x : ℝ => max x (Real.exp 1)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_id
    filter_upwards [] with x
    exact le_max_left _ _
  have hlog := Real.tendsto_log_atTop.comp hmax
  have hinv := (tendsto_pow_atTop (n := 2) (by norm_num)).comp hlog |>.inv_tendsto_atTop
  have h : Tendsto (logSquared c) atTop (𝓝 (c * 0)) := by
    apply (hinv.const_mul c).congr'
    filter_upwards [] with x
    simp only [Function.comp_apply, Pi.inv_apply, logSquared, div_eq_mul_inv]
  simpa only [mul_zero] using h


/-- The norming sequence in Example 19. -/
theorem norming_logSquared (hμ : LogSquaredHyp μ c)
    (ha : IsNorming (stepLaw μ) a) :
    CriticalCauchyCondensation.Asymptotic atTop a (fun n => c * n / Real.log n ^ 2) := by
  let hLoc := logSquared_hxLoc hμ
  have hs := CauchyFunctionalLimit.indexOneStepLaw (logSquared_hx hμ)
  have haTop : Tendsto a atTop atTop := hs.tendsto_scale_atTop ha
  have hscale : CriticalCauchyCondensation.Asymptotic atTop a
      (fun n : ℕ => (n : ℝ) * logSquared c (a n)) :=
    hs.tendsto_scale_div_nat_mul hLoc.slow.pos hLoc.slow.measurable hLoc.slow.variation
      hLoc.localMass ha
  have hLzero : Tendsto (fun n : ℕ => logSquared c (a n)) atTop (𝓝 0) :=
    (logSquared_tendsto_zero hμ.pos).comp haTop
  have ha_div_n : Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 0) := by
    have hprod := hscale.mul hLzero
    simp only [mul_zero] at hprod
    apply hprod.congr'
    filter_upwards [haTop.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n han hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hL : logSquared c (a n) ≠ 0 := (hLoc.slow.pos _ han).ne'
    field_simp [hn0.ne', hL]
  have hlogn : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglogn : Tendsto (fun n : ℕ => Real.log (Real.log n) / Real.log n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlogn
  have hloglogzero : Tendsto (fun n : ℕ =>
      Real.log (Real.log (max (a n) (Real.exp 1))) / Real.log n) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hloglogn
    · filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
      have hlogmax : 1 ≤ Real.log (max (a n) (Real.exp 1)) := by
        have h := Real.log_le_log (Real.exp_pos 1) (le_max_right (a n) (Real.exp 1))
        simpa only [Real.log_exp] using h
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      exact div_nonneg (Real.log_nonneg hlogmax) (Real.log_nonneg hn1)
    · filter_upwards [haTop.eventually_ge_atTop (Real.exp 1),
        haTop.eventually_gt_atTop 1, ha_div_n.eventually_lt_const zero_lt_one,
        eventually_ge_atTop (3 : ℕ)] with n han ha1 hadiv hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      have ha0 : 0 < a n := zero_lt_one.trans ha1
      have han_le : a n ≤ n := ((div_lt_one hn0).mp hadiv).le
      have hlogle : Real.log (a n) ≤ Real.log n := Real.log_le_log ha0 han_le
      have hloglogle : Real.log (Real.log (a n)) ≤ Real.log (Real.log n) :=
        Real.log_le_log (Real.log_pos ha1) hlogle
      rw [max_eq_left han]
      exact div_le_div_of_nonneg_right hloglogle (Real.log_pos hn1).le
  have hlogL : Tendsto (fun n : ℕ => Real.log (logSquared c (a n)) / Real.log n)
      atTop (𝓝 0) := by
    have hconst := (tendsto_const_nhds (x := Real.log c)).div_atTop hlogn
    have hlim := hconst.sub (hloglogzero.const_mul (2 : ℝ))
    simp only [mul_zero, sub_zero] at hlim
    apply hlim.congr'
    filter_upwards [haTop.eventually_gt_atTop 0] with n han
    have hlogmax := (log_max_exp_pos han).ne'
    rw [show Real.log (logSquared c (a n)) = Real.log c -
        2 * Real.log (Real.log (max (a n) (Real.exp 1))) by
      dsimp only [logSquared]
      rw [Real.log_div hμ.pos.ne' (sq_pos_of_pos (log_max_exp_pos han)).ne', Real.log_pow]
      ring]
    ring
  have hlogratio : Tendsto (fun n : ℕ => Real.log (a n) / Real.log n) atTop (𝓝 1) := by
    have hsmall := (hscale.log one_ne_zero).div_atTop hlogn
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).add (hlogL.add hsmall)
    simp only [add_zero] at hlim
    apply hlim.congr'
    filter_upwards [haTop.eventually_gt_atTop 0, eventually_gt_atTop (1 : ℕ)] with n han hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans hn
    have hL : logSquared c (a n) ≠ 0 := (hLoc.slow.pos _ han).ne'
    have hln : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)).ne'
    rw [Real.log_div han.ne' (mul_ne_zero hn0.ne' hL), Real.log_mul hn0.ne' hL]
    field_simp [hln]
    ring
  have hmaxratio : Tendsto (fun n : ℕ =>
      Real.log n / Real.log (max (a n) (Real.exp 1))) atTop (𝓝 1) := by
    have h := hlogratio.inv₀ one_ne_zero
    simp only [inv_div, inv_one] at h
    apply h.congr'
    filter_upwards [haTop.eventually_ge_atTop (Real.exp 1)] with n hn
    rw [max_eq_left hn]
  have hprod := hscale.mul (hmaxratio.pow 2)
  simp only [one_pow, mul_one] at hprod
  change Tendsto (fun n : ℕ => a n / (c * n / Real.log n ^ 2)) atTop (𝓝 1)
  apply hprod.congr'
  filter_upwards [haTop.eventually_gt_atTop 0, eventually_gt_atTop (1 : ℕ)] with n han hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans hn
  have hlogmax := (log_max_exp_pos han).ne'
  have hlogn0 := (Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)).ne'
  dsimp only [logSquared]
  field_simp [hμ.pos.ne', hn0.ne', hlogmax, hlogn0]


private theorem log_ratio_of_linear_log_pow (hc : 0 < c) (p : ℕ) {f : ℕ → ℝ}
    (hfTop : Tendsto f atTop atTop)
    (hf : CriticalCauchyCondensation.Asymptotic atTop f
      (fun n : ℕ => c * n / Real.log n ^ p)) :
    Tendsto (fun n : ℕ => Real.log (f n) / Real.log n) atTop (𝓝 1) := by
  let g : ℕ → ℝ := fun n => c * n / Real.log n ^ p
  have hgTop : Tendsto g atTop atTop := (equivalent hf).tendsto_atTop hfTop
  have hlogn : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglogn : Tendsto (fun n : ℕ => Real.log (Real.log n) / Real.log n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlogn
  have hlogg : Tendsto (fun n : ℕ => Real.log (g n) / Real.log n) atTop (𝓝 1) := by
    have hconst := (tendsto_const_nhds (x := Real.log c)).div_atTop hlogn
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).add
      (hconst.sub (hloglogn.const_mul (p : ℝ)))
    simp only [mul_zero, sub_zero, add_zero] at hlim
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans hn
    have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    dsimp only [g]
    rw [Real.log_div (mul_ne_zero hc.ne' hn0.ne') (pow_ne_zero p hln.ne'),
      Real.log_mul hc.ne' hn0.ne', Real.log_pow]
    field_simp [hln.ne']
    ring
  have hlogEquiv := (equivalent hf).log hgTop
  have hlogdiv : CriticalCauchyCondensation.Asymptotic atTop
      (fun n => Real.log (f n)) (fun n => Real.log (g n)) := by
    apply asymptotic hlogEquiv
    filter_upwards [hgTop.eventually_gt_atTop 1] with n hn
    exact (Real.log_pos hn).ne'
  have hprod := hlogdiv.mul hlogg
  simp only [mul_one] at hprod
  apply hprod.congr'
  filter_upwards [hgTop.eventually_gt_atTop 1, eventually_gt_atTop (1 : ℕ)] with n hgn hn
  have hlogg0 := (Real.log_pos hgn).ne'
  have hlogn0 := (Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)).ne'
  field_simp [hlogg0, hlogn0]

/-- The integrated logarithmic tail evaluated at the norming sequence. -/
theorem integratedTail_norming_logSquared (hμ : LogSquaredHyp μ c)
    (ha : IsNorming (stepLaw μ) a) :
    CriticalCauchyCondensation.Asymptotic atTop (fun n => ellStar (logSquared c) (a n))
      (fun n => c / Real.log n) := by
  have hs := CauchyFunctionalLimit.indexOneStepLaw (logSquared_hx hμ)
  have haTop : Tendsto a atTop atTop := hs.tendsto_scale_atTop ha
  have hnorm := norming_logSquared hμ ha
  have hloga := log_ratio_of_linear_log_pow hμ.pos 2 haTop hnorm
  have h₁ := (equivalent (integratedTail_logSquared hμ.pos)).comp_tendsto haTop
  have h₂ : (fun n : ℕ => c / Real.log (a n)) ~[atTop] (fun n => c / Real.log n) :=
    (IsEquivalent.refl (u := fun _ : ℕ => c)).div (isEquivalent_of_tendsto_one hloga)
  apply asymptotic (h₁.trans h₂)
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  exact (div_pos hμ.pos (Real.log_pos (by exact_mod_cast hn))).ne'

/-- The last two conjuncts of Example 19 use this ladder-tail estimate. -/
theorem ladderTail_logSquared (hμ : LogSquaredHyp μ c)
    (ha : IsNorming (stepLaw μ) a) :
    CriticalCauchyCondensation.Asymptotic atTop (weakLadderTail (stepLaw μ))
      (fun n => c / Real.log n) := by
  have hl := lemma17_ladder_asymptotics_proof (logSquared_hxLoc hμ) ha
  apply asymptotic (((equivalent hl.1).trans (equivalent hl.2)).trans
    (equivalent (integratedTail_norming_logSquared hμ ha)))
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  exact (div_pos hμ.pos (Real.log_pos (by exact_mod_cast hn))).ne'

/-- The signed centering estimate in Example 19. -/
theorem centering_logSquared (hμ : LogSquaredHyp μ c)
    (ha : IsNorming (stepLaw μ) a) :
    CriticalCauchyCondensation.Asymptotic atTop (b (stepLaw μ) a)
      (fun n => -(c * n / Real.log n)) := by
  have hc := (berger_lemma73_center_proof (logSquared_hx hμ) ha).1
  have he := integratedTail_norming_logSquared hμ ha
  have hprod := hc.mul he
  simp only [mul_one] at hprod
  apply hprod.congr'
  filter_upwards [(CauchyFunctionalLimit.indexOneStepLaw (logSquared_hx hμ)).tendsto_scale_atTop ha
      |>.eventually_gt_atTop 0, eventually_gt_atTop (1 : ℕ),
    he.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n han hn hev
  have hn0 : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans hn
  have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have he0 : ellStar (logSquared c) (a n) ≠ 0 := by
    intro hz
    simp only [hz, zero_div] at hev
    exact (lt_irrefl 0 hev)
  field_simp [hμ.pos.ne', hn0.ne', hln.ne', he0]


/-- The absolute centering estimate. -/
theorem absCentering_logSquared (hμ : LogSquaredHyp μ c)
    (ha : IsNorming (stepLaw μ) a) :
    CriticalCauchyCondensation.Asymptotic atTop (fun n => |b (stepLaw μ) a n|)
      (fun n => c * n / Real.log n) := by
  have hc := centering_logSquared hμ ha
  have hneg := (berger_lemma73_center_proof (logSquared_hx hμ) ha).2
  apply hc.congr'
  filter_upwards [hneg.eventually (Iio_mem_atBot (0 : ℝ)), eventually_gt_atTop (1 : ℕ)] with n hb hn
  simp only [abs_of_neg hb]
  ring

private theorem logSquared_seq_asymptotic (hc : 0 < c) {f : ℕ → ℝ}
    (hfTop : Tendsto f atTop atTop)
    (hlog : Tendsto (fun n : ℕ => Real.log (f n) / Real.log n) atTop (𝓝 1)) :
    CriticalCauchyCondensation.Asymptotic atTop (fun n => logSquared c (f n))
      (fun n => c / Real.log n ^ 2) := by
  have hpow := (hlog.inv₀ one_ne_zero).pow 2
  simp only [inv_one, one_pow] at hpow
  change Tendsto (fun n : ℕ => logSquared c (f n) / (c / Real.log n ^ 2)) atTop (𝓝 1)
  apply hpow.congr'
  filter_upwards [hfTop.eventually_ge_atTop (Real.exp 1), eventually_gt_atTop (1 : ℕ)] with n hf hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans hn
  have hf0 : 0 < f n := by
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    exact he.trans_le hf
  have hlogf := (log_max_exp_pos hf0).ne'
  have hlogn := (Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)).ne'
  dsimp only [logSquared]
  rw [max_eq_left hf]
  field_simp [hc.ne', hn0.ne', hlogf, hlogn]

private theorem logSquared_absCentering_asymptotic (hμ : LogSquaredHyp μ c)
    (ha : IsNorming (stepLaw μ) a) :
    CriticalCauchyCondensation.Asymptotic atTop (fun n => logSquared c |b (stepLaw μ) a n|)
      (fun n => c / Real.log n ^ 2) := by
  have hs := CauchyFunctionalLimit.indexOneStepLaw (logSquared_hx hμ)
  have hbTop := (cauchy_truncCentering_eventually_neg_and_abs_tendsto hs
    (logSquared_hx hμ).centered ha).2
  have hb := absCentering_logSquared hμ ha
  exact logSquared_seq_asymptotic hμ.pos hbTop
    (log_ratio_of_linear_log_pow hμ.pos 1 hbTop (by simpa only [pow_one] using hb))

private theorem measureReal_abs_tail_eq_rightTail {ν : Measure ℤ} (hskip : ν (Iio (-1)) = 0)
    {B : ℝ} (hB : 1 < B) : ν.real {z : ℤ | B ≤ |(z : ℝ)|} = rightTail ν B := by
  change ν {z : ℤ | z < -1} = 0 at hskip
  apply measureReal_congr
  have hae : ∀ᵐ z : ℤ ∂ν, -1 ≤ z := by
    rw [ae_iff]
    simpa only [not_le] using hskip
  filter_upwards [hae] with z hz
  have hz' : (-1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  apply propext
  by_cases hz0 : 0 ≤ (z : ℝ)
  · rw [abs_of_nonneg hz0]
  · have hzlt : (z : ℝ) < 0 := lt_of_not_ge hz0
    rw [abs_of_neg hzlt]
    constructor <;> intro h <;> linarith

/-- The ordinary right tail at the absolute centering. -/
theorem rightTail_absCentering_logSquared (hμ : LogSquaredHyp μ c)
    (ha : IsNorming (stepLaw μ) a) :
    CriticalCauchyCondensation.Asymptotic atTop
      (fun n => rightTail (stepLaw μ) |b (stepLaw μ) a n|)
      (fun n => 1 / (n * Real.log n)) := by
  have hs := CauchyFunctionalLimit.indexOneStepLaw (logSquared_hx hμ)
  have hbTop := (cauchy_truncCentering_eventually_neg_and_abs_tendsto hs
    (logSquared_hx hμ).centered ha).2
  have hb := absCentering_logSquared hμ ha
  have hL := logSquared_absCentering_asymptotic hμ ha
  have hden : (fun n => logSquared c |b (stepLaw μ) a n| / |b (stepLaw μ) a n|) ~[atTop]
      (fun n : ℕ => 1 / ((n : ℝ) * Real.log n)) := by
    apply ((equivalent hL).div (equivalent hb)).congr_right
    filter_upwards [hbTop.eventually_gt_atTop 0, eventually_gt_atTop (1 : ℕ)] with n hb0 hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans hn
    have hln := (Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)).ne'
    dsimp only [Pi.div_apply]
    field_simp [hμ.pos.ne', hn0.ne', hb0.ne', hln]
  have htail := (logSquared_hx hμ).tail.comp hbTop
  apply asymptotic ((equivalent htail).trans hden)
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans hn
  have hln := Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)
  positivity

/-- The absolute jump-tail estimate in Example 19. -/
theorem jumpTail_logSquared (hμ : LogSquaredHyp μ c)
    (ha : IsNorming (stepLaw μ) a) :
    CriticalCauchyCondensation.Asymptotic atTop
      (fun n => (stepLaw μ).real {z : ℤ | |b (stepLaw μ) a n| ≤ |(z : ℝ)|})
      (fun n => 1 / (n * Real.log n)) := by
  have hs := CauchyFunctionalLimit.indexOneStepLaw (logSquared_hx hμ)
  have hbTop := (cauchy_truncCentering_eventually_neg_and_abs_tendsto hs
    (logSquared_hx hμ).centered ha).2
  have hright := rightTail_absCentering_logSquared hμ ha
  apply hright.congr'
  filter_upwards [hbTop.eventually_gt_atTop 1] with n hn
  rw [measureReal_abs_tail_eq_rightTail (logSquared_hx hμ).skipFree hn]

/-- The BGW survival-tail estimate in Example 19. -/
theorem survivalTail_logSquared (hμ : LogSquaredHyp μ c)
    (ha : IsNorming (stepLaw μ) a) :
    CriticalCauchyCondensation.Asymptotic atTop (survivalTail (stepLaw μ))
      (fun n => 1 / (c * n)) := by
  have hbig := corollary14_big_jump_factor_proof (logSquared_hx hμ) ha
  have hright := rightTail_absCentering_logSquared hμ ha
  have hladder := ladderTail_logSquared hμ ha
  have hprod : (fun n => survivalTail (stepLaw μ) n * weakLadderTail (stepLaw μ) n) ~[atTop]
      (fun n : ℕ => 1 / ((n : ℝ) * Real.log n)) :=
    (equivalent hbig).symm.trans (equivalent hright)
  have hmain := hprod.div (equivalent hladder)
  have hcancel : (fun n => survivalTail (stepLaw μ) n * weakLadderTail (stepLaw μ) n /
      weakLadderTail (stepLaw μ) n) =ᶠ[atTop] survivalTail (stepLaw μ) := by
    filter_upwards [hladder.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with n hn
    have hw : weakLadderTail (stepLaw μ) n ≠ 0 := by
      intro hz
      simp only [hz, zero_div] at hn
      exact (lt_irrefl 0 hn).elim
    field_simp [hw]
  have hfinal := hmain.congr_left hcancel
  have heq : ((fun n : ℕ => 1 / ((n : ℝ) * Real.log n)) / (fun n : ℕ => c / Real.log n)) =ᶠ[atTop]
      (fun n : ℕ => 1 / (c * n)) := by
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans hn
    have hln := (Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)).ne'
    dsimp only [Pi.div_apply]
    field_simp [hμ.pos.ne', hn0.ne', hln]
  apply asymptotic (hfinal.congr_right heq)
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans hn
  exact div_ne_zero one_ne_zero (mul_ne_zero hμ.pos.ne' hn0.ne')

/-- All five orders in Example 19. -/
theorem orders_logSquared (hμ : LogSquaredHyp μ c)
    (ha : IsNorming (stepLaw μ) a) :
    CriticalCauchyCondensation.Asymptotic atTop a (fun n => c * n / Real.log n ^ 2) ∧
    CriticalCauchyCondensation.Asymptotic atTop (b (stepLaw μ) a)
      (fun n => -(c * n / Real.log n)) ∧
    CriticalCauchyCondensation.Asymptotic atTop
      (fun n => (stepLaw μ).real {z : ℤ | |b (stepLaw μ) a n| ≤ |(z : ℝ)|})
      (fun n => 1 / (n * Real.log n)) ∧
    CriticalCauchyCondensation.Asymptotic atTop (survivalTail (stepLaw μ))
      (fun n => 1 / (c * n)) ∧
    CriticalCauchyCondensation.Asymptotic atTop (weakLadderTail (stepLaw μ))
      (fun n => c / Real.log n) :=
  ⟨norming_logSquared hμ ha, centering_logSquared hμ ha, jumpTail_logSquared hμ ha,
    survivalTail_logSquared hμ ha, ladderTail_logSquared hμ ha⟩

end CriticalCauchyCondensation.Examples

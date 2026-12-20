module

public import CriticalCauchyCondensation.Proofs.RichierProposition62.OffspringSeries
import all BGW.Analysis.RegularVariation.GeneratingTauberian

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccTailLimitsListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTailLimitsGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTailLimitsMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace RichierProposition62

open scoped BigOperators Classical

theorem tendsto_tailGF_one : Tendsto tailGF (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  rw [← map_totalSizeGF, tendsto_map'_iff]
  have hid : Tendsto (fun s : ℝ => s) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := tendsto_totalSizeGF.mono_right nhdsWithin_le_nhds
  have h := ((ht.div hid one_ne_zero).mul
    (tendsto_inv_atTop_zero.comp totalSizeSlope_atTop)).const_sub 1
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_unitInterval] with s hs
  rw [Function.comp_apply, tailGF_comp_totalSizeGF hs, totalSizeSlope]
  have ht := totalSizeGF_mem hs
  field_simp [hs.1.ne', sub_ne_zero.mpr hs.2.ne', sub_ne_zero.mpr ht.2.ne']

private theorem sum_ofReal_offspringTail :
    (∑' k : ℕ, ENNReal.ofReal (offspringTail k)) = 1 := by
  have hG : Tendsto (fun z => ENNReal.ofReal (tailGF z)) (𝓝[<] 1) (𝓝 1) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.tendsto_ofReal tendsto_tailGF_one
  have hs (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) :
      ENNReal.ofReal (tailGF z) =
        ∑' k : ℕ, ENNReal.ofReal (offspringTail k * z ^ k) := by
    rw [tailGF, ENNReal.ofReal_tsum_of_nonneg
      (fun k => mul_nonneg (offspringTail_nonneg k) (pow_nonneg hz.1.le _))
      (Summable.of_nonneg_of_le
        (fun k => mul_nonneg (offspringTail_nonneg k) (pow_nonneg hz.1.le _))
        (fun k => mul_le_of_le_one_left (pow_nonneg hz.1.le _) (offspringTail_le_one k))
        (summable_geometric_of_lt_one hz.1.le hz.2))]
  refine le_antisymm (ENNReal.tsum_le_of_sum_range_le fun N => ?_) (le_of_tendsto hG ?_)
  · have hh : Tendsto
        (fun z : ℝ => ∑ k ∈ Finset.range N, ENNReal.ofReal (offspringTail k * z ^ k))
        (𝓝[<] 1) (𝓝 (∑ k ∈ Finset.range N, ENNReal.ofReal (offspringTail k))) := by
      have hc : Continuous
          (fun z : ℝ => ∑ k ∈ Finset.range N, ENNReal.ofReal (offspringTail k * z ^ k)) :=
        continuous_finsetSum _ fun k _ =>
          ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow k))
      simpa only [one_pow, mul_one] using
        (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    apply le_of_tendsto_of_tendsto hh hG
    filter_upwards [eventually_unitInterval] with z hz
    rw [hs z hz]
    exact ENNReal.sum_le_tsum _
  · filter_upwards [eventually_unitInterval] with z hz
    rw [hs z hz]
    exact ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right (offspringTail_nonneg k) (pow_le_one₀ hz.1.le hz.2.le))

theorem offspringPMF_critical : IsCritical offspringPMF := by
  change (∑' m : ℕ, (m : ℝ≥0∞) * offspringPMF m) = 1
  rw [← sum_ofReal_offspringTail]
  calc
    _ = ∑' m : ℕ, ∑' k : ℕ, if k < m then offspringWeight m else 0 := by
      apply tsum_congr
      intro m
      rw [tsum_eq_sum (s := Finset.range m)]
      · symm
        calc
          _ = ∑ _k ∈ Finset.range m, offspringWeight m := by
            apply Finset.sum_congr rfl
            intro k hk
            exact ite_eq_left (Finset.mem_range.mp hk)
          _ = _ := by simp [offspringPMF_apply]
      · intro k hk
        exact ite_eq_right (fun h => hk (Finset.mem_range.mpr h))
    _ = ∑' k : ℕ, ∑' m : ℕ, if k < m then offspringWeight m else 0 := ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro k
      rw [offspringTail, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),
        PMF.toMeasure_apply_eq_tsum]
      simp only [Set.indicator, Set.mem_Ici, Nat.succ_le_iff, offspringPMF_apply]

private theorem tailDerivative_comp {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    tailDerivative (totalSizeGF s) * totalSizeDerivative s *
        (s * (1 - totalSizeGF s)) ^ 2 =
      (1 - s) * (totalSizeGF s * totalSizeSlope s - s * totalSizeDerivative s) := by
  have hT := hasDerivAt_totalSizeGF hs
  have hid := hasDerivAt_id s
  have hC := hasDerivAt_const s (1 : ℝ)
  have ht := totalSizeGF_mem hs
  have hn := (hC.sub hid).mul hT
  have hd := hid.mul (hC.sub hT)
  have hr := hC.sub (hn.div hd (mul_ne_zero hs.1.ne' (sub_ne_zero.mpr ht.2.ne')))
  have h := (hasDerivAt_tailGF ht).comp s hT
  have he : tailGF ∘ totalSizeGF =ᶠ[𝓝 s]
      fun t => 1 - (1 - t) * totalSizeGF t / (t * (1 - totalSizeGF t)) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    exact tailGF_comp_totalSizeGF ht
  have hh := (h.congr_of_eventuallyEq he.symm).unique hr
  simp only [id_eq, Pi.sub_apply, Pi.mul_apply, zero_sub, one_mul] at hh
  rw [totalSizeSlope]
  field_simp [hs.1.ne', sub_ne_zero.mpr hs.2.ne', sub_ne_zero.mpr ht.2.ne'] at hh ⊢
  linear_combination hh

theorem tendsto_tailDerivative :
    Tendsto (fun z : ℝ => (1 - z) * (-Real.log (1 - z)) ^ 2 * tailDerivative z)
      (𝓝[<] 1) (𝓝 1) := by
  rw [← map_totalSizeGF, tendsto_map'_iff]
  let V : ℝ → ℝ := fun s => -Real.log (1 - s)
  have hid : Tendsto (fun s : ℝ => s) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (tendsto_totalSizeGF_mul_slope_sub.mul
    (boundaryLog_comp_totalSizeGF_ratio.pow 2)).div
    (((hid.pow 2).mul totalSizeDerivative_div_boundaryLog).mul totalSizeSlope_div_boundaryLog)
    (by norm_num)
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_unitInterval,
    tendsto_boundaryLog.eventually (eventually_gt_atTop 0),
    totalSizeDerivative_div_boundaryLog.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with s hs hV hd
  change 0 < V s at hV
  change 0 < totalSizeDerivative s / V s at hd
  have hd' := ((div_pos_iff_of_pos_right hV).mp hd).ne'
  have ht := totalSizeGF_mem hs
  have he := tailDerivative_comp hs
  have hSlope : totalSizeSlope s ≠ 0 :=
    (div_pos (sub_pos.mpr ht.2) (sub_pos.mpr hs.2)).ne'
  change (totalSizeGF s * totalSizeSlope s - s * totalSizeDerivative s) *
      (Real.log (1 - totalSizeGF s) / Real.log (1 - s)) ^ 2 /
      (s ^ 2 * (totalSizeDerivative s / V s) * (totalSizeSlope s / V s)) = _
  have hB : (1 - s) * totalSizeSlope s = 1 - totalSizeGF s := by
    rw [totalSizeSlope, mul_div_cancel₀ _ (sub_ne_zero.mpr hs.2.ne')]
  have hcore : (totalSizeGF s * totalSizeSlope s - s * totalSizeDerivative s) /
      (s ^ 2 * totalSizeDerivative s * totalSizeSlope s) =
        (1 - totalSizeGF s) * tailDerivative (totalSizeGF s) := by
    apply (div_eq_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hs.1.ne') hd') hSlope)).mpr
    apply mul_left_cancel₀ (sub_ne_zero.mpr hs.2.ne')
    linear_combination -he -
      ((1 - totalSizeGF s) * tailDerivative (totalSizeGF s) * totalSizeDerivative s * s ^ 2) * hB
  simp only [Function.comp_apply]
  calc
    _ = ((totalSizeGF s * totalSizeSlope s - s * totalSizeDerivative s) /
        (s ^ 2 * totalSizeDerivative s * totalSizeSlope s)) *
          (-Real.log (1 - totalSizeGF s)) ^ 2 := by
      have hlog : Real.log (1 - s) ≠ 0 := neg_ne_zero.mp hV.ne'
      rw [← neg_div_neg_eq (Real.log (1 - totalSizeGF s)) (Real.log (1 - s))]
      dsimp only [V]
      field_simp [hlog, hd', hSlope, hs.1.ne']
    _ = _ := by rw [hcore]; ring

private def weightedTailSeries (x : ℝ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) * offspringTail k * generatingBase x ^ k

private theorem weightedTailSeries_eq (x : ℝ) :
    weightedTailSeries x = generatingBase x * tailDerivative (generatingBase x) := by
  let z := generatingBase x
  have hz : z ∈ Ico (0 : ℝ) 1 := generatingBase_mem_Ico x
  let f : ℕ → ℝ := fun k => (k : ℝ) * offspringTail k * z ^ k
  have hf (k : ℕ) : 0 ≤ f k := by
    change 0 ≤ (k : ℝ) * offspringTail k * z ^ k
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (offspringTail_nonneg k)) (pow_nonneg hz.1 _)
  have h : Summable f := by
    refine Summable.of_nonneg_of_le hf
      (f := fun k : ℕ => (k : ℝ) * z ^ k) (fun k => ?_) ?_
    · dsimp [f]
      calc
        _ ≤ ((k : ℝ) * 1) * z ^ k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (offspringTail_le_one k) (Nat.cast_nonneg _))
            (pow_nonneg hz.1 _)
        _ = _ := by rw [mul_one]
    · exact (hasSum_coe_mul_geometric_of_norm_lt_one
        (by simpa only [Real.norm_eq_abs, abs_of_nonneg hz.1] using hz.2)).summable
  change (∑' k : ℕ, f k) = z * tailDerivative z
  rw [h.tsum_eq_zero_add, tailDerivative, ← tsum_mul_left]
  simp only [f, Nat.cast_zero, zero_mul, zero_add]
  apply tsum_congr
  intro k
  rw [Nat.cast_add, Nat.cast_one, pow_succ]
  ring

private theorem tendsto_generatingBase :
    Tendsto generatingBase atTop (𝓝[<] (1 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun x => (generatingBase_mem_Ico x).2⟩
  have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_sub 1
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  simp [generatingBase, max_eq_right hx]

private theorem weightedTailSeries_norm :
    Tendsto (fun x => weightedTailSeries x * (Real.log x) ^ 2 / x) atTop (𝓝 1) := by
  have h := (tendsto_tailDerivative.comp tendsto_generatingBase).mul
    (tendsto_generatingBase.mono_right nhdsWithin_le_nhds)
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [weightedTailSeries_eq]
  have hb : 1 - generatingBase x = x⁻¹ := by
    simp [generatingBase, max_eq_right hx.le]
  simp only [Function.comp_apply, hb, Real.log_inv, neg_neg]
  ring

private theorem log_mul_ratio {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => Real.log (c * x) / Real.log x) atTop (𝓝 1) := by
  have h := (Real.isLittleO_const_log_atTop (c := Real.log c)).tendsto_div_nhds_zero.const_add 1
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [Real.log_mul hc.ne' (zero_lt_one.trans hx).ne']
  field_simp [(Real.log_pos hx).ne']
  ring

private theorem weightedTailSeries_regVary : IsRegVaryAtTop weightedTailSeries 1 := by
  intro c hc
  have hx : Tendsto (fun x : ℝ => c * x) atTop atTop :=
    tendsto_id.const_mul_atTop hc
  have h := ((weightedTailSeries_norm.comp hx).div weightedTailSeries_norm one_ne_zero).div
    ((log_mul_ratio hc).pow 2) (by norm_num)
  have hl := h.const_mul c
  simp only [div_one, one_pow, mul_one, Real.rpow_one] at hl ⊢
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), hx.eventually (eventually_gt_atTop (1 : ℝ)),
    weightedTailSeries_norm.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with x h₁ h₂ h₃
  have hF : weightedTailSeries x ≠ 0 := by
    intro he
    rw [he, zero_mul, zero_div] at h₃
    exact (lt_irrefl _) h₃
  change c * ((weightedTailSeries (c * x) * Real.log (c * x) ^ 2 / (c * x)) /
    (weightedTailSeries x * Real.log x ^ 2 / x) / (Real.log (c * x) / Real.log x) ^ 2) =
      weightedTailSeries (c * x) / weightedTailSeries x
  field_simp [hc.ne', (zero_lt_one.trans h₁).ne', (Real.log_pos h₁).ne',
    (Real.log_pos h₂).ne', hF]

/-- The offspring tail at `n+1` with its exact logarithmic normalization. -/
theorem tendsto_offspringTail :
    Tendsto (fun n : ℕ => (n : ℝ) * offspringTail n * Real.log n ^ 2) atTop (𝓝 1) := by
  have h := (weighted_density offspringTail_nonneg offspringTail_antitone weightedTailSeries_regVary).mul
    (weightedTailSeries_norm.comp tendsto_natCast_atTop_atTop)
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ),
    tendsto_natCast_atTop_atTop.eventually
      (weightedTailSeries_norm.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)))] with n hn h₃
  change 0 < weightedTailSeries n * Real.log n ^ 2 / n at h₃
  have hF : weightedTailSeries n ≠ 0 := by
    intro he
    rw [he, zero_mul, zero_div] at h₃
    exact (lt_irrefl _) h₃
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hn).ne'
  change (n : ℝ) ^ 2 * offspringTail n / weightedTailSeries n *
    (weightedTailSeries n * Real.log n ^ 2 / n) = _
  field_simp [hF, hn']

/-- The slowly varying function in the statement. -/
@[expose] def offspringSlowScale (x : ℝ) : ℝ := if x ≤ 2 then 1 else 1 / Real.log x ^ 2

theorem slow_offspringSlowScale : Slow offspringSlowScale := by
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    by_cases hx : x ≤ 2
    · simp [offspringSlowScale, hx]
    · rw [offspringSlowScale, ite_eq_right hx]
      have hp := Real.log_pos (lt_trans (by norm_num : (1 : ℝ) < 2) (lt_of_not_ge hx))
      positivity
  · exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      (measurable_const.div (Real.measurable_log.pow_const 2))
  · intro c hc
    have h := ((log_mul_ratio hc).pow 2).inv₀ (by norm_num)
    simp only [one_pow, inv_one] at h
    apply h.congr'
    have hcx : Tendsto (fun x : ℝ => c * x) atTop atTop := tendsto_id.const_mul_atTop hc
    filter_upwards [eventually_gt_atTop (2 : ℝ), hcx.eventually (eventually_gt_atTop (2 : ℝ))]
      with x hx hcx
    simp only [offspringSlowScale, ite_eq_right hx.not_ge, ite_eq_right hcx.not_ge]
    have h₁ := (Real.log_pos ((by norm_num : (1 : ℝ) < 2).trans hx)).ne'
    have h₂ := (Real.log_pos ((by norm_num : (1 : ℝ) < 2).trans hcx)).ne'
    field_simp [h₁, h₂]

theorem offspringPMF_tail : Asymptotic atTop
    (fun n : ℕ => offspringPMF.toMeasure.real (Ici n))
    (fun n => offspringSlowScale n / n) := by
  unfold Asymptotic
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have h₁ := (tendsto_inv_atTop_zero.comp hN).const_add (1 : ℝ)
  have hlog := Real.tendsto_log_atTop.comp hN
  have h₂ := (Real.tendsto_log_nat_add_one_sub_log.mul
    (tendsto_inv_atTop_zero.comp hlog)).const_add (1 : ℝ)
  simp only [add_zero, mul_zero] at h₁ h₂
  have h := (tendsto_offspringTail.mul h₁).mul (h₂.pow 2)
  simp only [mul_one, one_pow] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (2 : ℕ)] with n hn
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  have hn₀ : (n : ℝ) ≠ 0 := by linarith
  have hn₁ : (n : ℝ) + 1 ≠ 0 := by linarith
  have hl₀ := (Real.log_pos (by linarith : 1 < (n : ℝ))).ne'
  have hl₁ := (Real.log_pos (by linarith : 1 < (n : ℝ) + 1)).ne'
  simp only [Function.comp_apply, offspringSlowScale, Nat.cast_add, Nat.cast_one,
    ite_eq_right (not_le.mpr (by linarith : 2 < (n : ℝ) + 1))]
  change (n : ℝ) * offspringTail n * Real.log n ^ 2 * (1 + (n : ℝ)⁻¹) *
    (1 + (Real.log ((n : ℝ) + 1) - Real.log n) * (Real.log n)⁻¹) ^ 2 =
    offspringTail n / ((1 / Real.log ((n : ℝ) + 1) ^ 2) / ((n : ℝ) + 1))
  field_simp [hn₀, hn₁, hl₀, hl₁]
  ring

end RichierProposition62

end CriticalCauchyCondensation

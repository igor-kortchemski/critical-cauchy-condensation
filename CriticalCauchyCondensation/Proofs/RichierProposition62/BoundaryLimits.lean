module

public import CriticalCauchyCondensation.Proofs.RichierProposition62.Explicit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccBoundaryLimitsListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccBoundaryLimitsGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccBoundaryLimitsMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace RichierProposition62

open Real

@[expose] def halfLogDifference (s : ℝ) : ℝ :=
  (log (1 + s) - log (1 - s)) / 2

/-- The left secant slope of the total-size series at one. -/
@[expose] def totalSizeSlope (s : ℝ) : ℝ := (1 - totalSizeGF s) / (1 - s)

/-- The derivative of the total-size series on `(0,1)`. -/
@[expose] def totalSizeDerivative (s : ℝ) : ℝ := 2 * (halfLogDifference s - s) / s ^ 3

private theorem totalSizeSlope_eq {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    totalSizeSlope s = (1 + s) / s ^ 2 * halfLogDifference s - 1 / s := by
  rw [totalSizeSlope, totalSizeGF_eq_log hs]
  unfold halfLogDifference
  field_simp [hs.1.ne', sub_ne_zero.mpr hs.2.ne']
  ring

theorem hasDerivAt_totalSizeGF {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt totalSizeGF (totalSizeDerivative s) s := by
  have hd : HasDerivAt halfLogDifference (1 / (1 - s ^ 2)) s := by
    have h₁ := (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)
    have h₂ := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
    convert ((h₁.log (by dsimp; linarith [hs.1])).sub
      (h₂.log (by dsimp; linarith [hs.2]))).div_const 2 using 1
    · funext t
      unfold halfLogDifference
      simp only [Pi.sub_apply, Pi.add_apply, id_eq, sub_div]
    dsimp only [id_eq, zero_add, zero_sub, Pi.add_apply, Pi.sub_apply]
    have h₃ : (1 - s ^ 2) ≠ 0 := by
      exact sub_ne_zero.mpr (pow_lt_one₀ hs.1.le hs.2 (by decide : (2 : ℕ) ≠ 0)).ne'
    field_simp [show 1 + s ≠ 0 by linarith [hs.1], show 1 - s ≠ 0 by linarith [hs.2], h₃]
    ring
  have hsquare := (hasDerivAt_id s).pow 2
  have hdiv := ((hasDerivAt_const s (1 : ℝ)).sub hsquare).div hsquare
    (pow_ne_zero _ hs.1.ne')
  have h := ((hasDerivAt_const s (1 : ℝ)).div (hasDerivAt_id s) hs.1.ne').sub
    (hdiv.mul hd)
  apply HasDerivAt.congr_of_eventuallyEq (f := fun t => 1 / t -
    (1 - t ^ 2) / t ^ 2 * halfLogDifference t)
  · convert h using 1
    · funext t
      rfl
    unfold totalSizeDerivative
    dsimp only [id_eq, zero_add, zero_sub, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.div_apply]
    have h₃ : (1 - s ^ 2) ≠ 0 := by
      exact sub_ne_zero.mpr (pow_lt_one₀ hs.1.le hs.2 (by decide : (2 : ℕ) ≠ 0)).ne'
    field_simp [hs.1.ne', h₃]
    ring
  · filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    exact totalSizeGF_eq_log ht

theorem eventually_unitInterval : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ioo 0 1 := by
  filter_upwards [show Ioi (0 : ℝ) ∈ 𝓝[<] 1 from
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one),
    self_mem_nhdsWithin (s := Iio (1 : ℝ))] with s h₀ h₁
  exact ⟨h₀, h₁⟩

theorem tendsto_totalSizeGF :
    Tendsto totalSizeGF (𝓝[<] (1 : ℝ)) (𝓝[<] (1 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h := continuousOn_totalSizeGF 1 (by simp)
    change Tendsto totalSizeGF (𝓝[Icc 0 1] 1) (𝓝 (totalSizeGF 1)) at h
    rw [totalSizeGF_one] at h
    exact h.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (eventually_unitInterval.mono
        (fun s hs => ⟨hs.1.le, hs.2.le⟩))))
  · exact eventually_unitInterval.mono fun s hs => (totalSizeGF_mem hs).2

theorem map_totalSizeGF :
    Filter.map totalSizeGF (𝓝[<] (1 : ℝ)) = 𝓝[<] (1 : ℝ) := by
  refine le_antisymm tendsto_totalSizeGF ?_
  intro U hU
  have hpre : totalSizeGF ⁻¹' U ∈ 𝓝[<] (1 : ℝ) := hU
  obtain ⟨a, ha, hUa⟩ := (mem_nhdsLT_iff_exists_Ioo_subset.mp hpre)
  let a' := max a (1 / 2)
  have haa' : a ≤ a' := le_max_left _ _
  have ha0 : 0 ≤ a' := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (le_max_right _ _)
  have ha1 : a' < 1 := max_lt ha (by norm_num)
  have hmono := totalSizeGF_strictMono.monotoneOn
  have him := (continuousOn_totalSizeGF.mono (Icc_subset_Icc_left ha0)).image_Icc_of_monotoneOn
    ha1.le (hmono.mono (Icc_subset_Icc_left ha0))
  apply mem_nhdsLT_iff_exists_Ioo_subset.mpr
  refine ⟨totalSizeGF a', ?_, ?_⟩
  · rw [← totalSizeGF_one]
    exact totalSizeGF_strictMono ⟨ha0, ha1.le⟩ (by simp) ha1
  · intro y hy
    have hy' : y ∈ totalSizeGF '' Icc a' 1 := by
      rw [him, totalSizeGF_one]
      exact ⟨hy.1.le, hy.2.le⟩
    obtain ⟨x, hx, rfl⟩ := hy'
    have hleft : a' < x := by
      exact lt_of_le_of_ne hx.1 (fun h => hy.1.ne (congrArg totalSizeGF h))
    have hright : x < 1 := by
      exact lt_of_le_of_ne hx.2 (fun h => hy.2.ne (by rw [h, totalSizeGF_one]))
    exact hUa ⟨haa'.trans_lt hleft, hright⟩

theorem tendsto_boundaryLog :
    Tendsto (fun s : ℝ => -log (1 - s)) (𝓝[<] 1) atTop := by
  have h : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [sub_self] using
        (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds) :
          Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝 (1 - 1)))
    · filter_upwards [eventually_unitInterval] with s hs
      exact sub_pos.mpr hs.2
  exact tendsto_neg_atTop_iff.mpr (Real.tendsto_log_nhdsGT_zero.comp h)

private theorem halfLogDifference_div_boundaryLog :
    Tendsto (fun s : ℝ => halfLogDifference s / -log (1 - s)) (𝓝[<] 1) (𝓝 (1 / 2)) := by
  have h₁ : Tendsto (fun s : ℝ => log (1 + s)) (𝓝[<] 1) (𝓝 (log 2)) := by
    have h : Tendsto (fun s : ℝ => 1 + s) (𝓝[<] 1) (𝓝 (1 + 1)) :=
      tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)
    convert h.log (by norm_num) using 2
    norm_num
  have h₂ := h₁.mul (tendsto_inv_atTop_zero.comp tendsto_boundaryLog)
  have hc : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[<] 1) (𝓝 1) := tendsto_const_nhds
  have h : Tendsto (fun s : ℝ => (log (1 + s) * (-log (1 - s))⁻¹ + 1) / 2)
      (𝓝[<] 1) (𝓝 (1 / 2)) := by
    simpa only [Function.comp_apply, mul_zero, zero_add] using (h₂.add hc).div_const 2
  apply h.congr'
  filter_upwards [eventually_unitInterval] with s hs
  have hz : -log (1 - s) ≠ 0 :=
    (neg_pos.mpr (Real.log_neg (by linarith [hs.2]) (by linarith [hs.1]))).ne'
  unfold halfLogDifference
  field_simp [neg_ne_zero.mp hz]
  ring

theorem totalSizeSlope_div_boundaryLog :
    Tendsto (fun s : ℝ => totalSizeSlope s / -log (1 - s)) (𝓝[<] 1) (𝓝 1) := by
  have hid : Tendsto (fun s : ℝ => s) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[<] 1) (𝓝 1) := tendsto_const_nhds
  have h₁ := ((hc.add hid).div (hid.pow 2) (by norm_num)).mul
    halfLogDifference_div_boundaryLog
  have h₂ := (hc.div hid one_ne_zero).mul
    (tendsto_inv_atTop_zero.comp tendsto_boundaryLog)
  have hl := h₁.sub h₂
  norm_num at hl
  apply hl.congr'
  filter_upwards [eventually_unitInterval] with s hs
  rw [totalSizeSlope_eq hs]
  ring

theorem totalSizeDerivative_div_boundaryLog :
    Tendsto (fun s : ℝ => totalSizeDerivative s / -log (1 - s)) (𝓝[<] 1) (𝓝 1) := by
  have hid : Tendsto (fun s : ℝ => s) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := ((halfLogDifference_div_boundaryLog.sub
    (hid.mul (tendsto_inv_atTop_zero.comp tendsto_boundaryLog))).const_mul 2).div
      (hid.pow 3) (by norm_num)
  convert h using 1
  · ext s
    unfold totalSizeDerivative
    simp only [Function.comp_apply, Pi.div_apply]
    ring
  · norm_num

theorem totalSizeSlope_atTop :
    Tendsto totalSizeSlope (𝓝[<] (1 : ℝ)) atTop := by
  have h := totalSizeSlope_div_boundaryLog
  have hd := tendsto_boundaryLog
  apply (h.pos_mul_atTop one_pos hd).congr'
  filter_upwards [hd.eventually (eventually_gt_atTop 0)] with s hs
  exact div_mul_cancel₀ _ (ne_of_gt hs)

private theorem tendsto_boundaryLog_power (n : ℕ) :
    Tendsto (fun s : ℝ => (1 - s) * (-log (1 - s)) ^ n) (𝓝[<] 1) (𝓝 0) := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := n)).tendsto_div_nhds_zero.comp
    (Real.tendsto_exp_atTop.comp tendsto_boundaryLog)
  apply h.congr'
  filter_upwards [eventually_unitInterval] with s hs
  have hpos : 0 < 1 - s := sub_pos.mpr hs.2
  simp only [Function.comp_apply, id_eq, Real.log_inv, Real.exp_neg, Real.exp_log hpos,
    div_inv_eq_mul, mul_comm]

private theorem tendsto_one_sub_mul_halfLogDifference :
    Tendsto (fun s : ℝ => (1 - s) * halfLogDifference s) (𝓝[<] 1) (𝓝 0) := by
  have h := (tendsto_boundaryLog_power 1).mul halfLogDifference_div_boundaryLog
  have hh : Tendsto (fun s : ℝ => (1 - s) * (-log (1 - s)) ^ 1 *
      (halfLogDifference s / -log (1 - s))) (𝓝[<] 1) (𝓝 0) := by simpa only [zero_mul] using h
  apply hh.congr'
  filter_upwards [tendsto_boundaryLog.eventually (eventually_gt_atTop 0)] with s hs
  rw [pow_one, mul_assoc, mul_div_cancel₀ _ hs.ne']

theorem tendsto_totalSizeSlope_sub_derivative :
    Tendsto (fun s : ℝ => totalSizeSlope s - totalSizeDerivative s) (𝓝[<] 1) (𝓝 1) := by
  have hid : Tendsto (fun s : ℝ => s) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ := tendsto_one_sub_mul_halfLogDifference.mul
    (((hid.add_const 2).div (hid.pow 3) (by norm_num)).neg)
  have hc : Tendsto (fun _ : ℝ => (2 : ℝ)) (𝓝[<] 1) (𝓝 2) := tendsto_const_nhds
  have h₂ := (hc.div (hid.pow 2) (by norm_num)).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div hid one_ne_zero)
  have h := h₁.add h₂
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_unitInterval] with s hs
  rw [totalSizeSlope_eq hs, totalSizeDerivative]
  field_simp [hs.1.ne']
  ring

theorem tendsto_totalSizeGF_mul_slope_sub :
    Tendsto (fun s : ℝ => totalSizeGF s * totalSizeSlope s - s * totalSizeDerivative s)
      (𝓝[<] 1) (𝓝 1) := by
  have hid : Tendsto (fun s : ℝ => s) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hz (n : ℕ) := (tendsto_boundaryLog_power n).mul (totalSizeSlope_div_boundaryLog.pow n)
  have hB (n : ℕ) : Tendsto (fun s : ℝ => (1 - s) * totalSizeSlope s ^ n)
      (𝓝[<] 1) (𝓝 0) := by
    have hn := hz n
    simp only [zero_mul] at hn
    apply hn.congr'
    filter_upwards [tendsto_boundaryLog.eventually (eventually_gt_atTop 0)] with s hs
    rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hs.ne')]
  have h := ((hB 1).sub (hB 2)).add (hid.mul tendsto_totalSizeSlope_sub_derivative)
  simp only [sub_self, one_mul, zero_add, pow_one] at h
  apply h.congr'
  filter_upwards [eventually_unitInterval] with s hs
  have he : (1 - s) * totalSizeSlope s = 1 - totalSizeGF s := by
    unfold totalSizeSlope
    exact mul_div_cancel₀ _ (sub_ne_zero.mpr hs.2.ne')
  rw [pow_two, ← mul_assoc, he]
  linear_combination -he

theorem boundaryLog_comp_totalSizeGF_ratio :
    Tendsto (fun s : ℝ => -log (1 - totalSizeGF s) / -log (1 - s)) (𝓝[<] 1) (𝓝 1) := by
  let V : ℝ → ℝ := fun s => -log (1 - s)
  have h₁ := (totalSizeSlope_div_boundaryLog.log one_ne_zero).mul
    (tendsto_inv_atTop_zero.comp tendsto_boundaryLog)
  have h₂ := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_boundaryLog
  have h := h₁.add h₂
  have h0 : Tendsto (fun s => log (totalSizeSlope s / V s) * (V s)⁻¹ + log (V s) / V s)
      (𝓝[<] 1) (𝓝 0) := by
    simpa only [Function.comp_apply, id_eq, Real.log_one, zero_mul, zero_add] using h
  have hg := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  simp only [sub_zero] at hg
  apply hg.congr'
  filter_upwards [eventually_unitInterval, tendsto_boundaryLog.eventually (eventually_gt_atTop 0),
    totalSizeSlope_atTop.eventually (eventually_gt_atTop 0)] with s hs hV hB
  have he : 1 - totalSizeGF s = (1 - s) * totalSizeSlope s := by
    unfold totalSizeSlope
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hs.2.ne')]
  change 0 < V s at hV
  have hlog : log (totalSizeSlope s / V s) = log (totalSizeSlope s) - log (V s) :=
    Real.log_div hB.ne' hV.ne'
  rw [he, Real.log_mul (sub_ne_zero.mpr hs.2.ne') hB.ne', hlog]
  change 1 - ((log (totalSizeSlope s) - log (V s)) * (V s)⁻¹ + log (V s) / V s) =
    -(log (1 - s) + log (totalSizeSlope s)) / V s
  rw [show log (1 - s) = -V s by simp [V]]
  field_simp [hV.ne']
  ring

end RichierProposition62

end CriticalCauchyCondensation

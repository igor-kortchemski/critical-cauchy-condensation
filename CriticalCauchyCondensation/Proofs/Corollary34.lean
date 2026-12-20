module

public import CriticalCauchyCondensation.Defs
import CriticalCauchyCondensation.Proofs.Theorem4
import CriticalCauchyCondensation.Proofs.Theorem4.Height
import CriticalCauchyCondensation.Proofs.RichierBoundaryLaw
import CriticalCauchyCondensation.Proofs.CauchyFunctionalLimit
import BGW.Looptrees.BrownianLooptreeAuxScaling
import BGW.MetricMeasure.WeakPerturbation
import BGW.StableTrees.Attraction.TailTransfer
import all BGW.StableTrees.IndexOne.LadderTimesAuxRegular
import all BGW.StableTrees.IndexOne.LadderTimesAuxCenter

/-! The boundary limit for the corrected critical Boltzmann weights. -/

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccCorollary34ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccCorollary34GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccCorollary34MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

open LadderTimesAux (absCenter absCenter_atTop realAbsCenter
  realAbsCenter_measurable realAbsCenter_nat_eq realAbsCenter_regVary)
open BGW.MetricMeasure (ScaledMetric)

private theorem sizeIndex_atTop : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
  tendsto_atTop_mono (fun k => show k ≤ 2 * k + 1 by omega) tendsto_id

-- The truncation argument is the dominated convergence proof from BGW's IndexOne.LimitAux.
private theorem absCenter_div_index (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0) (ha : IsNorming ν a) :
    Tendsto (fun n => absCenter ν a n / (n : ℝ)) atTop (𝓝 0) := by
  have haTop := hν.tendsto_scale_atTop ha
  have hmeanLim : Tendsto (fun n => truncMean ν (a n)) atTop (𝓝 0) := by
    rw [← hmean]
    apply tendsto_integral_of_dominated_convergence (fun z : ℤ => ‖(z : ℝ)‖)
      (fun _ => (measurable_of_countable _).aestronglyMeasurable) hν.integrable.norm
    · intro n
      exact Eventually.of_forall (fun z => by split_ifs <;> simp)
    · exact Eventually.of_forall fun z => by
        apply tendsto_const_nhds.congr'
        filter_upwards [haTop.eventually_ge_atTop |(z : ℝ)|] with n hn
        simp [hn]
  refine (by simpa only [abs_zero] using hmeanLim.abs :
    Tendsto (fun n => |truncMean ν (a n)|) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [absCenter, truncCentering, abs_mul, abs_of_nonneg hnR.le,
    mul_comm, mul_div_cancel_right₀ _ hnR.ne']

private theorem normalization (hν : HX ν L) (ha : IsNorming ν a) :
    ∃ Lstar : ℝ → ℝ, Slow Lstar ∧ Tendsto Lstar atTop atTop ∧
      (fun k : ℕ => Lstar k / k) =ᶠ[atTop]
        (fun k : ℕ => 1 / |b ν a (2 * k + 1)|) := by
  let C := realAbsCenter ν a
  let s (x : ℝ) := 2 * x + 1
  let F (x : ℝ) := C x / x
  let Lstar (x : ℝ) := x / C (s x)
  have hCpos (x : ℝ) : 0 < C x := zero_lt_one.trans_le (le_max_left _ _)
  have hs : Tendsto s atTop atTop :=
    tendsto_atTop_add_const_right atTop 1
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hsRatio (c : ℝ) (hc : 0 < c) :
      Tendsto (fun x => s (c * x) / s x) atTop (𝓝 c) := by
    have h := ((tendsto_inv_atTop_zero.comp hs).const_mul (1 - c)).const_add c
    simp only [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [hs.eventually_gt_atTop 0] with x hx
    change c + (1 - c) * (s x)⁻¹ = s (c * x) / s x
    field_simp [hx.ne']
    dsimp [s]
    ring
  have hstep := CauchyFunctionalLimit.indexOneStepLaw hν
  have hCreg := realAbsCenter_regVary hstep hν.centered hν.slow.pos hν.slow.measurable
    hν.slow.variation hν.tail ha
  have hFmeas : Measurable F := realAbsCenter_measurable.div measurable_id
  have hFslow : SlowlyVarying F := by
    intro c hc
    have h := (hCreg c hc).div_const c
    simp only [Real.rpow_one, div_self hc.ne'] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change C (c * x) / C x / c = (C (c * x) / (c * x)) / (C x / x)
    field_simp [hc.ne', hx.ne', (hCpos x).ne']
  have hSlow : Slow Lstar := by
    refine ⟨fun x hx => div_pos hx (hCpos _),
      measurable_id.div (realAbsCenter_measurable.comp (by fun_prop : Measurable s)), ?_⟩
    intro c hc
    have hratio := hsRatio c hc
    have hF := BGW.StableTrees.Attraction.TailTransfer.slow_ratio_tendsto hFmeas
      (fun x hx => (div_pos (hCpos x) hx).le) hFslow hc hs hratio
    have hF' : Tendsto (fun x => F (s (c * x)) / F (s x)) atTop (𝓝 1) := by
      refine hF.congr' ?_
      filter_upwards [hs.eventually_gt_atTop 0] with x hx
      rw [div_mul_cancel₀ _ hx.ne']
    have h := tendsto_const_nhds (x := c) |>.div (hF'.mul hratio)
      (show 1 * c ≠ 0 by simpa only [one_mul] using hc.ne')
    simp only [one_mul, div_self hc.ne'] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hsx : 0 < s x := by dsimp [s]; positivity
    have hscx : 0 < s (c * x) := by dsimp [s]; positivity
    dsimp [Lstar, F]
    field_simp [hx.ne', hsx.ne', hscx.ne', (hCpos (s x)).ne', (hCpos (s (c * x))).ne']
  have hFzero : Tendsto F atTop (𝓝 0) := by
    have h := ((absCenter_div_index hstep hν.centered ha).comp tendsto_nat_floor_atTop).mul
      (tendsto_nat_floor_div_atTop (R := ℝ))
    simp only [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [tendsto_nat_floor_atTop.eventually
      ((absCenter_atTop hstep hν.centered ha).eventually_ge_atTop 1),
      tendsto_nat_floor_atTop.eventually_gt_atTop 0] with x hcenter hfloor
    have hfloorR : (⌊x⌋₊ : ℝ) ≠ 0 := by exact_mod_cast hfloor.ne'
    change absCenter ν a ⌊x⌋₊ / (⌊x⌋₊ : ℝ) * ((⌊x⌋₊ : ℝ) / x) = C x / x
    rw [show C x = absCenter ν a ⌊x⌋₊ by exact max_eq_right hcenter]
    rw [div_mul_div_comm, mul_comm (absCenter ν a ⌊x⌋₊),
      mul_div_mul_left _ _ hfloorR]
  have hsIndex : Tendsto (fun x : ℝ => s x / x) atTop (𝓝 2) := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_add 2
    simp only [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp [s]
    field_simp [hx.ne']
  have hInv : Tendsto (fun x => C (s x) / x) atTop (𝓝 0) := by
    have h := (hFzero.comp hs).mul hsIndex
    simp only [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hs.eventually_gt_atTop 0] with x hx
    change C (s x) / s x * (s x / x) = _
    rw [div_mul_div_comm, mul_comm (C (s x)), mul_div_mul_left _ _ hx.ne']
  have hInvPos : Tendsto (fun x => C (s x) / x) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hInv, by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_pos (hCpos _) hx⟩
  refine ⟨Lstar, hSlow, by simpa only [Pi.inv_def, inv_div] using hInvPos.inv_tendsto_nhdsGT_zero, ?_⟩
  filter_upwards [sizeIndex_atTop.eventually (realAbsCenter_nat_eq hstep hν.centered ha),
    eventually_gt_atTop (0 : ℕ)] with k hC hkpos
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hkpos.ne'
  have heq : s k = ((2 * k + 1 : ℕ) : ℝ) := by simp [s]
  change ((k : ℝ) / realAbsCenter ν a (s k)) / k = _
  rw [heq, hC, div_div, mul_comm, ← div_div, div_self hkR]
  rfl

private theorem scale_eq {c : ℝ} (hc : 0 < c) (g : GHSpace) :
    scaleGH c g = BrownianLooptreeGluing.scaleGH ⟨c, hc⟩ g := by
  rw [scaleGH, dite_eq_left hc]
  exact (BrownianLooptreeGluing.scaleGH_toGHSpace ⟨c, hc⟩ g.Rep).symm.trans
    (congrArg (BrownianLooptreeGluing.scaleGH ⟨c, hc⟩) g.toGHSpace_rep)

private theorem scale_measurable (c : ℝ) [BorelSpace GHSpace] : Measurable (scaleGH c) := by
  by_cases hc : 0 < c
  · rw [funext (scale_eq hc)]
    exact (BrownianLooptreeGluing.continuous_scaleGH ⟨c, hc⟩).measurable
  · have heq (g : GHSpace) : scaleGH c g = toGHSpace PUnit.{1} := by
      rw [scaleGH, dite_eq_right hc]
    rw [funext heq]
    exact measurable_const

private theorem scaled_contracted_dist (t : PlaneTree) {c : ℝ} (hc : 0 < c) :
    dist (scaleGH c (contractedGH t)) (scaledLoop c t) ≤ c * (2 * (t.treeHeight : ℝ)) := by
  let d : Ioi (0 : ℝ) := ⟨c, hc⟩
  change dist (scaleGH c (contractedGH t)) (scaleGH c (toGHSpace (LoopPrimePoint t))) ≤ _
  rw [scale_eq hc, scale_eq hc]
  rw [contractedGH_eq_toGHSpace, BrownianLooptreeGluing.scaleGH_toGHSpace,
    BrownianLooptreeGluing.scaleGH_toGHSpace, dist_comm]
  change ghDist (ScaledMetric d (LoopPrimePoint t)) (ScaledMetric d (ContractedLoopPoint t)) ≤ _
  exact (BrownianLooptreeGluing.ghDist_scaled_le d).trans
    (mul_le_mul_of_nonneg_left (ghDist_loopPrime_contracted_le t) hc.le)

private theorem contracted_limit (hμ : Hμ μ L) (ha : IsNorming (stepLaw μ) a)
    [BorelSpace GHSpace] :
    Weakly (fun n => (treeAtLeast μ n).map
      (fun t => scaleGH (1 / |b (stepLaw μ) a n|) (contractedGH t))) (JLaw.map circleGH) := by
  let B n := |b (stepLaw μ) a n|
  let P := tailPlaneTreeLaw μ
  let F n := fun t => scaleGH (1 / B n) (contractedGH t)
  let G n := scaledLoop (1 / B n)
  let R : ProbabilityMeasure GHSpace := (paretoJumpLaw one_pos one_pos).map circleGH
  have hF (n : ℕ) : Measurable (F n) := measurable_of_countable _
  have hG (n : ℕ) : Measurable (G n) := measurable_of_countable _
  have hR : R.toMeasure = JLaw.map circleGH :=
    ProbabilityMeasure.toMeasure_map _
  have hlim : Tendsto (fun n => (P n).map (G n)) atTop (𝓝 R) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    simp only [ProbabilityMeasure.toMeasure_map, hR]
    exact theorem4_looptree_proof hμ ha f
  have hB := absCenter_atTop (CauchyFunctionalLimit.indexOneStepLaw (Theorem4.stepHyp hμ))
    (Theorem4.stepHyp hμ).centered ha
  have hconv := BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability P hF hG ?_ hlim
  · intro f
    have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv f
    simpa only [ProbabilityMeasure.toMeasure_map, hR] using ht
  · intro ε hε
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
      (Theorem4.height_small hμ ha (half_pos hε))
    filter_upwards [hB.eventually_gt_atTop 0] with n hn
    have hn' : 0 < B n := hn
    refine measureReal_mono ?_ (measure_ne_top (P n).toMeasure _)
    intro t ht
    change ε < dist (F n t) (G n t) at ht
    have h := ht.trans_le (scaled_contracted_dist t (one_div_pos.mpr hn'))
    change ε / 2 * B n < (t.treeHeight : ℝ)
    rw [one_div_mul_eq_div] at h
    have hh := (lt_div_iff₀ hn').mp h
    linarith

/-- Corollary 34 (`cor:ScalingNonGeneric`). -/
theorem corollary34_boundary_proof :
    ∃ Lstar : ℝ → ℝ, Slow Lstar ∧ Tendsto Lstar atTop atTop ∧
      Weakly (fun k : ℕ => (mapAtLeast k).map (fun M => scaleGH (Lstar k / k) (boundary M)))
        (JLaw.map circleGH) := by
  let : BorelSpace GHSpace := ⟨rfl⟩
  obtain ⟨μ, hμ, hlaw⟩ := richier_qStar_boundary_law_proof
  have hν := Theorem4.stepHyp hμ
  let a := canonicalA (stepLaw μ)
  have ha : IsNorming (stepLaw μ) a :=
    tendsto_mul_tail_tailQuantile _ (CauchyFunctionalLimit.indexOneStepLaw hν)
  obtain ⟨Lstar, hSlow, hTop, hScale⟩ := normalization hν ha
  refine ⟨Lstar, hSlow, hTop, fun f => ?_⟩
  refine ((contracted_limit hμ ha f).comp sizeIndex_atTop).congr' ?_
  filter_upwards [hScale] with k hscale
  have hboundary : Measurable (boundary : OptionalBoundaryMap → GHSpace) :=
    fun _ _ => trivial
  have hcontracted : Measurable contractedGH := measurable_of_countable _
  have hmeas := scale_measurable (Lstar k / k)
  have heq : (mapAtLeast k).map (fun M => scaleGH (Lstar k / k) (boundary M)) =
      (treeAtLeast μ (2 * k + 1)).map
        (fun t => scaleGH (1 / |b (stepLaw μ) a (2 * k + 1)|) (contractedGH t)) := by
    change (mapAtLeast k).map (scaleGH (Lstar k / k) ∘ boundary) = _
    rw [← Measure.map_map hmeas hboundary, (hlaw k).2, Measure.map_map hmeas hcontracted]
    simp only [Function.comp_def, hscale]
  exact congrArg (fun m => ∫ x, f x ∂m) heq.symm

end CriticalCauchyCondensation

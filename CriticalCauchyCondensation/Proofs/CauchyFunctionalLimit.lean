module

public import CriticalCauchyCondensation.Defs
public import BGW.Probability.Levy.CadlagLaw
public import BGW.Probability.Feller.PathLawConvergence
public import BGW.Probability.RealWalkExitCount
public import BGW.Skorokhod.PolishTightness
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccCauchyFunctionalLimitListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccCauchyFunctionalLimitGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccCauchyFunctionalLimitMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}

variable [IsProbabilityMeasure ν]

namespace CauchyFunctionalLimit

abbrev drift : ℝ := 1 - Real.eulerMascheroniConstant

@[expose] def incrementLaw (t : ℝ≥0) : ProbabilityMeasure ℝ :=
  stableLawOne.map (fun z => (t : ℝ) * z + (t : ℝ) * Real.log t + (t : ℝ) * drift)

private theorem incrementLaw_zero : (incrementLaw 0 : Measure ℝ) = Measure.dirac 0 := by
  simp [incrementLaw]

private theorem continuous_incrementLaw : Continuous incrementLaw := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  apply continuous_iff_continuousAt.mpr
  intro t
  change Tendsto (fun s => ∫ x, f x ∂(incrementLaw s : Measure ℝ)) (𝓝 t) _
  simp only [incrementLaw, ProbabilityMeasure.toMeasure_map]
  have hmap (s : ℝ≥0) :
      ∫ x, f x ∂((stableLawOne : Measure ℝ).map
        (fun z => (s : ℝ) * z + (s : ℝ) * Real.log s + (s : ℝ) * drift)) =
      ∫ z, f ((s : ℝ) * z + (s : ℝ) * Real.log s + (s : ℝ) * drift)
        ∂(stableLawOne : Measure ℝ) :=
    integral_map (by fun_prop) f.continuous.aestronglyMeasurable
  simp only [hmap]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
  · exact Eventually.of_forall fun _ => (f.continuous.comp (by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => ae_of_all _ fun _ => f.norm_coe_le_norm _
  · exact integrable_const _
  · refine ae_of_all _ fun z => (f.continuous.comp ?_).continuousAt
    exact ((NNReal.continuous_coe.mul continuous_const).add
      (Real.continuous_mul_log.comp NNReal.continuous_coe)).add
      (NNReal.continuous_coe.mul continuous_const)

private theorem charFun_incrementLaw (t : ℝ≥0) (u : ℝ) :
    charFun (incrementLaw t : Measure ℝ) u =
      Complex.exp ((t : ℂ) * (-((Real.pi / 2 * |u| : ℝ) : ℂ) -
        ((u * Real.log |u| : ℝ) : ℂ) * Complex.I + ((drift * u : ℝ) : ℂ) * Complex.I)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [incrementLaw_zero]
    simp
  have htpos : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_of_ne_zero ht)
  let c : ℝ := (t : ℝ) * Real.log t + (t : ℝ) * drift
  simp only [incrementLaw, ProbabilityMeasure.toMeasure_map, add_assoc]
  change charFun ((stableLawOne : Measure ℝ).map (fun z => (t : ℝ) * z + c)) u = _
  have hmap : (stableLawOne : Measure ℝ).map (fun z => (t : ℝ) * z + c) =
      ((stableLawOne : Measure ℝ).map ((t : ℝ) * ·)).map (· + c) :=
    (Measure.map_map (g := fun z : ℝ => z + c) (f := fun z : ℝ => (t : ℝ) * z)
      (by fun_prop) (by fun_prop)).symm
  rw [hmap,
    charFun_map_add_const, charFun_map_mul,
    charFun_of_isStableOneLaw isStableOneLaw_stableLawOne, stableOneCF, ← Complex.exp_add]
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rw [abs_mul, abs_of_pos htpos, Real.log_mul htpos.ne' (abs_ne_zero.mpr hu)]
  congr 1
  simp only [c, Real.inner_apply, Complex.ofReal_mul, Complex.ofReal_add]
  ring

private theorem incrementLaw_add (s t : ℝ≥0) :
    (incrementLaw (s + t) : Measure ℝ) =
      ((incrementLaw s : Measure ℝ).prod (incrementLaw t : Measure ℝ)).map
        (fun p => p.1 + p.2) := by
  change (incrementLaw (s + t) : Measure ℝ) =
    (incrementLaw s : Measure ℝ) ∗ (incrementLaw t : Measure ℝ)
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_conv, charFun_incrementLaw, charFun_incrementLaw, charFun_incrementLaw,
    ← Complex.exp_add]
  push_cast
  ring_nf

theorem exists_process : ∃ P : Measure DLoc, IsCauchyProcess P := by
  obtain ⟨P, hzero, hind, hinc⟩ :=
    BGW.Probability.Levy.exists_cadlag_convolution_law incrementLaw incrementLaw_zero
      incrementLaw_add continuous_incrementLaw
  refine ⟨P, inferInstance, hzero, fun k t ht => ⟨hind k t ht, fun i => ?_⟩⟩
  have hle := ht (Fin.castSucc_le_succ i)
  simpa only [incrementLaw, ProbabilityMeasure.toMeasure_map, cauchyIncrement, DLoc.eval, drift, NNReal.coe_sub hle]
    using hinc (t i.castSucc) (t i.succ) hle

theorem indexOneStepLaw (hν : HX ν L) : IsIndexOneStepLaw ν := by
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
    field_simp [(hν.slow.pos x hx).ne', (hν.slow.pos _ hx').ne', hx.ne', hx'.ne', hr'.ne']
  have hstrict : Tendsto (fun x => strictTail x / (L x / x)) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hshifted hclosed
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      apply div_le_div_of_nonneg_right _ (div_nonneg (hν.slow.pos x hx).le hx.le)
      exact measureReal_mono (fun _ hz => (lt_add_one x).trans_le hz) (measure_ne_top _ _)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      apply div_le_div_of_nonneg_right _ (div_nonneg (hν.slow.pos x hx).le hx.le)
      exact measureReal_mono (fun z hz => show x ≤ (z : ℝ) from le_of_lt
        (show x < (z : ℝ) from hz)) (measure_ne_top _ _)
  refine ⟨hν.skipFree, hν.integrable, fun c hc => ?_⟩
  have hcx : Tendsto (fun x => c * x) atTop atTop := tendsto_id.const_mul_atTop hc
  have hp := ((hstrict.comp hcx).div hstrict one_ne_zero).mul
    ((hν.slow.variation c hc).div_const c)
  have hpos : ∀ᶠ x in atTop, 0 < strictTail x / (L x / x) :=
    hstrict.eventually (eventually_gt_nhds zero_lt_one)
  have hlim : Tendsto (fun x => (strictTail (c * x) / (L (c * x) / (c * x)) /
        (strictTail x / (L x / x))) * (L (c * x) / L x / c)) atTop (𝓝 (c ^ (-1 : ℝ))) := by
    simpa [Real.rpow_neg_one, hc.ne'] using hp
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), hpos] with x hx hpx
  have htail : strictTail x ≠ 0 := by
    intro heq
    simp [heq] at hpx
  change (strictTail (c * x) / (L (c * x) / (c * x)) /
        (strictTail x / (L x / x))) * (L (c * x) / L x / c) =
    strictTail (c * x) / strictTail x
  field_simp [hx.ne', hc.ne', htail, (hν.slow.pos x hx).ne',
    (hν.slow.pos _ (mul_pos hc hx)).ne']

open BGW.StableTrees.Attraction.TransformConvergence in
/-- The block of length `k` uses the normalization and per-step centering of row `n`. -/
@[expose] def blockLaw (ν : Measure ℤ) [IsProbabilityMeasure ν] (a : ℕ → ℝ)
    (n k : ℕ) : ProbabilityMeasure ℝ :=
  ⟨centeredScaledWalk ν (truncMean ν (a n)) (a n) k, inferInstance⟩

private def laplaceExponent (s : ℝ) : ℝ := s * Real.log s - drift * s

private theorem incrementLaw_laplace (t : ℝ≥0) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => Real.exp (-s * x)) (incrementLaw t : Measure ℝ) ∧
    ∫ x, Real.exp (-s * x) ∂(incrementLaw t : Measure ℝ) =
      Real.exp ((t : ℝ) * laplaceExponent s) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [incrementLaw_zero]
    exact ⟨integrable_dirac (by simp), by simp⟩
  have htpos : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_of_ne_zero ht)
  let c : ℝ := (t : ℝ) * Real.log t + (t : ℝ) * drift
  have hm : AEMeasurable (fun z : ℝ => (t : ℝ) * z + c) (stableLawOne : Measure ℝ) :=
    (by fun_prop : Measurable (fun z : ℝ => (t : ℝ) * z + c)).aemeasurable
  have hbase := isStableOneLaw_stableLawOne.2 (s * t) (mul_pos hs htpos)
  have heq (z : ℝ) : Real.exp (-s * ((t : ℝ) * z + c)) =
      Real.exp (-s * c) * Real.exp (-(s * (t : ℝ) * z)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [incrementLaw, ProbabilityMeasure.toMeasure_map, add_assoc]
  change Integrable (fun x => Real.exp (-s * x))
    ((stableLawOne : Measure ℝ).map (fun z => (t : ℝ) * z + c)) ∧ _
  constructor
  · apply (integrable_map_measure (by fun_prop) hm).2
    exact (hbase.1.const_mul _).congr (ae_of_all _ fun z => (heq z).symm)
  · change (∫ x, Real.exp (-s * x) ∂((stableLawOne : Measure ℝ).map
      (fun z => (t : ℝ) * z + c))) = _
    rw [integral_map hm (by fun_prop)]
    simp_rw [heq]
    rw [integral_const_mul, hbase.2, ← Real.exp_add, Real.log_mul hs.ne' htpos.ne']
    congr 1
    dsimp [c, laplaceExponent]
    ring

open BGW.StableTrees.Attraction.TransformConvergence in
private theorem blockLaw_laplace_rpow (hν : IsIndexOneStepLaw ν) {n : ℕ}
    (hn : 0 < n) (han : 0 < a n) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫ x, Real.exp (-s * x) ∂(blockLaw ν a n k : Measure ℝ)) =
      (∫ x, Real.exp (-s * x) ∂(blockLaw ν a n n : Measure ℝ)) ^ ((k : ℝ) / n) := by
  let A := stepLaplace ν (s / a n)
  have hA : 0 ≤ A := integral_nonneg fun _ => (Real.exp_pos _).le
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hmul : (n : ℝ) * ((k : ℝ) / n) = k := by field_simp
  simp only [blockLaw, ProbabilityMeasure.coe_mk,
    centeredScaledWalk_laplace ν hν.skipFree _ _ _ _ han hs.le]
  change A ^ k * Real.exp (s * k * truncMean ν (a n) / a n) =
    (A ^ n * Real.exp (s * n * truncMean ν (a n) / a n)) ^ ((k : ℝ) / n)
  rw [Real.mul_rpow (pow_nonneg hA _) (Real.exp_pos _).le,
    ← Real.rpow_natCast_mul hA, hmul, Real.rpow_natCast, ← Real.exp_mul]
  congr 2
  field_simp

open BGW.StableTrees.Attraction.TransformConvergence in
/-- Centered and normalized blocks converge whenever their length divided by the row index
has a limit, including blocks whose rescaled length tends to zero. -/
theorem tendsto_blockLaw (hν : HX ν L) (ha : IsNorming ν a)
    {q k : ℕ → ℕ} (hq : Tendsto q atTop atTop) {t : ℝ≥0}
    (hk : Tendsto (fun j => (k j : ℝ) / q j) atTop (𝓝 (t : ℝ))) :
    Tendsto (fun j => blockLaw ν a (q j) (k j)) atTop (𝓝 (incrementLaw t)) := by
  have hstep := indexOneStepLaw hν
  have hat := hstep.tendsto_scale_atTop ha
  have hc : Continuous laplaceExponent :=
    Real.continuous_mul_log.sub (continuous_const.mul continuous_id)
  apply BGW.Probability.tendsto_of_exponential_laplace_limit_of_laplace_eq
    (fun s => (t : ℝ) * laplaceExponent s) (by simp [laplaceExponent])
    (continuous_const.mul hc).rexp.continuousWithinAt _ _
    (fun s hs => (incrementLaw_laplace t hs).1) (fun s hs => (incrementLaw_laplace t hs).2)
  intro s hs
  have hmain : Tendsto
      (fun n => ∫ x, Real.exp (-s * x) ∂(blockLaw ν a n n : Measure ℝ))
      atTop (𝓝 (Real.exp (laplaceExponent s))) := by
    have hexponent : s * Real.log s + (Real.eulerMascheroniConstant - 1) * s =
        laplaceExponent s := by unfold laplaceExponent drift; ring
    simpa only [blockLaw, ProbabilityMeasure.coe_mk, centeredScaledWalk_eq_map,
      truncCentering, hexponent] using hstep.tendsto_laplace_normalizedWalk ha hs
  have hlim := (hmain.comp hq).rpow hk (.inl (Real.exp_pos _).ne')
  rw [← Real.exp_mul, mul_comm (laplaceExponent s)] at hlim
  apply hlim.congr'
  filter_upwards [hq.eventually (eventually_gt_atTop 0),
    hq.eventually (hat.eventually_gt_atTop 0)] with j hj hqj
  exact (blockLaw_laplace_rpow hstep hj hqj (k j) hs).symm

open BGW.Probability.RealWalk

@[expose] def rowLaw (ν : Measure ℤ) [IsProbabilityMeasure ν] (a : ℕ → ℝ)
    (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨ν.map (fun z : ℤ => ((z : ℝ) - truncMean ν (a n)) / a n), inferInstance⟩

private theorem sumLaw_rowLaw (n k : ℕ) :
    sumLaw (rowLaw ν a n) k = blockLaw ν a n k := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [blockLaw, ProbabilityMeasure.coe_mk,
    Attraction.TransformConvergence.centeredScaledWalk_eq_map]
  induction k with
  | zero => rw [sumLaw_zero]; simp [intWalk]
  | succ k ih =>
    rw [sumLaw_succ, ih]
    let f : ℤ → ℝ := fun z => ((z : ℝ) - (k : ℝ) * truncMean ν (a n)) / a n
    let g : ℤ → ℝ := fun z => ((z : ℝ) - truncMean ν (a n)) / a n
    change ((intWalk ν k).map f).conv (ν.map g) = _
    change Measure.map (fun p : ℝ × ℝ => p.1 + p.2)
      (((intWalk ν k).map f).prod (ν.map g)) = _
    rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    change _ = Measure.map _ (Measure.map (fun p : ℤ × ℤ => p.1 + p.2) ((intWalk ν k).prod ν))
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext p
    rcases p with ⟨x, y⟩
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, f, g, Nat.cast_succ, Int.cast_add]
    ring

private theorem eventual_tail_bound {Q : ℕ → ProbabilityMeasure ℝ} {R : ProbabilityMeasure ℝ}
    (hQ : Tendsto Q atTop (𝓝 R)) {x η : ℝ}
    (hη : (R : Measure ℝ) {y | x ≤ |y|} < ENNReal.ofReal η) (hη' : 0 ≤ η) :
    ∀ᶠ n in atTop, (Q n : Measure ℝ).real {y | x < |y|} ≤ η := by
  have hb := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hQ
    (isClosed_le (f := fun _ : ℝ => x) continuous_const continuous_abs)
  filter_upwards [eventually_lt_of_limsup_lt (hb.trans_lt hη)] with n hn
  have hmass := (measure_mono (μ := (Q n : Measure ℝ))
    (show {y : ℝ | x < |y|} ⊆ {y : ℝ | x ≤ |y|} from fun y hy => show x ≤ |y| from le_of_lt (show x < |y| from hy))).trans hn.le
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass).trans_eq (ENNReal.toReal_ofReal hη')

private theorem short_block_tail (hν : HX ν L) (ha : IsNorming ν a) {x η : ℝ}
    (hx : 0 < x) (hη : 0 < η) :
    ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, (k : ℝ) ≤ δ * n + 2 →
      (blockLaw ν a n k : Measure ℝ).real {y | x < |y|} ≤ η := by
  by_contra! h
  choose q hq k hk hbad using fun j : ℕ =>
    h (1 / (j + 1 : ℝ)) (by positivity) (j + 1)
  have hqtop : Tendsto q atTop atTop :=
    tendsto_atTop_mono (fun j => (Nat.le_succ j).trans (hq j)) tendsto_id
  have hi : Tendsto (fun j : ℕ => 2 / (q j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hqtop)
  have hsmall : Tendsto (fun j => (k j : ℝ) / q j) atTop (𝓝 (0 : ℝ)) := by
    refine squeeze_zero (g := fun j : ℕ => 1 / (j + 1 : ℝ) + 2 / (q j : ℝ))
      (fun _ => by positivity) (fun j => ?_) ?_
    · have hpos : (0 : ℝ) < q j := by exact_mod_cast (Nat.succ_pos j).trans_le (hq j)
      apply (div_le_iff₀ hpos).2
      convert hk j using 1
      field_simp
    · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add hi
  have hQ := tendsto_blockLaw hν ha hqtop (t := 0) hsmall
  have hmass : (incrementLaw 0 : Measure ℝ) {y | x ≤ |y|} < ENNReal.ofReal η := by
    rw [incrementLaw_zero]
    simpa [not_le.mpr hx] using ENNReal.ofReal_pos.mpr hη
  obtain ⟨j, hj⟩ := (eventual_tail_bound hQ hmass hη.le).exists
  exact (hbad j).not_ge hj

private theorem horizon_block_tail (hν : HX ν L) (ha : IsNorming ν a) (T : ℝ≥0)
    {η : ℝ} (hη : 0 < η) :
    ∃ R > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, k ≤ ⌊(n : ℝ) * T⌋₊ →
      (blockLaw ν a n k : Measure ℝ).real {y | R < |y|} ≤ η := by
  by_contra! h
  choose q hq k hk hbad using fun j : ℕ =>
    h (j + 1 : ℝ) (by positivity) (j + 1)
  let d (j : ℕ) : ℝ≥0 := (k j : ℝ≥0) / q j
  have hd (j : ℕ) : d j ∈ Icc 0 T := by
    refine ⟨bot_le, ?_⟩
    have hpos : (0 : ℝ) < q j := by exact_mod_cast (Nat.succ_pos j).trans_le (hq j)
    change (k j : ℝ) / q j ≤ T
    exact (div_le_iff₀ hpos).2
      ((Nat.cast_le.mpr (hk j)).trans ((Nat.floor_le (by positivity)).trans_eq (mul_comm _ _)))
  obtain ⟨t, -, r, hr, hlim⟩ := isCompact_Icc.tendsto_subseq hd
  have hqtop : Tendsto q atTop atTop :=
    tendsto_atTop_mono (fun j => (Nat.le_succ j).trans (hq j)) tendsto_id
  have hQ := tendsto_blockLaw hν ha (q := q ∘ r) (k := k ∘ r)
    (hqtop.comp hr.tendsto_atTop) (NNReal.tendsto_coe.mpr hlim)
  have hmass : ∃ R : ℕ, (incrementLaw t : Measure ℝ) {y | (R : ℝ) ≤ |y|} <
      ENNReal.ofReal η := by
    have hlim := tendsto_measure_iInter_atTop
      (μ := (incrementLaw t : Measure ℝ)) (s := fun (R : ℕ) => {y : ℝ | (R : ℝ) ≤ |y|})
      (fun _ => (isClosed_le continuous_const continuous_abs).measurableSet.nullMeasurableSet)
      (fun i j hij y hy => show (i : ℝ) ≤ |y| from
        (Nat.cast_le.mpr hij).trans (show (j : ℝ) ≤ |y| from hy))
      ⟨0, measure_ne_top _ _⟩
    have hnone : (⋂ R : ℕ, {y : ℝ | (R : ℝ) ≤ |y|}) = ∅ := by
      ext y
      simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      obtain ⟨R, hR⟩ := exists_nat_gt |y|
      exact fun h => hR.not_ge (h R)
    rw [hnone, measure_empty] at hlim
    exact (hlim.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη))).exists
  obtain ⟨R, hR⟩ := hmass
  obtain ⟨j, hj, hjR⟩ := ((eventual_tail_bound hQ hR hη.le).and
    (hr.tendsto_atTop.eventually (eventually_ge_atTop R))).exists
  have hle : (R : ℝ) ≤ (r j : ℝ) + 1 := by exact_mod_cast hjR.trans (Nat.le_succ _)
  have hmono : (blockLaw ν a (q (r j)) (k (r j)) : Measure ℝ).real
      {y | (r j : ℝ) + 1 < |y|} ≤ _ :=
    measureReal_mono (fun y hy => show (R : ℝ) < |y| from
      lt_of_le_of_lt hle (show (r j : ℝ) + 1 < |y| from hy)) (measure_ne_top _ _)
  exact (hbad (r j)).not_ge (hmono.trans hj)

private theorem maxTail_le_of_block_tail (n k : ℕ) {R η : ℝ}
    (hη : η ≤ 1 / 2)
    (htail : ∀ j ≤ k, (blockLaw ν a n j : Measure ℝ).real {y | R < |y|} ≤ η) :
    maxTail (rowLaw ν a n) k (2 * R) ≤ 2 * η := by
  have hsafe : ∀ j ≤ k, (1 / 2 : ℝ) ≤
      (sumLaw (rowLaw ν a n) j : Measure ℝ).real {y | |y| ≤ R} := by
    intro j hj
    rw [sumLaw_rowLaw]
    have hcompl : {y : ℝ | |y| ≤ R} = {y | R < |y|}ᶜ := by ext; simp
    rw [hcompl, measureReal_compl (measurableSet_lt measurable_const (by fun_prop)),
      probReal_univ]
    linarith [htail j hj]
  have hmax := maximal_le_two_mul_tail _ k R hsafe
  rw [sumLaw_rowLaw] at hmax
  exact hmax.trans (mul_le_mul_of_nonneg_left (htail k le_rfl) (by norm_num))

private theorem short_maxTail (hν : HX ν L) (ha : IsNorming ν a) :
    ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ,
      (k : ℝ) ≤ δ * n + 2 → maxTail (rowLaw ν a n) k ε ≤ η := by
  intro ε hε η hη
  let q := min (η / 2) (1 / 2 : ℝ)
  obtain ⟨δ, hδ, N, htail⟩ := short_block_tail hν ha (half_pos hε)
    (show 0 < q from lt_min (half_pos hη) (by norm_num))
  refine ⟨δ, hδ, N, fun n hn k hk => ?_⟩
  have hmax := maxTail_le_of_block_tail n k (min_le_right (η / 2) (1 / 2 : ℝ))
    (fun j hj => htail n hn j ((Nat.cast_le.mpr hj).trans hk))
  rw [show 2 * (ε / 2) = ε by ring] at hmax
  exact hmax.trans (by linarith [min_le_left (η / 2) (1 / 2 : ℝ)])

private theorem horizon_maxTail (hν : HX ν L) (ha : IsNorming ν a) (T : ℝ≥0) :
    ∀ η > 0, ∃ K > 0, ∃ N : ℕ, ∀ n ≥ N,
      maxTail (rowLaw ν a n) ⌊(n : ℝ) * T⌋₊ K ≤ η := by
  intro η hη
  let q := min (η / 2) (1 / 2 : ℝ)
  obtain ⟨R, hR, N, htail⟩ := horizon_block_tail hν ha T
    (show 0 < q from lt_min (half_pos hη) (by norm_num))
  refine ⟨2 * R, by positivity, N, fun n hn => ?_⟩
  exact (maxTail_le_of_block_tail n _ (min_le_right (η / 2) (1 / 2 : ℝ))
    (htail n hn)).trans (by linarith [min_le_left (η / 2) (1 / 2 : ℝ)])

-- Adapted from BGW.Probability.Levy.CompactCadlagLawAuxTightness.
-- The two short-time maximal estimates here apply to the centered walk rows.
private theorem stepPath_modulus_eventually (hν : HX ν L) (ha : IsNorming ν a)
    (T : ℝ≥0) (hT : (0 : ℝ) < T) :
    ∀ ε > 0, ∀ η > 0, ∃ δ : ℝ, 0 < δ ∧ δ < (T : ℝ) ∧ ∃ N : ℕ, ∀ m ≥ N,
      (stepPathLaw (rowLaw ν a m) (T : ℝ) (fun _ => 1) m :
        Measure (D (T : ℝ) ℝ)) {f | ε < cadlagModulus f δ} ≤ ENNReal.ofReal η := by
  intro ε hε η hη
  let e := ε / 8
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨d, hd, Nsafe, hsafe⟩ := short_maxTail hν ha e he (1 / 2) (by norm_num)
  let C := 2 * (2 * T / d + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  let q := η / (2 * (C + 2))
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨α, hα, Nshort, hshort⟩ := short_maxTail hν ha e he q hq
  let δ := min (α / 4) (T / 8)
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδα : δ ≤ α / 4 := min_le_left _ _
  have hδT4 : 4 * δ < T := by
    have hδT : δ ≤ T / 8 := min_le_right _ _
    dsimp [δ] at hδT ⊢
    nlinarith [hT]
  have hδT : δ < T := by linarith
  have hδT2 : 2 * δ ≤ T := by linarith
  let L := fun n : ℕ => ⌊d * (n : ℝ)⌋₊
  have hLtop : Tendsto L atTop atTop := by
    simpa [L] using tendsto_nat_floor_mul_atTop d hd
  obtain ⟨NL, hNL⟩ := Filter.eventually_atTop.1
    (hLtop.eventually (Filter.eventually_ge_atTop 2))
  have hαtop : Tendsto (fun n : ℕ => α * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hα tendsto_natCast_atTop_atTop
  obtain ⟨Nα, hNα⟩ := Filter.eventually_atTop.1
    (hαtop.eventually (Filter.eventually_ge_atTop 2))
  let N := max 1 (max Nsafe (max Nshort (max NL Nα)))
  refine ⟨δ, hδpos, hδT, N, ?_⟩
  intro n hn
  have hnOne : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnSafe : Nsafe ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnShort : Nshort ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hnL : NL ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) hn)))
  have hnα : Nα ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) hn)))
  let B : ℕ → ℝ := fun _ => 1
  have hnB : 0 < B n := by simp [B]
  let M := ⌊(n : ℝ) * T⌋₊
  let Lₙ := L n
  let mclose := ⌈2 * (n : ℝ) * δ + 2⌉₊
  let minitial := ⌊2 * (n : ℝ) * δ⌋₊
  let mterminal := ⌊(n : ℝ) * T⌋₊ - ⌊(n : ℝ) * (T - 2 * δ)⌋₊
  have hLnat : 2 ≤ Lₙ := hNL n hnL
  have hLcast : 2 ≤ (Lₙ : ℝ) := by exact_mod_cast hLnat
  have han : 2 ≤ d * (n : ℝ) := by
    have hfloor : (Lₙ : ℝ) ≤ d * (n : ℝ) := by
      dsimp [Lₙ, L]
      exact Nat.floor_le (by positivity)
    linarith
  have hLlower : d * (n : ℝ) / 2 ≤ (Lₙ : ℝ) := by
    have hfloor : d * (n : ℝ) - 1 < (Lₙ : ℝ) := by
      dsimp [Lₙ, L]
      exact Nat.sub_one_lt_floor _
    nlinarith
  have hLsafe : (Lₙ : ℝ) ≤ d * (n : ℝ) + 2 := by
    have hfloor : (Lₙ : ℝ) ≤ d * (n : ℝ) := by
      dsimp [Lₙ, L]
      exact Nat.floor_le (by positivity)
    linarith
  have hsafeN : maxTail (rowLaw ν a n) Lₙ (e * B n) ≤ 1 / 2 := by
    simpa [B] using hsafe n hnSafe Lₙ hLsafe
  have hαn : 2 ≤ α * (n : ℝ) := hNα n hnα
  have hshort_bound (m : ℕ) (hm : (m : ℝ) ≤ α * (n : ℝ) + 2) :
      maxTail (rowLaw ν a n) m (e * B n) ≤ q := by
    simpa [B] using hshort n hnShort m hm
  have hMupper : (M : ℝ) ≤ (n : ℝ) * T := by
    dsimp [M]
    exact Nat.floor_le (by positivity)
  have hLpos : 0 < (Lₙ : ℝ) := by positivity
  have hratio : (M : ℝ) / (Lₙ : ℝ) ≤ 2 * T / d := by
    apply (div_le_iff₀ hLpos).2
    calc
      (M : ℝ) ≤ (n : ℝ) * T := hMupper
      _ = (2 * T / d) * (d * (n : ℝ) / 2) := by field_simp [hd.ne']
      _ ≤ (2 * T / d) * (Lₙ : ℝ) :=
        mul_le_mul_of_nonneg_left hLlower (le_of_lt (by positivity))
  have hfactor : 2 * ((M : ℝ) / (Lₙ : ℝ) + 1) ≤ C := by
    dsimp [C]
    linarith
  have hcloseLen : (mclose : ℝ) ≤ α * (n : ℝ) + 2 := by
    have hceil := Nat.ceil_le_floor_add_one (2 * (n : ℝ) * δ + 2)
    have hfloor :
        (⌊2 * (n : ℝ) * δ + 2⌋₊ : ℝ) ≤ 2 * (n : ℝ) * δ + 2 :=
      Nat.floor_le (by positivity)
    have hceilCast : (mclose : ℝ) ≤ 2 * (n : ℝ) * δ + 3 := by
      calc
        (mclose : ℝ) ≤ (⌊2 * (n : ℝ) * δ + 2⌋₊ : ℝ) + 1 := by
          dsimp [mclose]
          exact_mod_cast hceil
        _ ≤ 2 * (n : ℝ) * δ + 3 := by linarith
    nlinarith [hδα, hαn, hceilCast]
  have hinitialLen : (minitial : ℝ) ≤ α * (n : ℝ) + 2 := by
    have hfloor : (minitial : ℝ) ≤ 2 * (n : ℝ) * δ := by
      dsimp [minitial]
      exact Nat.floor_le (by positivity)
    nlinarith [hδα, hαn]
  have hterminalLen : (mterminal : ℝ) ≤ α * (n : ℝ) + 2 := by
    have hbound := floor_sub_floor_le n hδpos.le hδT2
    dsimp [mterminal] at hbound ⊢
    nlinarith [hbound, hδα, hαn]
  have hclose :
      (iidLaw (rowLaw ν a n) : Measure (ℕ → ℝ)).real
        {ω | closeExit M (e * B n) mclose ω} ≤ C * q := by
    calc
      _ ≤ 2 * ((M : ℝ) / Lₙ + 1) * maxTail (rowLaw ν a n) mclose (e * B n) :=
        measure_closeExit_le_of_safe (rowLaw ν a n) (mul_pos he hnB) (by omega)
          hsafeN mclose
      _ ≤ 2 * ((M : ℝ) / Lₙ + 1) * q :=
        mul_le_mul_of_nonneg_left (hshort_bound mclose hcloseLen) (by positivity)
      _ ≤ C * q := mul_le_mul_of_nonneg_right hfactor hq.le
  have hinitial :
      (iidLaw (rowLaw ν a n) : Measure (ℕ → ℝ)).real
        {ω | initialBad T n (B n) e δ ω} ≤ q := by
    calc
      _ ≤ maxTail (rowLaw ν a n) minitial (e * B n) :=
        measureReal_initialBad_le (rowLaw ν a n) T n hnB
      _ ≤ q := hshort_bound minitial hinitialLen
  have hterminal :
      (iidLaw (rowLaw ν a n) : Measure (ℕ → ℝ)).real
        {ω | terminalBad T n (B n) e δ ω} ≤ q := by
    calc
      _ ≤ maxTail (rowLaw ν a n) mterminal (e * B n) :=
        measureReal_terminalBad_le (rowLaw ν a n) (T := T) n hnB hδpos.le hδT2
      _ ≤ q := hshort_bound mterminal hterminalLen
  have hsum :
      (iidLaw (rowLaw ν a n) : Measure (ℕ → ℝ)).real
          {ω | closeExit M (e * B n) mclose ω} +
        (iidLaw (rowLaw ν a n) : Measure (ℕ → ℝ)).real
          {ω | initialBad T n (B n) e δ ω} +
        (iidLaw (rowLaw ν a n) : Measure (ℕ → ℝ)).real
          {ω | terminalBad T n (B n) e δ ω} ≤ η := by
    calc
      _ ≤ C * q + q + q := add_le_add (add_le_add hclose hinitial) hterminal
      _ = η / 2 := by dsimp [q]; field_simp; ring
      _ ≤ η := by linarith
  have hmod := stepPathLaw_modulus_le (rowLaw ν a n) hT B hnOne hnB he hδpos hδT4
  have hsubset : {f : D T ℝ | ε < cadlagModulus f δ} ⊆
      {f | 4 * e < cadlagModulus f δ} := by
    intro f hf
    have heps : 4 * e < ε := by dsimp [e]; linarith
    exact lt_trans heps hf
  calc
    _ ≤ (stepPathLaw (rowLaw ν a n) T B n : Measure (D T ℝ))
        {f | 4 * e < cadlagModulus f δ} :=
      measure_mono hsubset
    _ ≤ ENNReal.ofReal
        ((iidLaw (rowLaw ν a n) : Measure (ℕ → ℝ)).real
            {ω | closeExit M (e * B n) mclose ω} +
          (iidLaw (rowLaw ν a n) : Measure (ℕ → ℝ)).real
            {ω | initialBad T n (B n) e δ ω} +
          (iidLaw (rowLaw ν a n) : Measure (ℕ → ℝ)).real
            {ω | terminalBad T n (B n) e δ ω}) := by
      simpa [M, mclose, e] using hmod
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hsum


private theorem isTightMeasureSet_rowStepPathLaw (hν : HX ν L) (ha : IsNorming ν a)
    {T : ℝ≥0} (hT : 0 < (T : ℝ)) :
    IsTightMeasureSet (Set.range fun n =>
      (stepPathLaw (rowLaw ν a n) (T : ℝ) (fun _ => 1) n : Measure (D (T : ℝ) ℝ))) := by
  apply isTightMeasureSet_of_cadlagModulus_eventually
  · intro n
    exact isTightMeasureSet_stepPathLaw_singleton _ _ _ _
  · intro η hη
    obtain ⟨K, _, N, htail⟩ := horizon_maxTail hν ha T η hη
    refine ⟨Icc (-K) K, Metric.isBounded_Icc _ _, N, fun n hn => ?_⟩
    exact (stepPathLaw_not_mem_Icc_le (rowLaw ν a n) hT (fun _ => 1) n one_pos K).trans
      (ENNReal.ofReal_le_ofReal (by simpa only [mul_one] using htail n hn))
  · exact stepPath_modulus_eventually hν ha T hT

@[expose] def rowStepPathLaw (T : ℝ≥0) (n : ℕ) : ProbabilityMeasure (D (T : ℝ) ℝ) :=
  stepPathLaw (rowLaw ν a n) (T : ℝ) (fun _ => 1) n

private def intervalTime {T : ℝ≥0} (t : Icc (0 : ℝ) (T : ℝ)) : ℝ≥0 :=
  ⟨t, t.2.1⟩

private theorem tendsto_stepPath_increments (hν : HX ν L) (ha : IsNorming ν a)
    {T : ℝ≥0} {k : ℕ} (t : Fin (k + 1) → Icc (0 : ℝ) (T : ℝ)) (ht : Monotone t) :
    Tendsto (fun n => (rowStepPathLaw (ν := ν) (a := a) T n).map (incrementsMap t)) atTop
      (𝓝 (ProbabilityMeasure.pi (fun i : Fin k =>
        incrementLaw (intervalTime (t i.succ) - intervalTime (t i.castSucc))))) := by
  let block (i : Fin k) (m : ℕ) : ℕ :=
    ⌊(m : ℝ) * t i.succ⌋₊ - ⌊(m : ℝ) * t i.castSucc⌋₊
  let duration (i : Fin k) (m : ℕ) : ℝ≥0 := (block i m : ℝ≥0) / m
  have hduration (i : Fin k) : Tendsto (duration i) atTop
      (𝓝 (⟨t i.succ, (t i.succ).2.1⟩ - ⟨t i.castSucc, (t i.castSucc).2.1⟩)) := by
    rw [← NNReal.tendsto_coe]
    have htime : (⟨t i.castSucc, (t i.castSucc).2.1⟩ : ℝ≥0) ≤
        ⟨t i.succ, (t i.succ).2.1⟩ := ht (Fin.castSucc_le_succ i)
    have hfloor (m : ℕ) : ⌊(m : ℝ) * (t i.castSucc : ℝ)⌋₊ ≤
        ⌊(m : ℝ) * (t i.succ : ℝ)⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left
        (ht (Fin.castSucc_le_succ i)) (Nat.cast_nonneg m))
    have hs := (tendsto_nat_floor_mul_div_atTop
      (a := ((t i.succ : ℝ))) (t i.succ).2.1)
    have hp := (tendsto_nat_floor_mul_div_atTop
      (a := ((t i.castSucc : ℝ))) (t i.castSucc).2.1)
    simp only [mul_comm ((t i.succ : ℝ))] at hs
    simp only [mul_comm ((t i.castSucc : ℝ))] at hp
    have hlim := (hs.sub hp).comp tendsto_natCast_atTop_atTop
    rw [NNReal.coe_sub htime]
    change Tendsto (fun m => (duration i m : ℝ)) atTop
      (𝓝 ((t i.succ : ℝ) - (t i.castSucc : ℝ)))
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    change (⌊(m : ℝ) * (t i.succ : ℝ)⌋₊ : ℝ) / (m : ℝ) -
      (⌊(m : ℝ) * (t i.castSucc : ℝ)⌋₊ : ℝ) / (m : ℝ) = (duration i m : ℝ)
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    simp only [duration, block, NNReal.coe_div, NNReal.coe_natCast,
      Nat.cast_sub (hfloor m)]
    field_simp
  have hblock (i : Fin k) := tendsto_blockLaw hν ha (q := id) (k := block i) tendsto_id
    (NNReal.tendsto_coe.mpr (hduration i))
  have hprod := ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr hblock)
  apply hprod.congr' (Eventually.of_forall fun n => ?_)
  apply ProbabilityMeasure.toMeasure_injective
  simp only [Function.comp_apply, rowStepPathLaw, ProbabilityMeasure.toMeasure_pi]
  simpa only [id_eq, block, sumLaw_rowLaw, div_one, Measure.map_id'] using
    (map_stepPathLaw_incrementsMap (rowLaw ν a n) (T : ℝ) (fun _ => 1) n t ht).symm

private theorem map_process_increments {P : ProbabilityMeasure DLoc}
    (hP : IsCauchyProcess (P : Measure DLoc)) {T : ℝ≥0} {k : ℕ}
    (t : Fin (k + 1) → Icc (0 : ℝ) (T : ℝ)) (ht : Monotone t) :
    ((P.map (DLoc.restrict T)).map (incrementsMap t)) =
      ProbabilityMeasure.pi (fun i : Fin k =>
        incrementLaw (intervalTime (t i.succ) - intervalTime (t i.castSucc))) := by
  let u := intervalTime ∘ t
  have hu : Monotone u := fun _ _ hij => ht hij
  let inc (i : Fin k) (p : DLoc) := DLoc.eval (u i.succ) p - DLoc.eval (u i.castSucc) p
  have hm (i : Fin k) : Measurable (inc i) :=
    (DLoc.measurable_eval _).sub (DLoc.measurable_eval _)
  have heq : incrementsMap t ∘ DLoc.restrict T = fun p i => inc i p := rfl
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_pi]
  rw [Measure.map_map (measurable_incrementsMap t) (DLoc.measurable_restrict T), heq]
  rw [((hP.2.2 k u hu).1).map_fun_eq_pi_map (fun i => (hm i).aemeasurable)]
  congr 1
  funext i
  rw [(hP.2.2 k u hu).2 i]
  have hle : intervalTime (t i.castSucc) ≤ intervalTime (t i.succ) :=
    hu (Fin.castSucc_le_succ i)
  simp only [incrementLaw, ProbabilityMeasure.toMeasure_map, cauchyIncrement, drift,
    NNReal.coe_sub hle, u, Function.comp_apply]

private theorem ae_start_of_process {P : ProbabilityMeasure DLoc}
    (hP : IsCauchyProcess (P : Measure DLoc)) (T : ℝ≥0) :
    ∀ᵐ f ∂(P.map (DLoc.restrict T) : Measure (D (T : ℝ) ℝ)),
      f ⟨0, le_rfl, T.coe_nonneg⟩ = 0 := by
  let z : Icc (0 : ℝ) (T : ℝ) := ⟨0, le_rfl, T.coe_nonneg⟩
  have hm : MeasurableSet {f : D (T : ℝ) ℝ | f z = 0} :=
    BGW.Skorokhod.measurable_eval z (measurableSet_singleton 0)
  rw [ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (DLoc.measurable_restrict T).aemeasurable hm).2
  have he := ae_map_iff (μ := (P : Measure DLoc)) (DLoc.measurable_eval 0).aemeasurable
    (measurableSet_singleton (0 : ℝ))
  rw [hP.2.1] at he
  exact he.mp ((ae_dirac_iff (measurableSet_singleton (0 : ℝ))).mpr (mem_singleton _))

private theorem ae_start_of_stepPath (T : ℝ≥0) (n : ℕ) :
    ∀ᵐ f ∂(rowStepPathLaw (ν := ν) (a := a) T n : Measure (D (T : ℝ) ℝ)),
      f ⟨0, le_rfl, T.coe_nonneg⟩ = 0 := by
  let z : Icc (0 : ℝ) (T : ℝ) := ⟨0, le_rfl, T.coe_nonneg⟩
  have hm : MeasurableSet {f : D (T : ℝ) ℝ | f z = 0} :=
    BGW.Skorokhod.measurable_eval z (measurableSet_singleton 0)
  change ∀ᵐ f ∂((iidLaw (rowLaw ν a n) : Measure (ℕ → ℝ)).map
    (realStepPath (T : ℝ) n 1)), f z = 0
  exact (ae_map_iff (measurable_realStepPath _ _ _).aemeasurable hm).2
    (ae_of_all _ (realStepPath_apply_zero T.coe_nonneg n 1))

-- The reconstruction from the increments is adapted from BGW.Probability.Levy.CadlagLaw.
private theorem tendsto_stepPath_positions (hν : HX ν L) (ha : IsNorming ν a)
    {P : ProbabilityMeasure DLoc} (hP : IsCauchyProcess (P : Measure DLoc))
    (T : ℝ≥0) (s : Finset (Icc (0 : ℝ) (T : ℝ))) :
    Tendsto (fun n => (rowStepPathLaw (ν := ν) (a := a) T n).map
      (fun f (q : s) => f q)) atTop
      (𝓝 ((P.map (DLoc.restrict T)).map (fun f (q : s) => f q))) := by
  classical
  let z : Icc (0 : ℝ) (T : ℝ) := ⟨0, le_rfl, T.coe_nonneg⟩
  let r := insert z s
  let k := r.card - 1
  have hr : 0 < r.card := Finset.card_pos.mpr ⟨z, Finset.mem_insert_self _ _⟩
  have hk : r.card = k + 1 := by dsimp [k]; omega
  let e : Fin (k + 1) ≃o r := r.orderIsoOfFin hk
  let v : Fin (k + 1) → Icc (0 : ℝ) (T : ℝ) := fun i => (e i).val
  have hv : Monotone v := e.monotone
  have hv0 : v 0 = z := by
    let iz : r := ⟨z, Finset.mem_insert_self _ _⟩
    have hmin := hv (Fin.zero_le (e.symm iz))
    have he : v (e.symm iz) = z := congrArg Subtype.val (e.apply_symm_apply iz)
    rw [he] at hmin
    exact le_antisymm hmin (v 0).2.1
  let ev (p : D (T : ℝ) ℝ) (q : s) := p q
  let idx (q : s) : Fin (k + 1) := e.symm ⟨q, Finset.mem_insert_of_mem q.2⟩
  let recon (x : Fin k → ℝ) (q : s) :=
    ∑ j : Fin (idx q).val, x ⟨j.val, by have := (idx q).isLt; omega⟩
  have hrecon : Continuous recon := continuous_pi fun _ => by
    dsimp only [recon]
    fun_prop
  have hmap (R : ProbabilityMeasure (D (T : ℝ) ℝ))
      (hR : ∀ᵐ p ∂(R : Measure (D (T : ℝ) ℝ)), p z = 0) :
      R.map ev = (R.map (incrementsMap v)).map recon := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map,
      Measure.map_map hrecon.measurable (measurable_incrementsMap v)]
    apply Measure.map_congr
    filter_upwards [hR] with p hp
    funext q
    let g (j : ℕ) := p (v ⟨min j k, by omega⟩)
    have hg (j : ℕ) (hj : j ≤ k) : g j = p (v ⟨j, by omega⟩) :=
      congrArg (fun i => p (v i)) (Fin.ext (min_eq_left hj))
    have hi : (idx q).val ≤ k := Nat.le_of_lt_succ (idx q).isLt
    have hend : v (idx q) = q.val := congrArg Subtype.val (e.apply_symm_apply _)
    have hsum : recon (incrementsMap v p) q = ∑ j ∈ Finset.range (idx q).val,
        (g (j + 1) - g j) := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      rw [hg (j.val + 1) (by omega), hg j.val (by omega)]
      rfl
    change p q = recon (incrementsMap v p) q
    rw [hsum, Finset.sum_range_sub, hg _ hi, hg 0 (Nat.zero_le k), hend]
    change p q = p q - p (v 0)
    rw [hv0, hp, sub_zero]
  have hlim := tendsto_stepPath_increments hν ha v hv
  rw [← map_process_increments hP v hv] at hlim
  have hlim' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hrecon
  simpa only [← hmap _ (ae_start_of_stepPath (ν := ν) (a := a) T _),
    ← hmap _ (ae_start_of_process hP T)] using hlim'

theorem tendsto_rowStepPathLaw (hν : HX ν L) (ha : IsNorming ν a)
    {P : ProbabilityMeasure DLoc} (hP : IsCauchyProcess (P : Measure DLoc))
    {T : ℝ≥0} (hT : 0 < (T : ℝ)) :
    Tendsto (rowStepPathLaw (ν := ν) (a := a) T) atTop (𝓝 (P.map (DLoc.restrict T))) := by
  let Q := rowStepPathLaw (ν := ν) (a := a) T
  have htight := isTightMeasureSet_rowStepPathLaw hν ha hT
  have hcompact : IsCompact (closure (Set.range Q)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert htight using 1
    ext M
    simp [Q, rowStepPathLaw]
  apply Filter.tendsto_of_subseq_tendsto
  intro q hq
  obtain ⟨R, _, r, hr, hR⟩ := hcompact.tendsto_subseq
    (x := Q ∘ q) (fun j => subset_closure (Set.mem_range_self (q j)))
  obtain ⟨S, hd, hterminal, hc⟩ :=
    BGW.Probability.Feller.exists_dense_terminal_times_without_fixed_jumps hT.le R
  have heq := BGW.Probability.Feller.eq_pathLaw_of_tendsto_finiteDimensional_on_dense hT.le
    (Q ∘ q ∘ r) R (P.map (DLoc.restrict T)) hR S hd hterminal hc
    (fun s _ => (tendsto_stepPath_positions hν ha hP T s).comp (hq.comp hr.tendsto_atTop))
  exact ⟨r, heq ▸ hR⟩

private def rowSteps (ν : Measure ℤ) (a : ℕ → ℝ) (n : ℕ) (ω : Increments)
    (i : ℕ) : ℝ :=
  ((ω i : ℝ) - truncMean ν (a n)) / a n

omit [IsProbabilityMeasure ν] in
private theorem measurable_rowSteps (n : ℕ) : Measurable (rowSteps ν a n) :=
  Measurable.of_eval fun i => (measurable_of_countable (fun z : ℤ =>
    ((z : ℝ) - truncMean ν (a n)) / a n)).comp (measurable_pi_apply i)

omit [IsProbabilityMeasure ν] in
private theorem partialSum_rowSteps (n k : ℕ) (ω : Increments) :
    partialSum (rowSteps ν a n ω) k =
      ((W ω k : ℝ) - (k : ℝ) * truncMean ν (a n)) / a n := by
  simp only [W]
  induction k with
  | zero => simp [partialSum, walkPath_zero]
  | succ k ih =>
    rw [show partialSum (rowSteps ν a n ω) (k + 1) =
      partialSum (rowSteps ν a n ω) k + rowSteps ν a n ω k from Finset.sum_range_succ _ _,
      ih, walkPath_succ, Nat.cast_succ, Int.cast_add, rowSteps]
    ring

private theorem map_rowSteps (n : ℕ) :
    (walkLaw ν).map (rowSteps ν a n) = (iidLaw (rowLaw ν a n) : Measure (ℕ → ℝ)) := by
  rw [coe_iidLaw, walkLaw]
  exact Measure.infinitePi_map_pi (μ := fun _ : ℕ => ν)
      (f := fun _ z => ((z : ℝ) - truncMean ν (a n)) / a n)
      (fun _ => measurable_of_countable _)

omit [IsProbabilityMeasure ν] in
private theorem centeredWalkD_restrict_apply (T : ℝ≥0) (n : ℕ) (ω : Increments)
    (t : Icc (0 : ℝ) (T : ℝ)) :
    (centeredWalkD n (a n) (b ν a n) ω).restrict T t =
      (W ω ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / a n - (b ν a n / a n) * (t : ℝ) := by
  have ht : 0 ≤ (n : ℝ) * (t : ℝ) := mul_nonneg (Nat.cast_nonneg _) t.2.1
  change (W ω ⌊(n : ℝ) * ((t : ℝ) - 0)⌋.toNat : ℝ) / a n -
    (b ν a n / a n) * (t : ℝ) = _
  rw [sub_zero, ← Int.natCast_floor_eq_floor ht, Int.toNat_natCast]

omit [IsProbabilityMeasure ν] in
theorem measurable_centeredWalkD_restrict (T : ℝ≥0) (n : ℕ) :
    Measurable (fun ω : Increments => (centeredWalkD n (a n) (b ν a n) ω).restrict T) := by
  let X (ω : Increments) := (centeredWalkD n (a n) (b ν a n) ω).restrict T
  have heq : (inferInstance : MeasurableSpace (D (T : ℝ) ℝ)) =
      ⨆ t : Icc (0 : ℝ) (T : ℝ), ⨆ _ : t ∈ (univ : Set (Icc (0 : ℝ) (T : ℝ))),
        MeasurableSpace.comap (fun f : D (T : ℝ) ℝ => f t) inferInstance :=
    BGW.Skorokhod.measurableSpace_eq_iSup_comap_eval dense_univ T.coe_nonneg (mem_univ _)
  apply measurable_iff_comap_le.mpr
  refine (le_of_eq (congrArg (MeasurableSpace.comap X) heq)).trans ?_
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro t
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro _
  rw [MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  simp only [X]
  exact ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
    (measurable_walkPath _)).div_const _ |>.sub measurable_const

omit [IsProbabilityMeasure ν] in
private theorem dist_centeredWalkD_stepPath (T : ℝ≥0) (n : ℕ) (ω : Increments) :
    dist ((centeredWalkD n (a n) (b ν a n) ω).restrict T)
      (realStepPath (T : ℝ) n 1 (rowSteps ν a n ω)) ≤ |truncMean ν (a n) / a n| := by
  let : Nonempty (Icc (0 : ℝ) (T : ℝ)) := ⟨⟨0, le_rfl, T.coe_nonneg⟩⟩
  apply (dist_le_iSup_dist _ _).trans
  apply ciSup_le
  intro t
  rw [centeredWalkD_restrict_apply, realStepPath_apply, div_one, partialSum_rowSteps]
  rw [Real.dist_eq]
  have hdiff : (W ω ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / a n -
      (b ν a n / a n) * (t : ℝ) -
        (((W ω ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) -
          (⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) * truncMean ν (a n)) / a n) =
      ((⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) - (n : ℝ) * t) * (truncMean ν (a n) / a n) := by
    simp only [b, truncCentering]
    ring
  rw [hdiff, abs_mul]
  have ht : 0 ≤ (n : ℝ) * (t : ℝ) := mul_nonneg (Nat.cast_nonneg _) t.2.1
  have hfloor := Nat.floor_le ht
  have hceil := Nat.lt_floor_add_one ((n : ℝ) * (t : ℝ))
  have hle : |(⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) - (n : ℝ) * t| ≤ 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hfloor)]
    linarith
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hle (abs_nonneg _)

theorem tendsto_step_centering (hν : HX ν L) (ha : IsNorming ν a) :
    Tendsto (fun n => truncMean ν (a n) / a n) atTop (𝓝 0) := by
  have hat := (indexOneStepLaw hν).tendsto_scale_atTop ha
  have htrunc : Tendsto (fun n => truncMean ν (a n)) atTop (𝓝 (∫ z, (z : ℝ) ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun z : ℤ => ‖(z : ℝ)‖)
      (fun _ => (measurable_of_countable _).aestronglyMeasurable) hν.integrable.norm
    · intro n
      exact ae_of_all _ (fun z => by split_ifs <;> simp)
    · refine ae_of_all _ fun z => tendsto_const_nhds.congr' ?_
      filter_upwards [hat.eventually_ge_atTop |(z : ℝ)|] with n hn
      simp only [ite_eq_left hn]
  exact htrunc.div_atTop hat

private theorem weakly_zero_horizon {P : ProbabilityMeasure DLoc}
    (hP : IsCauchyProcess (P : Measure DLoc)) :
    Weakly (fun n => (walkLaw ν).map
      (fun ω => (centeredWalkD n (a n) (b ν a n) ω).restrict 0))
      ((P : Measure DLoc).map (DLoc.restrict 0)) := by
  let z := DLoc.zero.restrict 0
  have hz (t : Icc (0 : ℝ) 0) : (t : ℝ) = 0 := le_antisymm t.2.2 t.2.1
  have hpoint (n : ℕ) (ω : Increments) :
      (centeredWalkD n (a n) (b ν a n) ω).restrict 0 = z := by
    ext t
    change (centeredWalkD n (a n) (b ν a n) ω).restrict 0 t = 0
    rw [centeredWalkD_restrict_apply, hz t]
    simp [W, walkPath_zero]
  have hlimit : (P : Measure DLoc).map (DLoc.restrict 0) = Measure.dirac z := by
    have hae := ae_start_of_process hP 0
    rw [ProbabilityMeasure.toMeasure_map] at hae
    have hconst : (id : D ((0 : ℝ≥0) : ℝ) ℝ → D ((0 : ℝ≥0) : ℝ) ℝ) =ᵐ[
        (P : Measure DLoc).map (DLoc.restrict 0)] fun _ => z := by
      filter_upwards [hae] with f hf
      ext t
      have ht : t = ⟨0, le_rfl, le_rfl⟩ := Subtype.ext (hz t)
      change f t = 0
      rw [ht]
      exact hf
    calc
      _ = ((P : Measure DLoc).map (DLoc.restrict 0)).map id := Measure.map_id'.symm
      _ = ((P : Measure DLoc).map (DLoc.restrict 0)).map (fun _ => z) := Measure.map_congr hconst
      _ = _ := by
        rw [Measure.map_const, measure_univ, one_smul]
  have hwalk (n : ℕ) : (walkLaw ν).map
      (fun ω => (centeredWalkD n (a n) (b ν a n) ω).restrict 0) = Measure.dirac z := by
    rw [funext (hpoint n), Measure.map_const]
    let hstep : IsProbabilityMeasure ν := ‹IsProbabilityMeasure ν›
    have hprob : IsProbabilityMeasure (walkLaw ν) := by unfold walkLaw; infer_instance
    rw [hprob.measure_univ, one_smul]
  intro f
  simp only [hlimit, hwalk]
  exact tendsto_const_nhds

theorem weakly_centeredWalk (hν : HX ν L) (ha : IsNorming ν a)
    {P : ProbabilityMeasure DLoc} (hP : IsCauchyProcess (P : Measure DLoc)) (T : ℝ≥0) :
    Weakly (fun n => (walkLaw ν).map
      (fun ω => (centeredWalkD n (a n) (b ν a n) ω).restrict T))
      ((P : Measure DLoc).map (DLoc.restrict T)) := by
  rcases eq_or_ne T 0 with rfl | hT
  · exact weakly_zero_horizon (ν := ν) (a := a) hP
  have hTpos : (0 : ℝ) < T := NNReal.coe_pos.mpr (pos_of_ne_zero hT)
  let M : ProbabilityMeasure Increments := ⟨walkLaw ν, by unfold walkLaw; infer_instance⟩
  have hmap (n : ℕ) :
      M.map (fun ω => realStepPath (T : ℝ) n 1 (rowSteps ν a n ω)) =
        rowStepPathLaw (ν := ν) (a := a) T n := by
    apply ProbabilityMeasure.toMeasure_injective
    change (walkLaw ν).map (realStepPath (T : ℝ) n 1 ∘ rowSteps ν a n) =
      (stepPathLaw (rowLaw ν a n) (T : ℝ) (fun _ => 1) n : Measure _)
    rw [← Measure.map_map (measurable_realStepPath _ _ _) (measurable_rowSteps n),
      map_rowSteps, coe_stepPathLaw]
  have hlim := tendsto_rowStepPathLaw hν ha hP hTpos
  have hcv := BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability
    (fun _ => M)
    (F := fun n ω => (centeredWalkD n (a n) (b ν a n) ω).restrict T)
    (G := fun n ω => realStepPath (T : ℝ) n 1 (rowSteps ν a n ω))
    (measurable_centeredWalkD_restrict T)
    (fun n => (measurable_realStepPath _ _ _).comp (measurable_rowSteps n))
    (ν := P.map (DLoc.restrict T)) (fun ε hε => ?_) (by simpa only [hmap] using hlim)
  · exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hcv
  · apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
    have hcenter := (tendsto_step_centering hν ha).abs
    simp only [abs_zero] at hcenter
    filter_upwards [hcenter.eventually (Iio_mem_nhds hε)] with n hn
    have hemp : {ω : Increments | ε <
        dist ((centeredWalkD n (a n) (b ν a n) ω).restrict T)
          (realStepPath (T : ℝ) n 1 (rowSteps ν a n ω))} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hω
      exact (not_lt_of_ge ((dist_centeredWalkD_stepPath T n ω).trans hn.le)) hω
    simp only [hemp, measureReal_empty]

end CauchyFunctionalLimit

/-- Equation (`eq:cvfonctionnelle`). -/
theorem cauchy_functional_limit_proof (hν : HX ν L) (ha : IsNorming ν a) :
    ∃ P : Measure DLoc, IsCauchyProcess P ∧ ∀ horizon : ℝ≥0,
      Weakly (fun n => (walkLaw ν).map
        (fun ω => (centeredWalkD n (a n) (b ν a n) ω).restrict horizon))
        (P.map (DLoc.restrict horizon)) := by
  obtain ⟨P, hP⟩ := CauchyFunctionalLimit.exists_process
  let : IsProbabilityMeasure P := hP.1
  exact ⟨P, hP, CauchyFunctionalLimit.weakly_centeredWalk hν ha (P := ⟨P, inferInstance⟩) hP⟩

end CriticalCauchyCondensation

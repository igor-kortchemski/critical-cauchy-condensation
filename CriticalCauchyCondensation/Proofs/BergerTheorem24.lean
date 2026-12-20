module

public import CriticalCauchyCondensation.Defs
import BGW.StableTrees.IndexOne.BergerLocalLimit
import BGW.StableTrees.IndexOne.ConcentrationAux
import BGW.StableTrees.IndexOne.SmallMaximum
import BGW.StableTrees.IndexOne.FukNagaev
import BGW.StableTrees.Attraction.TailTransfer
import CriticalCauchyCondensation.Proofs.BergerTheorem24.Concentration

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccBergerTheorem24ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccBergerTheorem24GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccBergerTheorem24MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}

variable [IsProbabilityMeasure ν]

private theorem strict_tail_asymptotic (hν : HX ν L) :
    Tendsto (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)} / (L x / x))
      atTop (𝓝 1) := by
  have hshift : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  have hratio : Tendsto (fun x : ℝ => (x + 1) / x) atTop (𝓝 1) := by
    have H := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_add 1
    apply (show Tendsto (fun x : ℝ => 1 + x⁻¹) atTop (𝓝 1) by simpa using H).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp
  have hL := BGW.StableTrees.Attraction.TailTransfer.slow_ratio_tendsto hν.slow.measurable
    (fun x hx => (hν.slow.pos x hx).le) hν.slow.variation one_pos tendsto_id hratio
  have hlo : Tendsto (fun x : ℝ => rightTail ν (x + 1) / (L x / x)) atTop (𝓝 1) := by
    have H := ((hν.tail.comp hshift).mul hL).div hratio one_ne_zero
    simp only [mul_one, div_one] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hy : 0 < x + 1 := by positivity
    simp only [Pi.div_apply, Function.comp_apply, id_eq, div_mul_cancel₀ _ hx.ne']
    field_simp [(hν.slow.pos x hx).ne', (hν.slow.pos _ hy).ne', hx.ne', hy.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hν.tail ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    apply div_le_div_of_nonneg_right _ (by positivity [hν.slow.pos x hx])
    exact measureReal_mono (fun z hz => by
      change x + 1 ≤ (z : ℝ) at hz
      change x < (z : ℝ)
      linarith) (measure_ne_top ν _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    apply div_le_div_of_nonneg_right _ (by positivity [hν.slow.pos x hx])
    exact measureReal_mono (fun z hz => show x ≤ (z : ℝ) from hz.le) (measure_ne_top ν _)

private theorem indexOne_of_HX (hν : HX ν L) : IsIndexOneStepLaw ν := by
  refine ⟨hν.skipFree, hν.integrable, ?_⟩
  intro c hc
  have htail := strict_tail_asymptotic hν
  have hscaled := htail.comp (tendsto_id.const_mul_atTop hc)
  have H := ((hscaled.div htail one_ne_zero).mul (hν.slow.variation c hc)).div_const c
  simp only [div_one, one_mul, Real.rpow_neg hc.le, Real.rpow_one, one_div] at H ⊢
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    htail.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with x hx ht
  have hcx : 0 < c * x := mul_pos hc hx
  have hmass : ν.real {z : ℤ | x < (z : ℝ)} ≠ 0 := by
    intro hz
    rw [hz, zero_div] at ht
    exact (lt_irrefl _ ht)
  change (ν.real {z : ℤ | c * x < (z : ℝ)} / (L (c * x) / (c * x))) /
    (ν.real {z : ℤ | x < (z : ℝ)} / (L x / x)) * (L (c * x) / L x) / c =
    ν.real {z : ℤ | c * x < (z : ℝ)} / ν.real {z : ℤ | x < (z : ℝ)}
  field_simp [(hν.slow.pos x hx).ne', (hν.slow.pos _ hcx).ne', hx.ne', hc.ne', hmass]

-- Adapted from BGW.StableTrees.IndexOne.DeletedResidual.
theorem BergerTheorem24.atom_neg_one_pos_of_mean_zero {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) (hmean : (∫ z, (z : ℝ) ∂ν) = 0) :
    0 < ν.real {-1} := by
  by_contra hnot
  have hzeroReal : ν.real {-1} = 0 :=
    le_antisymm (le_of_not_gt hnot) measureReal_nonneg
  have hzero : ν {-1} = 0 := (measureReal_eq_zero_iff (measure_ne_top ν _)).1 hzeroReal
  have hnonneg : ∀ᵐ z : ℤ ∂ν, (0 : ℝ) ≤ (z : ℝ) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hν.skipFree,
      measure_eq_zero_iff_ae_notMem.mp hzero] with z hz hzneg
    have hz1 : -1 ≤ z := by exact_mod_cast le_of_not_gt hz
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

private theorem pi_sum_prob (n : ℕ) (z : ℤ) :
    (Measure.pi fun _ : Fin n => ν).real {ω | ∑ i, ω i = z} = intWalkProb ν n z := by
  rw [intWalkProb, measureReal_def, measureReal_def, ← map_sum_pi_eq_intWalk ν n,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  rfl

/-- Berger, Theorem 2.4(i) (`2.10`). -/
theorem berger_theorem24_local_proof (hν : HXLoc ν L) (ha : IsNorming ν a) (x : ℕ → ℤ)
    (hx : Tendsto (fun n => (x n : ℝ) / a n) atTop atTop) :
    Asymptotic atTop (fun n => intWalkProb ν n (⌊b ν a n⌋ + x n))
      (fun n => n * L (x n) / (x n : ℝ)^2) := by
  have hlocal : Tendsto (fun k : ℕ => ν.real {z : ℤ | z = (k : ℤ)} /
      (L k / (k : ℝ) ^ 2)) atTop (𝓝 1) := by
    simpa only [Asymptotic, Set.ofPred_eq_eq_singleton] using hν.localMass
  have hs := hν.slow
  have hi := indexOne_of_HX
    (⟨hν.skipFree, hν.integrable, hν.centered, hs,
      nonstrictTail_div_local_tendsto_one ν hs.pos hs.measurable hs.variation hlocal⟩ : HX ν L)
  have hat := hi.tendsto_scale_atTop ha
  have hxt : Tendsto (fun n => (x n : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro R
    filter_upwards [hat.eventually_ge_atTop (max 1 R), hx.eventually_ge_atTop 1] with n han hxn
    have han0 : 0 < a n := zero_lt_one.trans_le ((le_max_left 1 R).trans han)
    exact (le_max_right 1 R).trans (han.trans (by simpa using (le_div_iff₀ han0).mp hxn))
  have hnat : Tendsto (fun n => (x n).toNat) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [hxt.eventually_ge_atTop (k : ℝ)] with n hn
    have h : (k : ℤ) ≤ x n := by exact_mod_cast hn
    omega
  have hmodel : Tendsto (fun n => ν.real {x n} / (L (x n) / (x n : ℝ) ^ 2)) atTop (𝓝 1) := by
    apply (hν.localMass.comp hnat).congr'
    filter_upwards [hxt.eventually_ge_atTop 0] with n hn
    change ν.real {((x n).toNat : ℤ)} / (L (x n).toNat / ((x n).toNat : ℝ) ^ 2) = _
    have hz : (0 : ℤ) ≤ x n := by exact_mod_cast hn
    have hcast : ((x n).toNat : ℝ) = (x n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz
    rw [hcast, Int.toNat_of_nonneg hz]
  have hwalk : Tendsto (fun n => intWalkProb ν n (⌊b ν a n⌋ + x n) /
      ((n : ℝ) * ν.real {x n})) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨N, R, h⟩ := hi.pi_sum_local_limit hs.pos hs.measurable hs.variation hlocal
      (BergerTheorem24.atom_neg_one_pos_of_mean_zero hi hν.centered) ha (ε / 2) (by positivity)
    filter_upwards [eventually_ge_atTop N, hat.eventually_gt_atTop 0,
      hx.eventually_ge_atTop R] with n hn han hxn
    have H := h n hn (x n) ((le_div_iff₀ han).mp hxn)
    rw [pi_sum_prob, add_comm (x n)] at H
    rw [Real.dist_eq]
    exact H.trans_lt (by linarith)
  unfold Asymptotic
  have hprod := hwalk.mul hmodel
  rw [mul_one] at hprod
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ), hxt.eventually_gt_atTop 0,
    hmodel.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn hxn hm
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hz0 : ν.real {x n} ≠ 0 := by
    intro hz
    rw [hz, zero_div] at hm
    exact (lt_irrefl _ hm)
  change (intWalkProb ν n (⌊b ν a n⌋ + x n) / ((n : ℝ) * ν.real {x n})) *
    (ν.real {x n} / (L (x n) / (x n : ℝ) ^ 2)) =
    intWalkProb ν n (⌊b ν a n⌋ + x n) / (n * L (x n) / (x n : ℝ)^2)
  field_simp [hn0, hz0, hxn.ne', (hs.pos _ hxn).ne']

private def strictUpperTail (ν : Measure ℤ) (x : ℝ) : ℝ :=
  ν.real {z : ℤ | x < (z : ℝ)}

local notation "T" => strictUpperTail ν

private theorem strictUpperTail_antitone : Antitone T :=
  fun _ _ h => measureReal_mono (fun _ hz => lt_of_le_of_lt h hz) (measure_ne_top ν _)

private theorem atom_upper_on_ray (hν : HX ν L) (hi : IsIndexOneStepLaw ν)
    (hlocal : ∃ C > 0, ∀ k : ℕ, 0 < k → ν.real {(k : ℤ)} ≤ C * L k / (k : ℝ)^2)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ B R : ℝ, 0 < B ∧ 0 < R ∧ ∀ x : ℝ, R ≤ x → ∀ w : ℤ, δ * x < (w : ℝ) →
      ν.real {w} ≤ B * (T x / x) := by
  obtain ⟨C, hC, hCbound⟩ := hlocal
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1
    ((strict_tail_asymptotic hν).eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)))
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1
    ((hi.tail δ hδ).eventually (Iio_mem_nhds (show δ ^ (-1 : ℝ) < 2 / δ by
      rw [Real.rpow_neg_one, ← one_div]
      exact div_lt_div_of_pos_right (by norm_num : (1 : ℝ) < 2) hδ)))
  let R := max 1 (max (R₀ / δ) R₁)
  refine ⟨4 * C / δ ^ 2, R, by positivity, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro x hx w hw
  have hx0 : 0 < x := zero_lt_one.trans_le ((le_max_left _ _).trans hx)
  have hw0 : 0 < (w : ℝ) := (mul_pos hδ hx0).trans hw
  have hwNat : 0 < w.toNat := by
    have : 0 < w := by exact_mod_cast hw0
    omega
  have hwCast : (w.toNat : ℤ) = w := Int.toNat_of_nonneg (by exact_mod_cast hw0.le)
  have hwCastR : (w.toNat : ℝ) = (w : ℝ) := by exact_mod_cast hwCast
  have hwR : R₀ ≤ (w : ℝ) := by
    have hh := (le_max_left (R₀ / δ) R₁).trans ((le_max_right (1 : ℝ) _).trans hx)
    have hh' := (div_le_iff₀ hδ).1 hh
    exact hh'.trans (by simpa only [mul_comm x δ] using hw.le)
  have hmodel : L w / (w : ℝ) ≤ 2 * T (w : ℝ) := by
    have hwL := div_pos (hν.slow.pos _ hw0) hw0
    have hh := (lt_div_iff₀ hwL).1 (hR₀ w hwR)
    change 1 / 2 * (L w / (w : ℝ)) < T (w : ℝ) at hh
    linarith
  have hδtail : T (δ * x) ≤ 2 / δ * T x :=
    (div_le_iff₀ (hi.tail_pos x)).1 (hR₁ x
      ((le_max_right (R₀ / δ) R₁).trans ((le_max_right (1 : ℝ) _).trans hx))).le
  have hstep := hCbound w.toNat hwNat
  rw [hwCast, hwCastR] at hstep
  calc
    _ ≤ C * L w / (w : ℝ) ^ 2 := hstep
    _ = C * (L w / (w : ℝ)) / (w : ℝ) := by ring
    _ ≤ C * (2 * T (w : ℝ)) / (w : ℝ) := by gcongr
    _ ≤ C * (2 * (2 / δ * T x)) / (δ * x) := by
      have hh := (strictUpperTail_antitone (ν := ν) hw.le).trans hδtail
      have ht : 0 < T x := hi.tail_pos x
      gcongr
    _ = _ := by ring

private theorem sum_with_large_step_le (hminus : 0 < ν.real {-1})
    {n : ℕ} (hn : 0 < n) (z : ℤ) (y D : ℝ) (hD : 0 ≤ D)
    (hatom : ∀ w : ℤ, y < (w : ℝ) → ν.real {w} ≤ D) :
    (Measure.pi fun _ : Fin n => ν).real
      {ω | ∑ i, ω i = z ∧ ∃ i, y < (ω i : ℝ)} ≤ (n : ℝ) * D := by
  cases n with
  | zero => omega
  | succ m =>
    have H := measureReal_pi_sum_exists_mem_le ν m z {w : ℤ | y < (w : ℝ)}
      (D / ν.real {-1}) (-1) (div_nonneg hD hminus.le) (by
        intro w hw
        rw [div_mul_cancel₀ _ hminus.ne']
        exact hatom w hw)
    rw [mul_assoc, div_mul_cancel₀ _ hminus.ne'] at H
    simpa only [Nat.cast_succ, Set.mem_ofPred_eq] using H

private theorem truncated_probability_le {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 0 < n)
    {x : ℝ} (hx : 0 < x) (hi : IsIndexOneStepLaw ν) :
    Real.exp (x / 4 / (x / 32)) *
       (1 + c * (x / 4) / ((n : ℝ) * (x / 32) * T (x / 32))) ^
         (-(x / 4 / (2 * (x / 32)))) ≤
       Real.exp 8 * (((n : ℝ) * T (x / 32)) / (8 * c)) ^ 4 := by
  let q := (n : ℝ) * T (x / 32)
  have hq : 0 < q := mul_pos (Nat.cast_pos.mpr hn) (hi.tail_pos _)
  let r := 8 * c / q
  have hr : 0 < r := by dsimp [r]; positivity
  have hrpow := Real.rpow_le_rpow_of_nonpos hr (show r ≤ 1 + r by linarith)
    (by norm_num : (-4 : ℝ) ≤ 0)
  have hreq : r ^ (-4 : ℝ) = (q / (8 * c)) ^ 4 := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le,
      Real.rpow_natCast, ← inv_pow r 4]
    congr 1
    dsimp [r]
    field_simp [hc.ne', hq.ne']
  have he : x / 4 / (x / 32) = 8 := by field_simp; norm_num
  have hp : -(x / 4 / (2 * (x / 32))) = -4 := by field_simp; norm_num
  have hb : c * (x / 4) / ((n : ℝ) * (x / 32) * T (x / 32)) = r := by
    dsimp [r, q]
    field_simp
    ring
  rw [he, hp, hb, ← hreq]
  exact mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le

-- This uses the two-block argument from BGW.StableTrees.IndexOne.SmallMaximum.
private theorem small_max_le {n : ℕ} (hn : 2 ≤ n) {x : ℤ} (hx : (2 : ℝ) ≤ x)
    {c K : ℝ} (hc : 0 < c) (hi : IsIndexOneStepLaw ν)
    (hK : K * a n ≤ (x : ℝ) / 4) (ha : a n ≤ (x : ℝ) / 32) {B : ℝ}
    (hconc : ∀ j : ℕ, n ≤ 3 * j → ∀ z : ℤ, intWalkProb ν j z ≤ B)
    (hfuk : ∀ j : ℕ, j ≤ n → ∀ z y : ℝ, K * a n ≤ z → a n ≤ y → y ≤ z →
      (Measure.pi fun _ : Fin j => ν).real
        {ω | z ≤ (∑ i, (ω i : ℝ)) - (j : ℝ) * truncMean ν (a n) ∧
          ∀ i, (ω i : ℝ) ≤ y} ≤
        Real.exp (z / y) * (1 + c * z / ((n : ℝ) * y * T y)) ^ (-(z / (2 * y))))
    (hB : 0 ≤ B) :
    (Measure.pi fun _ : Fin n => ν).real
      {ω | ∑ i, ω i = ⌊b ν a n⌋ + x ∧ ∀ i, (ω i : ℝ) ≤ (x : ℝ) / 32} ≤
      2 * B * (Real.exp 8 * (((n : ℝ) * T ((x : ℝ) / 32)) / (8 * c)) ^ 4) := by
  have htotal : 2 * ((x : ℝ) / 4) ≤
      ((⌊b ν a n⌋ + x : ℤ) : ℝ) - n * truncMean ν (a n) := by
    have hh := Int.lt_floor_add_one (b ν a n)
    push_cast
    unfold b truncCentering at hh ⊢
    linarith
  have H := measureReal_pi_sum_eq_and_forall_le_le_two_mul_of_add_eq ν
    (p := n / 2) (q := n - n / 2) (by omega) (⌊b ν a n⌋ + x)
    (truncMean ν (a n)) ((x : ℝ) / 4) ((x : ℝ) / 32) B _ htotal
    (by
      intro j hj z
      rw [pi_sum_prob]
      rcases hj with rfl | rfl <;> exact hconc _ (by omega) z)
    (by
      intro j hj
      have hjn : j ≤ n := by rcases hj with rfl | rfl <;> omega
      exact hfuk j hjn _ _ hK ha (by linarith))
  exact H.trans (mul_le_mul_of_nonneg_left (truncated_probability_le hc (by omega)
    (by linarith) hi) (by positivity))

private theorem scaled_tail_cubic_bound (hi : IsIndexOneStepLaw ν)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hpot : ∀ u v : ℝ, R ≤ u → u ≤ v →
      (v * T v) / (u * T u) ≤ C * (v / u) ^ (1 / 2 : ℝ))
    {u x : ℝ} (hu : R ≤ u) (hux : u ≤ x) {n : ℕ}
    (hscale : (n : ℝ) * T u ≤ 2) :
    ((n : ℝ) * T x) ^ 3 * (x / u) ≤ (2 * C) ^ 3 := by
  have hu0 := hR.trans_le hu
  have hx0 := hu0.trans_le hux
  let s := Real.sqrt (x / u)
  have hs : s ^ 2 = x / u := Real.sq_sqrt (by positivity)
  have hs1 : 1 ≤ s := Real.le_sqrt_of_sq_le (by simpa using (one_le_div₀ hu0).2 hux)
  have hTu : 0 < T u := hi.tail_pos u
  have hTx : 0 < T x := hi.tail_pos x
  have hcomp : x * T x ≤ C * s * (u * T u) :=
    (div_le_iff₀ (mul_pos hu0 hTu)).1 (by
      simpa only [s, Real.sqrt_eq_rpow] using hpot u x hu hux)
  have hprod : (n : ℝ) * T x * s ≤ 2 * C := by
    have h := mul_le_mul_of_nonneg_left hcomp (Nat.cast_nonneg n)
    have h' := mul_le_mul_of_nonneg_right hscale (show 0 ≤ C * s * u by positivity)
    have ht : (n : ℝ) * (x * T x) ≤ 2 * C * (u * s) := by nlinarith only [h, h']
    have heq : x = u * s ^ 2 := by rw [hs]; field_simp
    have ht' : (n : ℝ) * ((u * s ^ 2) * T x) ≤ 2 * C * (u * s) := by
      rwa [← heq]
    apply (le_of_mul_le_mul_right _ (mul_pos hu0 (zero_lt_one.trans_le hs1)))
    nlinarith only [ht']
  have hpow := pow_le_pow_left₀ (by positivity) hprod 3
  have hsqcube : s ^ 2 ≤ s ^ 3 := by
    have H := mul_le_mul_of_nonneg_left hs1 (sq_nonneg s)
    simpa only [mul_one, ← pow_succ] using H
  calc
    _ = ((n : ℝ) * T x) ^ 3 * s ^ 2 := by rw [hs]
    _ ≤ ((n : ℝ) * T x) ^ 3 * s ^ 3 :=
      mul_le_mul_of_nonneg_left hsqcube (by positivity)
    _ = ((n : ℝ) * T x * s) ^ 3 := by ring
    _ ≤ _ := hpow

private theorem finite_lengths_bound (hν : HX ν L) (hi : IsIndexOneStepLaw ν)
    (hlocal : ∃ C > 0, ∀ k : ℕ, 0 < k → ν.real {(k : ℤ)} ≤ C * L k / (k : ℝ)^2)
    (N : ℕ) :
    ∃ B > 0, ∀ (n : ℕ) (x : ℤ), 0 < n → n < N → 0 < x →
      intWalkProb ν n (⌊b ν a n⌋ + x) ≤ B * (n * T x / (x : ℝ)) := by
  let δ : ℝ := 1 / (4 * ((N : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨B, R, hB, hR, hbig⟩ := atom_upper_on_ray hν hi hlocal hδ
  -- Above twice the largest finite centering, the sum forces a large step.
  let M := ∑ j ∈ Finset.range N, |((⌊b ν a j⌋ : ℤ) : ℝ)|
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  let X := max R (2 * M)
  have hX : 0 < X := hR.trans_le (le_max_left _ _)
  have hTX : 0 < T X := hi.tail_pos X
  refine ⟨max B (X / T X), hB.trans_le (le_max_left _ _), ?_⟩
  intro n x hn hnN hx
  have hx0 : 0 < (x : ℝ) := by exact_mod_cast hx
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases hxX : X ≤ (x : ℝ)
  · have hm : |((⌊b ν a n⌋ : ℤ) : ℝ)| ≤ M :=
      Finset.single_le_sum (f := fun j => |((⌊b ν a j⌋ : ℤ) : ℝ)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hnN)
    have hfloor : -M ≤ ((⌊b ν a n⌋ : ℤ) : ℝ) := (neg_le_neg hm).trans (neg_abs_le _)
    have hsum : (n : ℝ) * δ * (x : ℝ) ≤ (x : ℝ) / 4 := by
      have hN : (n : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ N + 1)
      have hh := (div_le_iff₀ (show 0 < 4 * ((N : ℝ) + 1) by positivity)).2
        (show (n : ℝ) ≤ 1 / 4 * (4 * ((N : ℝ) + 1)) by linarith)
      have hs := mul_le_mul_of_nonneg_right hh hx0.le
      simpa only [δ, mul_one_div, div_mul_eq_mul_div, mul_comm (1 / 4 : ℝ), mul_one_div] using hs
    have hset : {ω : Fin n → ℤ | ∑ i, ω i = ⌊b ν a n⌋ + x} ⊆
        {ω | ∑ i, ω i = ⌊b ν a n⌋ + x ∧ ∃ i, δ * (x : ℝ) < (ω i : ℝ)} := by
      intro ω hω
      refine ⟨hω, ?_⟩
      by_contra hnone
      push Not at hnone
      have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hnone i)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
      have hcast := congrArg (fun z : ℤ => (z : ℝ)) hω
      push_cast at hcast
      have hXM : 2 * M ≤ (x : ℝ) := (le_max_right R _).trans hxX
      linarith only [hh, hcast, hXM, hfloor, hsum, hx0]
    rw [← pi_sum_prob]
    refine (measureReal_mono hset (measure_ne_top _ _)).trans ?_
    have h := sum_with_large_step_le (BergerTheorem24.atom_neg_one_pos_of_mean_zero hi hν.centered)
      hn (⌊b ν a n⌋ + x) (δ * (x : ℝ)) (B * (T x / (x : ℝ))) (by have : 0 < T x := hi.tail_pos x; positivity)
      (hbig x ((le_max_left _ _).trans hxX))
    refine h.trans ?_
    calc
      _ = B * (n * T x / (x : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left B (X / T X))
        (div_nonneg (mul_nonneg (Nat.cast_nonneg n) (hi.tail_pos x).le) hx0.le)
  · have htail := strictUpperTail_antitone (ν := ν) (le_of_not_ge hxX)
    have hratio : T X / X ≤ (n : ℝ) * T x / (x : ℝ) := by
      have hprod : T X ≤ (n : ℝ) * T x := by
        calc
          _ ≤ 1 * T x := by simpa using htail
          _ ≤ _ := mul_le_mul_of_nonneg_right hn1 (hi.tail_pos x).le
      exact (div_le_div_of_nonneg_right hprod hX.le).trans
        (div_le_div_of_nonneg_left (by have : 0 < T x := hi.tail_pos x; positivity) hx0 (le_of_not_ge hxX))
    calc
      _ ≤ 1 := measureReal_le_one
      _ = (X / T X) * (T X / X) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hratio (div_nonneg hX.le hTX.le) |>.trans
        (mul_le_mul_of_nonneg_right (le_max_right B (X / T X))
          (div_nonneg (mul_nonneg (Nat.cast_nonneg n) (hi.tail_pos x).le) hx0.le))

private theorem strict_model_upper (hν : HX ν L) :
    ∃ C > 0, ∀ x : ℤ, 0 < x → T x / (x : ℝ) ≤ C * (L x / (x : ℝ)^2) := by
  have ht := (strict_tail_asymptotic hν).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)
  obtain ⟨C, hC⟩ := ht.bddAbove_range
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro x hx
  have hx0 : 0 < (x : ℝ) := by exact_mod_cast hx
  have hx' : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx.le
  have hcast : (x.toNat : ℝ) = (x : ℝ) := by exact_mod_cast hx'
  have H := hC (mem_range_self x.toNat)
  change T (x.toNat : ℝ) / (L x.toNat / (x.toNat : ℝ)) ≤ C at H
  rw [hcast] at H
  have H' := (div_le_iff₀ (div_pos (hν.slow.pos _ hx0) hx0)).1
    (H.trans (le_max_left C 1))
  calc
    _ ≤ (max C 1 * (L x / (x : ℝ))) / (x : ℝ) :=
      div_le_div_of_nonneg_right H' hx0.le
    _ = _ := by ring

set_option maxHeartbeats 1500000 in
/-- Berger, Theorem 2.4(i) (`2.9`). -/
theorem berger_theorem24_upper_proof (hν : HX ν L) (ha : IsNorming ν a)
    (hlocal : ∃ C > 0, ∀ k : ℕ, 0 < k → ν.real {(k : ℤ)} ≤ C * L k / (k : ℝ)^2) :
    ∃ C > 0, ∀ (n : ℕ) (x : ℤ), 0 < n → 0 < x → a n ≤ (x : ℝ) →
      intWalkProb ν n (⌊b ν a n⌋ + x) ≤ C * n * L x / (x : ℝ)^2 := by
  have hi := indexOne_of_HX hν
  have hminus := BergerTheorem24.atom_neg_one_pos_of_mean_zero hi hν.centered
  obtain ⟨B, hB, N₁, hconc⟩ := BergerTheorem24.concentration hi hminus ha
  obtain ⟨c, hc, K, hK, N₂, hfuk⟩ := hi.fukNagaev ha
  obtain ⟨P, R₀, hP, hR₀, hpot⟩ := hi.scaledTail_potter_bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨J, R₁, hJ, hR₁, hbig⟩ := atom_upper_on_ray hν hi hlocal
    (show (0 : ℝ) < 1 / 32 by norm_num)
  have ht := hi.tail (1 / 32) (by norm_num)
  norm_num [Real.rpow_neg_one] at ht
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1
    (ht.eventually (Iio_mem_nhds (show (32 : ℝ) < 64 by norm_num)))
  let R := max 32 (4 * K)
  have hR32 : 32 ≤ R := le_max_left _ _
  have hRK : 4 * K ≤ R := le_max_right _ _
  have hR : 0 < R := by linarith
  have htail := hi.tendsto_rescaled_strictTail ha one_pos
  norm_num at htail
  obtain ⟨N, hN⟩ := eventually_atTop.1 (show ∀ᶠ n in atTop,
      N₁ ≤ n ∧ N₂ ≤ n ∧ 2 ≤ n ∧ max 1 (max R₀ (max R₁ R₂)) ≤ a n ∧
      (n : ℝ) * T (a n) ≤ 2 ∧ 1 / (2 * R) ≤ (n : ℝ) * T (R * a n) by
    have H := hi.tendsto_rescaled_strictTail ha hR
    have hh : 1 / (2 * R) < 1 / R := by
      have := one_div_pos.mpr hR
      rw [show 1 / (2 * R) = (1 / R) / 2 by ring]
      linarith
    filter_upwards [eventually_ge_atTop N₁, eventually_ge_atTop N₂,
      eventually_ge_atTop (2 : ℕ), (hi.tendsto_scale_atTop ha).eventually_ge_atTop _,
      htail.eventually (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
      H.eventually (Ioi_mem_nhds hh)] with n hn₁ hn₂ hn han ht hrt
    exact ⟨hn₁, hn₂, hn, han, ht.le, hrt.le⟩)
  obtain ⟨F, hF, hfinite⟩ := finite_lengths_bound (a := a) hν hi hlocal N
  obtain ⟨M, hM, hmodel⟩ := strict_model_upper hν
  let D := Real.exp 8 * (64 / (8 * c)) ^ 4
  have hD : 0 < D := by dsimp [D]; positivity
  let U := F + 2 * R ^ 2 * B + (J + 2 * B * D * (2 * P) ^ 3)
  have hU : 0 < U := by dsimp [U]; positivity
  refine ⟨U * M, mul_pos hU hM, ?_⟩
  intro n x hn hx hax
  have hx0 : 0 < (x : ℝ) := by exact_mod_cast hx
  have hTx : 0 < T x := hi.tail_pos x
  have hQ : 0 ≤ (n : ℝ) * T x / (x : ℝ) := by positivity
  suffices H : intWalkProb ν n (⌊b ν a n⌋ + x) ≤ U * (n * T x / (x : ℝ)) by
    calc
      _ ≤ U * ((n : ℝ) * T x / (x : ℝ)) := H
      _ = U * n * (T x / (x : ℝ)) := by ring
      _ ≤ U * n * (M * (L x / (x : ℝ)^2)) :=
        mul_le_mul_of_nonneg_left (hmodel x hx) (by positivity)
      _ = _ := by ring
  by_cases hnN : N ≤ n
  · obtain ⟨hn₁, hn₂, hn2, haR, hscale, hcentral⟩ := hN n hnN
    have ha1 : 1 ≤ a n := (le_max_left _ _).trans haR
    have ha0 : 0 < a n := zero_lt_one.trans_le ha1
    -- At bounded multiples of the norming scale, concentration suffices.
    by_cases hnear : (x : ℝ) ≤ R * a n
    · have htail' : 1 / (2 * R) ≤ (n : ℝ) * T x :=
        hcentral.trans (mul_le_mul_of_nonneg_left (strictUpperTail_antitone (ν := ν) hnear)
          (Nat.cast_nonneg n))
      have hprod : (x : ℝ) ≤ 2 * R ^ 2 * (n * T x) * a n := by
        have hh := (div_le_iff₀ (by positivity : 0 < 2 * R)).1 htail'
        have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ R * a n by positivity)
        nlinarith only [hh', hnear]
      have hbound : B / a n ≤ (2 * R ^ 2 * B) * (n * T x / (x : ℝ)) := by
        field_simp [ha0.ne', hx0.ne']
        nlinarith only [hprod]
      exact (hconc n hn₁ n (by omega) _).trans (hbound.trans
        (mul_le_mul_of_nonneg_right (by
          have : 0 ≤ J + 2 * B * D * (2 * P) ^ 3 := by positivity
          dsimp only [U]
          linarith) hQ))
    · have hxR : R * a n ≤ (x : ℝ) := le_of_not_ge hnear
      have hx2 : (2 : ℝ) ≤ x := by
        have H := mul_le_mul_of_nonneg_right hR32 ha0.le
        linarith only [H, hxR, ha1]
      have haR₀ : R₀ ≤ a n := (le_max_left _ _).trans ((le_max_right _ _).trans haR)
      have hxR₁ : R₁ ≤ (x : ℝ) :=
        (le_max_left R₁ R₂).trans ((le_max_right R₀ _).trans ((le_max_right (1 : ℝ) _).trans (haR.trans hax)))
      have hxR₂ : R₂ ≤ (x : ℝ) :=
        (le_max_right R₁ R₂).trans ((le_max_right R₀ _).trans ((le_max_right (1 : ℝ) _).trans (haR.trans hax)))
      have hs := small_max_le hn2 hx2 hc hi
        (by have := mul_le_mul_of_nonneg_right hRK ha0.le; linarith only [this, hxR])
        (by have := mul_le_mul_of_nonneg_right hR32 ha0.le; linarith only [this, hxR])
        (hconc n hn₁) (hfuk n hn₂) (div_nonneg hB.le ha0.le)
      have htailY : T ((x : ℝ) / 32) ≤ 64 * T x := by
        have H := (div_le_iff₀ (hi.tail_pos x)).1 (hR₂ x hxR₂).le
        change T ((1 / 32 : ℝ) * x) ≤ _ at H
        rwa [show (1 / 32 : ℝ) * x = (x : ℝ) / 32 by ring] at H
      have hf : Real.exp 8 * (((n : ℝ) * T ((x : ℝ) / 32)) / (8 * c)) ^ 4 ≤
          D * ((n : ℝ) * T x) ^ 4 := by
        calc
          _ ≤ Real.exp 8 * (((n : ℝ) * (64 * T x)) / (8 * c)) ^ 4 := by
            have hTy : 0 < T ((x : ℝ) / 32) := hi.tail_pos _
            gcongr
          _ = _ := by dsimp only [D]; ring
      have hpow := scaled_tail_cubic_bound hi hP hR₀
        (fun u v hu hv => (hpot u v hu hv).2) haR₀ hax hscale
      have hf' : ((n : ℝ) * T x) ^ 4 / a n ≤ (2 * P) ^ 3 * (n * T x / (x : ℝ)) := by
        calc
          _ = (((n : ℝ) * T x) ^ 3 * ((x : ℝ) / a n)) * (n * T x / (x : ℝ)) := by
            field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right hpow hQ
      have hsmall : (Measure.pi fun _ : Fin n => ν).real
          {ω | ∑ i, ω i = ⌊b ν a n⌋ + x ∧ ∀ i, (ω i : ℝ) ≤ (x : ℝ) / 32} ≤
          (2 * B * D * (2 * P) ^ 3) * (n * T x / (x : ℝ)) := by
        refine hs.trans ((mul_le_mul_of_nonneg_left hf (by positivity)).trans ?_)
        have H := mul_le_mul_of_nonneg_left hf' (show 0 ≤ 2 * B * D by positivity)
        convert H using 1 <;> ring
      have hlarge := sum_with_large_step_le hminus hn (⌊b ν a n⌋ + x) ((x : ℝ) / 32)
        (J * (T x / (x : ℝ))) (by have : 0 < T x := hi.tail_pos x; positivity) (by
          intro w hw
          apply hbig x hxR₁ w
          simpa only [show (1 / 32 : ℝ) * x = (x : ℝ) / 32 by ring] using hw)
      let E : Set (Fin n → ℤ) := {ω | ∑ i, ω i = ⌊b ν a n⌋ + x}
      let A : Set (Fin n → ℤ) := {ω | ω ∈ E ∧ ∀ i, (ω i : ℝ) ≤ (x : ℝ) / 32}
      let G : Set (Fin n → ℤ) := {ω | ω ∈ E ∧ ∃ i, (x : ℝ) / 32 < (ω i : ℝ)}
      have hsplit : E ⊆ A ∪ G := by
        intro ω hω
        by_cases H : ∀ i, (ω i : ℝ) ≤ (x : ℝ) / 32
        · exact Or.inl ⟨hω, H⟩
        · push Not at H
          exact Or.inr ⟨hω, H⟩
      rw [← pi_sum_prob]
      change (Measure.pi fun _ : Fin n => ν).real E ≤ _
      refine (measureReal_mono hsplit (measure_ne_top _ _)).trans ((measureReal_union_le A G).trans ?_)
      calc
        _ ≤ _ + (n : ℝ) * (J * (T x / (x : ℝ))) := add_le_add hsmall hlarge
        _ = (J + 2 * B * D * (2 * P) ^ 3) * (n * T x / (x : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [U]; linarith [show 0 ≤ 2 * R ^ 2 * B by positivity,
          show 0 ≤ J + 2 * B * D * (2 * P) ^ 3 by positivity]) hQ
  · exact (hfinite n x hn (lt_of_not_ge hnN) hx).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [U]; linarith [show 0 ≤ 2 * R ^ 2 * B by positivity,
          show 0 ≤ J + 2 * B * D * (2 * P) ^ 3 by positivity]) hQ)

end CriticalCauchyCondensation

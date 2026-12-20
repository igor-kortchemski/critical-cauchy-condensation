module

public import CriticalCauchyCondensation.Defs
import CriticalCauchyCondensation.Proofs.CauchyFunctionalLimit
public import CriticalCauchyCondensation.Proofs.BergerLemma43
public import CriticalCauchyCondensation.Proofs.BergerLemma73
public import BGW.Analysis.RegularVariation.GeneratingTauberian
public import BGW.Analysis.RegularVariation.GeneratingTauberianSeriesAux
public import BGW.StableTrees.Attraction.TailTransfer
public import BGW.StableTrees.IndexOne.MeanderTV

/-!
# Proof of equation (7.23) of Berger (arXiv:1706.07924)

The corresponding statement in `CriticalCauchyCondensation.Statements` is proved by
the theorem of this module.
-/

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Asymptotics Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccBergerEq723ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccBergerEq723GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccBergerEq723MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}

variable [IsProbabilityMeasure ν]

namespace BergerEq723

/-- A geometric majorant for at-most-linear coefficients; adapted from BGW's
`GeneratingTauberianSeriesAux`. -/
private theorem summable_linear_mul_pow {d : ℕ → ℝ} {C s : ℝ}
    (hd : ∀ n, ‖d n‖ ≤ C * ((n : ℝ) + 1)) (hs : ‖s‖ < 1) :
    Summable (fun n : ℕ => d n * s ^ n) := by
  have hpow : Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖s‖ ^ n) := by
    simpa only [add_mul, one_mul] using
      (hasSum_coe_mul_geometric_of_norm_lt_one (r := ‖s‖) (by simpa)).summable.add
        (summable_geometric_of_norm_lt_one (by simpa : ‖(‖s‖ : ℝ)‖ < 1))
  refine Summable.of_norm_bounded (hpow.mul_left C) fun n => ?_
  rw [norm_mul, norm_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hd n) (pow_nonneg (norm_nonneg s) _)

/-- Abel summation for coefficients with linearly bounded partial sums; adapted from BGW's
`GeneratingTauberianSeriesAux`. -/
private theorem series_eq_mul_partialSums {d : ℕ → ℝ} {C s : ℝ}
    (hU : ∀ n, ‖∑ k ∈ Finset.range (n + 1), d k‖ ≤ C * ((n : ℝ) + 1))
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    (∑' n, d n * s ^ n) = (1 - s) * ∑' n, (∑ k ∈ Finset.range (n + 1), d k) * s ^ n := by
  let U (n : ℕ) := ∑ k ∈ Finset.range n, d k
  have hnorm : ‖s‖ < 1 := by simpa [Real.norm_of_nonneg hs.1.le] using hs.2
  have hsum : Summable (fun n : ℕ => U (n + 1) * s ^ n) :=
    summable_linear_mul_pow hU hnorm
  have hprev : Summable (fun n : ℕ => U n * s ^ n) := by
    apply (summable_nat_add_iff 1).mp
    simpa [pow_succ, mul_assoc] using hsum.mul_right s
  have hprevEq : (∑' n : ℕ, U n * s ^ n) = (∑' n : ℕ, U (n + 1) * s ^ n) * s := by
    rw [hprev.tsum_eq_zero_add]
    simp [U, pow_succ, ← mul_assoc, tsum_mul_right]
  have hd (n : ℕ) : d n = U (n + 1) - U n := by simp [U, Finset.sum_range_succ]
  calc
    _ = ∑' n : ℕ, (U (n + 1) * s ^ n - U n * s ^ n) := by
      apply tsum_congr
      intro n
      rw [hd n, sub_mul]
    _ = _ := by
      change _ = (1 - s) * ∑' n : ℕ, U (n + 1) * s ^ n
      rw [hsum.tsum_sub hprev, hprevEq]
      ring

/-- Stolz's ratio criterion with strictly increasing eventual denominators; adapted from
`CriticalCauchyCondensation.Proofs.BergerLemma73.Summation`. -/
private theorem ratio_of_increments {U V : ℕ → ℝ}
    (hV : Tendsto V atTop atTop)
    (h : Tendsto (fun k => (U (k + 1) - U k) / (V (k + 1) - V k)) atTop (𝓝 1))
    (hpos : ∀ᶠ k in atTop, V k < V (k + 1)) :
    Tendsto (fun k => U k / V k) atTop (𝓝 1) := by
  have bound (c : ℝ) (hc : c < 1) : ∀ᶠ k in atTop, c < U k / V k := by
    obtain ⟨d, hcd, hd⟩ := exists_between hc
    obtain ⟨K, hK⟩ := eventually_atTop.1 ((h.eventually_const_lt hd).and hpos)
    have hinc (k : ℕ) (hk : K ≤ k) :
        d * (V (k + 1) - V k) ≤ U (k + 1) - U k := by
      have hk' := ((lt_div_iff₀ (sub_pos.mpr (hK k hk).2)).1 (hK k hk).1).le
      linarith
    have H (k : ℕ) (hk : K ≤ k) : d * V k + (U K - d * V K) ≤ U k := by
      induction k, hk using Nat.le_induction with
      | base => linarith
      | succ k hk ih => linarith [hinc k hk]
    have hlim := (tendsto_const_nhds (x := d)).add
      ((tendsto_const_nhds (x := U K - d * V K)).div_atTop hV)
    rw [add_zero] at hlim
    filter_upwards [eventually_ge_atTop K, hV.eventually_gt_atTop 0,
      hlim.eventually_const_lt hcd] with k hk hv hh
    apply hh.trans_le
    convert (div_le_div_of_nonneg_right (H k hk) hv.le) using 1
    rw [add_div, mul_div_cancel_right₀ _ hv.ne']
  rw [tendsto_order]
  refine ⟨bound, ?_⟩
  intro c hc
  obtain ⟨d, hd, hdc⟩ := exists_between hc
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((h.eventually_lt_const hd).and hpos)
  have hinc (k : ℕ) (hk : K ≤ k) :
      U (k + 1) - U k ≤ d * (V (k + 1) - V k) :=
    ((div_lt_iff₀ (sub_pos.mpr (hK k hk).2)).1 (hK k hk).1).le
  have H (k : ℕ) (hk : K ≤ k) : U k ≤ d * V k + (U K - d * V K) := by
    induction k, hk using Nat.le_induction with
    | base => linarith
    | succ k hk ih => linarith [hinc k hk]
  have hlim := (tendsto_const_nhds (x := d)).add
    ((tendsto_const_nhds (x := U K - d * V K)).div_atTop hV)
  rw [add_zero] at hlim
  filter_upwards [eventually_ge_atTop K, hV.eventually_gt_atTop 0,
    hlim.eventually_lt_const hdc] with k hk hv hh
  refine lt_of_le_of_lt ?_ hh
  have hne := hv.ne'
  convert (div_le_div_of_nonneg_right (H k hk) hv.le) using 1
  rw [add_div, mul_div_cancel_right₀ _ hne]


/-- The explicit logarithmic ladder scale is the full logarithmic generating function. -/
private theorem log_cauchyLambda_series (ν : Measure ℤ) [IsProbabilityMeasure ν] (x : ℝ) :
    Real.log (cauchyLambda ν x) =
      ∑' n : ℕ, (sumTail ν n / (n : ℝ)) * generatingBase x ^ n := by
  let d (n : ℕ) := sumTail ν n / (n : ℝ)
  have hd (n : ℕ) : ‖d n‖ ≤ 1 * ((n : ℝ) + 1) := by
    have hnonneg : 0 ≤ d n := div_nonneg measureReal_nonneg (Nat.cast_nonneg _)
    rw [Real.norm_of_nonneg hnonneg]
    have hle : d n ≤ 1 := by
      by_cases hn : n = 0
      · simp [d, hn]
      · have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
        apply (div_le_iff₀ hnpos).2
        have hc : sumTail ν n ≤ 1 := measureReal_le_one
        simpa using hc.trans (show (1 : ℝ) ≤ n by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
    calc
      d n ≤ 1 := hle
      _ ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
      _ = 1 * ((n : ℝ) + 1) := by ring
  have hsum : Summable (fun n : ℕ => d n * generatingBase x ^ n) :=
    summable_linear_mul_pow hd (by simpa [Real.norm_of_nonneg (generatingBase_mem_Ico x).1]
      using (generatingBase_mem_Ico x).2)
  rw [cauchyLambda_eq, expLogSeries, Real.log_exp, hsum.tsum_eq_zero_add]
  simp [d, pow_succ']

/-- Separate the constant coefficient of a generating function. -/
private theorem full_series_eq_zero_add_shift {c : ℕ → ℝ} (hc0 : ∀ n, 0 ≤ c n)
    (hc1 : ∀ n, c n ≤ 1) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    (∑' n : ℕ, c n * s ^ n) = c 0 + s * ∑' n : ℕ, c (n + 1) * s ^ n := by
  apply WienerHopfTauberian.series_eq_zero_add_shift (C := 1)
  · intro n
    rw [Real.norm_of_nonneg (hc0 (n + 1))]
    exact (hc1 (n + 1)).trans (by
      have := Nat.cast_nonneg (α := ℝ) n
      linarith)
  · have hs0 : 0 ≤ s := hs.1
    rw [Real.norm_eq_abs, abs_of_nonneg hs0]
    exact hs.2

/-- The nonconstant part of a generating function, with the original powers retained. -/
private theorem full_series_sub_zero {c : ℕ → ℝ} (hc0 : ∀ n, 0 ≤ c n)
    (hc1 : ∀ n, c n ≤ 1) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    (∑' n : ℕ, c n * s ^ n) - c 0 = ∑' n : ℕ, c (n + 1) * s ^ (n + 1) := by
  rw [full_series_eq_zero_add_shift hc0 hc1 hs, add_sub_cancel_left, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [pow_succ']
  ring

/-- A positive slowly varying scale diverging to infinity has a slowly varying logarithm. -/
private theorem slowlyVarying_log {Λ : ℝ → ℝ} (hpos : ∀ x, 0 < Λ x)
    (hΛ : SlowlyVarying Λ) (htop : Tendsto Λ atTop atTop) :
    SlowlyVarying (fun x => Real.log (Λ x)) := by
  have hlogtop : Tendsto (fun x => Real.log (Λ x)) atTop atTop :=
    Real.tendsto_log_atTop.comp htop
  intro c hc
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp (hΛ c hc)
  rw [Real.log_one] at hlog
  have hdiff : Tendsto (fun x => Real.log (Λ (c * x)) - Real.log (Λ x)) atTop (𝓝 0) := by
    apply hlog.congr'
    filter_upwards [] with x
    simp only [Function.comp_apply]
    exact Real.log_div (hpos _).ne' (hpos _).ne'
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).add (hdiff.div_atTop hlogtop)
  rw [add_zero] at hlim
  apply hlim.congr'
  filter_upwards [hlogtop.eventually_gt_atTop 0] with x hx
  field_simp [hx.ne']
  ring

/-- The logarithmic ladder scale is measurable and nonnegative on the positive half-line. -/
private theorem log_cauchyLambda_measurable (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    Measurable (fun x => Real.log (cauchyLambda ν x)) :=
  (monotone_cauchyLambda ν).measurable.log

private theorem log_cauchyLambda_nonneg (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {x : ℝ} (_hx : 0 < x) : 0 ≤ Real.log (cauchyLambda ν x) := by
  apply Real.log_nonneg
  by_cases hx : x ≤ 1
  · rw [cauchyLambda_of_le_one ν hx]
  · have hx' : (1 : ℝ) ≤ x := le_of_not_ge hx
    calc
      1 = cauchyLambda ν 1 := (cauchyLambda_of_le_one ν le_rfl).symm
      _ ≤ cauchyLambda ν x := monotone_cauchyLambda ν hx'


/-- Properties of the logarithmic ladder scale used by both Abelian arguments. -/
private theorem cauchy_log_properties (hν : HX ν L) (ha : IsNorming ν a) :
    Measurable (fun x => Real.log (cauchyLambda ν x)) ∧
      (∀ x, 0 < x → 0 ≤ Real.log (cauchyLambda ν x)) ∧
      SlowlyVarying (fun x => Real.log (cauchyLambda ν x)) ∧
      Tendsto (fun x => Real.log (cauchyLambda ν x)) atTop atTop := by
  have hs := CauchyFunctionalLimit.indexOneStepLaw hν
  have hΛ := slowlyVarying_cauchyLambda hs hν.centered hν.slow.pos
    hν.slow.measurable hν.slow.variation hν.tail ha
  have hΛtop := tendsto_cauchyLambda_atTop hs hν.centered
  exact ⟨log_cauchyLambda_measurable ν, fun _ => log_cauchyLambda_nonneg ν,
    slowlyVarying_log (cauchyLambda_pos ν) hΛ hΛtop,
    Real.tendsto_log_atTop.comp hΛtop⟩

/-- The range form of a logarithmic partial sum agrees with the `Icc` form used in
Berger, Lemma 7.3. -/
private theorem sum_range_succ_div_natCast (c : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), c k / (k : ℝ)) =
      ∑ k ∈ Finset.Icc 1 n, c k / (k : ℝ) := by
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp

/-- Strict logarithmic partial sums and Berger's explicit scale are both asymptotic to the
logarithm of the explicit Cauchy ladder scale. -/
private theorem logarithmic_partial_sums (hν : HX ν L) (ha : IsNorming ν a) :
    Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.range (n + 1), (intWalk ν k).real (Ioi 0) / (k : ℝ)) /
        Real.log (cauchyLambda ν n)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (-Real.log (ellStar L |b ν a n|)) /
      Real.log (cauchyLambda ν n)) atTop (𝓝 1) := by
  let p (n : ℕ) := (intWalk ν n).real (Ioi 0)
  let q (n : ℕ) := sumTail ν n
  let S (n : ℕ) := ∑ k ∈ Finset.range (n + 1), p k / (k : ℝ)
  let T (n : ℕ) := ∑ k ∈ Finset.range (n + 1), q k / (k : ℝ)
  let Λ (x : ℝ) := Real.log (cauchyLambda ν x)
  let H (n : ℕ) := -Real.log (ellStar L |b ν a n|)
  have hs := CauchyFunctionalLimit.indexOneStepLaw hν
  obtain ⟨hp, hq, hlog⟩ := berger_lemma73_positive_proof hν ha
  have hlog' : Tendsto (fun n => S n / H n) atTop (𝓝 1) := by
    apply hlog.congr'
    filter_upwards [] with n
    dsimp [S, H, p]
    rw [sum_range_succ_div_natCast]
  have hlogSlow : SlowlyVarying Λ := (cauchy_log_properties hν ha).2.2.1
  have hreg : IsRegVaryAtTop
      (fun x : ℝ => ∑' n : ℕ, (q n / (n : ℝ)) * generatingBase x ^ n) 0 := by
    intro c hc
    have h := hlogSlow c hc
    simpa only [Λ, q, log_cauchyLambda_series, Real.rpow_zero] using h
  have hT : Tendsto (fun n => T n / Λ n) atTop (𝓝 1) := by
    have h := tendsto_sum_range_div_generating
      (a := fun n => q n / (n : ℝ))
      (fun n => div_nonneg measureReal_nonneg (Nat.cast_nonneg _)) hreg
    simpa only [T, Λ, q, add_zero, Real.Gamma_one, div_one, log_cauchyLambda_series] using h
  have hΛtop : Tendsto Λ atTop atTop := (cauchy_log_properties hν ha).2.2.2
  have hΛtopNat : Tendsto (fun n : ℕ => Λ n) atTop atTop :=
    hΛtop.comp tendsto_natCast_atTop_atTop
  have hTtop : Tendsto T atTop atTop :=
    (isEquivalent_of_tendsto_one hT).symm.tendsto_atTop hΛtopNat
  have hqpos : ∀ᶠ n : ℕ in atTop, 0 < q n := by
    filter_upwards [hq.eventually (Ioi_mem_nhds zero_lt_one)] with n hn
    by_contra hn0
    have : q n = 0 := le_antisymm (le_of_not_gt hn0) measureReal_nonneg
    change 0 < q n / (L |b ν a n| / ellStar L |b ν a n|) at hn
    rw [this, zero_div] at hn
    exact (lt_irrefl 0 hn)
  have hqN : ∀ᶠ n : ℕ in atTop, q n ≠ 0 := by
    filter_upwards [hqpos] with n hn
    exact hn.ne'
  have hpq : Tendsto (fun n => p n / q n) atTop (𝓝 1) := by
    have he := (isEquivalent_of_tendsto_one hp).trans (isEquivalent_of_tendsto_one hq).symm
    exact (isEquivalent_iff_tendsto_one hqN).1 he
  have hinc : Tendsto (fun k => (S (k + 1) - S k) / (T (k + 1) - T k)) atTop (𝓝 1) := by
    apply (hpq.comp (tendsto_add_atTop_nat 1)).congr'
    filter_upwards [] with k
    simp only [S, T, Finset.sum_range_succ, add_sub_cancel_left, Function.comp_apply]
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hTinc : ∀ᶠ k : ℕ in atTop, T k < T (k + 1) := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hqpos] with k hk
    rw [show T (k + 1) = T k + q (k + 1) / ((k + 1 : ℕ) : ℝ) by
      simp [T, Finset.sum_range_succ]]
    have hk' : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    exact lt_add_of_pos_right _ (div_pos hk hk')
  have hST : Tendsto (fun n => S n / T n) atTop (𝓝 1) :=
    ratio_of_increments hTtop hinc hTinc
  have hSΛ : Tendsto (fun n => S n / Λ n) atTop (𝓝 1) := by
    have hmul := hST.mul hT
    rw [mul_one] at hmul
    apply hmul.congr'
    filter_upwards [hTtop.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  have hHΛequiv : (fun n : ℕ => H n) ~[atTop] (fun n => Λ n) :=
    (isEquivalent_of_tendsto_one hlog').symm.trans (isEquivalent_of_tendsto_one hSΛ)
  have hΛN : ∀ᶠ n : ℕ in atTop, Λ n ≠ 0 := by
    filter_upwards [hΛtopNat.eventually_gt_atTop 0] with n hn
    exact hn.ne'
  have hHΛ : Tendsto (fun n => H n / Λ n) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hΛN).1 hHΛequiv
  exact ⟨by simpa only [S, Λ, p] using hSΛ, by simpa only [H, Λ] using hHΛ⟩


private theorem eventually_ne_zero_left_of_div_tendsto_one {ι : Type*} {l : Filter ι}
    {f g : ι → ℝ} (h : Tendsto (fun i => f i / g i) l (𝓝 1)) :
    ∀ᶠ i in l, f i ≠ 0 := by
  filter_upwards [h.eventually (Ioi_mem_nhds zero_lt_one)] with i hi
  intro hf
  simp [hf] at hi

private theorem eventually_ne_zero_right_of_div_tendsto_one {ι : Type*} {l : Filter ι}
    {f g : ι → ℝ} (h : Tendsto (fun i => f i / g i) l (𝓝 1)) :
    ∀ᶠ i in l, g i ≠ 0 := by
  filter_upwards [h.eventually (Ioi_mem_nhds zero_lt_one)] with i hi
  intro hg
  simp [hg] at hi

/-- Transfer a natural-index ratio to its real slowly varying extension with a floor. -/
private theorem rate_real_equiv {h : ℝ → ℝ} (hmeas : Measurable h)
    (hnn : ∀ x, 0 < x → 0 ≤ h x) (hslow : SlowlyVarying h) {r : ℕ → ℝ}
    (hr : Tendsto (fun n : ℕ => h n / r n) atTop (𝓝 1)) :
    (fun x : ℝ => h x) ~[atTop] (fun x => r ⌊x⌋₊) := by
  have hfloor : Tendsto (fun x : ℝ => h ⌊x⌋₊ / h x) atTop (𝓝 1) := by
    have h := Attraction.TailTransfer.slow_ratio_tendsto hmeas hnn hslow one_pos
      tendsto_id (tendsto_nat_floor_div_atTop (R := ℝ))
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [id_eq]
    rw [div_mul_cancel₀ _ hx.ne']
  have hcomp := hr.comp (tendsto_nat_floor_atTop : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop)
  exact (isEquivalent_of_tendsto_one hfloor).symm.trans (isEquivalent_of_tendsto_one hcomp)

/-- Linear partial-sum bound for probabilities divided by their index. -/
private theorem log_partialSum_bound {c : ℕ → ℝ} (hc0 : ∀ n, 0 ≤ c n)
    (hc1 : ∀ n, c n ≤ 1) (n : ℕ) :
    ‖∑ k ∈ Finset.range (n + 1), c k / (k : ℝ)‖ ≤ 1 * ((n : ℝ) + 1) := by
  have hnonneg : 0 ≤ ∑ k ∈ Finset.range (n + 1), c k / (k : ℝ) :=
    Finset.sum_nonneg fun k _ => div_nonneg (hc0 k) (Nat.cast_nonneg _)
  rw [Real.norm_of_nonneg hnonneg, one_mul]
  calc
    _ ≤ ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : k = 0
      · simp [hk]
      · have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
        apply (div_le_iff₀ hkpos).2
        simpa using (hc1 k).trans (show (1 : ℝ) ≤ k by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk)
    _ = (n : ℝ) + 1 := by simp

/-- Abelian form of the first power-series estimate, at the library's geometric base. -/
private theorem log_generating_equiv (hν : HX ν L) (ha : IsNorming ν a) :
    (fun x : ℝ => ∑' k : ℕ, ((intWalk ν k).real (Ioi 0) / (k : ℝ)) *
      generatingBase x ^ k) ~[atTop]
      (fun x => -Real.log (ellStar L |b ν a ⌊x⌋₊|)) := by
  let p (n : ℕ) := (intWalk ν n).real (Ioi 0)
  let S (n : ℕ) := ∑ k ∈ Finset.range (n + 1), p k / (k : ℝ)
  let Λ (x : ℝ) := Real.log (cauchyLambda ν x)
  let H (n : ℕ) := -Real.log (ellStar L |b ν a n|)
  obtain ⟨hS, hH⟩ := logarithmic_partial_sums hν ha
  have hprops := cauchy_log_properties hν ha
  have hAbel := tendsto_generating_div_mul_of_slowlyVarying hprops.1 hprops.2.1
    hprops.2.2.1 (by simpa only [S, Λ, p] using hS)
  have hΛtop : Tendsto Λ atTop atTop := hprops.2.2.2
  have hbase : Tendsto (fun x : ℝ =>
      (∑' k : ℕ, (p k / (k : ℝ)) * generatingBase x ^ k) / Λ x) atTop (𝓝 1) := by
    apply hAbel.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ), hΛtop.eventually_gt_atTop 0] with x hx hΛx
    have hb0 : 0 < generatingBase x := by
      rw [generatingBase, max_eq_right hx.le]
      exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hx)
    have hb : generatingBase x ∈ Ioo (0 : ℝ) 1 := ⟨hb0, (generatingBase_mem_Ico x).2⟩
    rw [series_eq_mul_partialSums (fun n => log_partialSum_bound
      (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one) n) hb]
    change (∑' n : ℕ, S n * generatingBase x ^ n) / (x * Λ x) =
      (1 - generatingBase x) * (∑' n : ℕ, S n * generatingBase x ^ n) / Λ x
    rw [generatingBase, max_eq_right hx.le]
    field_simp [hx.ne', hΛx.ne']
    ring
  have hreal : (fun x : ℝ => Λ x) ~[atTop] (fun x => H ⌊x⌋₊) := by
    apply rate_real_equiv hprops.1 hprops.2.1 hprops.2.2.1
    simpa only [Λ, H, inv_div, inv_one] using hH.inv₀ one_ne_zero
  exact (isEquivalent_of_tendsto_one hbase).trans hreal

/-- Scale a ratio of slowly varying functions by the identity. -/
private theorem scaled_rate_equiv {h : ℝ → ℝ} (hmeas : Measurable h)
    (hnn : ∀ x, 0 < x → 0 ≤ h x) (hslow : SlowlyVarying h) {r : ℕ → ℝ}
    (hr : Tendsto (fun n : ℕ => h n / r n) atTop (𝓝 1)) :
    (fun x : ℝ => x * h x) ~[atTop] (fun x => x * r ⌊x⌋₊) := by
  have hreal := rate_real_equiv hmeas hnn hslow hr
  have hrN : ∀ᶠ x : ℝ in atTop, r ⌊x⌋₊ ≠ 0 :=
    tendsto_nat_floor_atTop.eventually (eventually_ne_zero_right_of_div_tendsto_one hr)
  have hrealLim : Tendsto (fun x : ℝ => h x / r ⌊x⌋₊) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hrN).1 hreal
  have hscaleLim : Tendsto (fun x : ℝ => (x * h x) / (x * r ⌊x⌋₊)) atTop (𝓝 1) := by
    apply hrealLim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [hx.ne']
  exact isEquivalent_of_tendsto_one hscaleLim

/-- Abelian estimate for an ordinary generating function, before removing its constant term. -/
private theorem linear_generating_equiv {c : ℕ → ℝ} {h : ℝ → ℝ}
    (hmeas : Measurable h) (hnn : ∀ x, 0 < x → 0 ≤ h x) (hslow : SlowlyVarying h)
    {r : ℕ → ℝ} (hc : Tendsto (fun n : ℕ => c n / h n) atTop (𝓝 1))
    (hr : Tendsto (fun n : ℕ => h n / r n) atTop (𝓝 1)) :
    (fun x : ℝ => ∑' n : ℕ, c n * generatingBase x ^ n) ~[atTop]
      (fun x => x * r ⌊x⌋₊) := by
  have hAbel := tendsto_generating_div_mul_of_slowlyVarying hmeas hnn hslow hc
  exact (isEquivalent_of_tendsto_one hAbel).trans (scaled_rate_equiv hmeas hnn hslow hr)

/-- The left-sided reciprocal scale used to change `generatingBase x` into `s`. -/
private theorem tendsto_left_scale : Tendsto (fun s : ℝ => 1 / (1 - s)) (𝓝[<] 1) atTop := by
  have hsub : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · have hid : Tendsto (fun s : ℝ => s) (𝓝[<] 1) (𝓝 1) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hid
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.mpr hs
  have hi := hsub.inv_tendsto_nhdsGT_zero
  change Tendsto (fun s : ℝ => (1 - s)⁻¹) (𝓝[<] 1) atTop at hi
  simpa only [one_div] using hi

private theorem eventually_left_mem : ∀ᶠ s : ℝ in 𝓝[<] 1, s ∈ Ico (0 : ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with s hs hs0
  exact ⟨hs0.le, hs⟩

private theorem eventually_generatingBase_left :
    ∀ᶠ s : ℝ in 𝓝[<] 1, generatingBase (1 / (1 - s)) = s := by
  filter_upwards [eventually_left_mem] with s hs
  have hsub : 0 < 1 - s := sub_pos.mpr hs.2
  have hscale : (1 : ℝ) ≤ 1 / (1 - s) := by
    apply (le_div_iff₀ hsub).2
    linarith [hs.1]
  rw [generatingBase, max_eq_right hscale]
  simp only [one_div, inv_inv]
  ring

end BergerEq723



open BergerEq723

/-- Berger, Equation (7.23). -/
theorem berger_eq723_power_series_proof (hν : HX ν L) (ha : IsNorming ν a) :
    let B := fun s : ℝ => |b ν a ⌊1 / (1 - s)⌋₊|
    Asymptotic (𝓝[<] (1 : ℝ))
      (fun s => ∑' k : ℕ, (intWalk ν k).real (Ioi 0) * s^k / (k : ℝ))
      (fun s => -Real.log (ellStar L (B s))) ∧
    Asymptotic (𝓝[<] (1 : ℝ))
      (fun s => ∑' k : ℕ, (intWalk ν (k + 1)).real (Ioi 0) * s^k)
      (fun s => (1 / (1 - s)) * L (B s) / ellStar L (B s)) ∧
    Asymptotic (𝓝[<] (1 : ℝ))
      (fun s => ∑' k : ℕ, sumTail ν (k + 1) * s^(k + 1))
      (fun s => (1 / (1 - s)) * L (B s) / ellStar L (B s)) := by
  dsimp only
  let X (s : ℝ) := 1 / (1 - s)
  let p (n : ℕ) := (intWalk ν n).real (Ioi 0)
  let q (n : ℕ) := sumTail ν n
  let r (n : ℕ) := L |b ν a n| / ellStar L |b ν a n|
  let H (n : ℕ) := -Real.log (ellStar L |b ν a n|)
  let R (s : ℝ) := X s * L |b ν a ⌊X s⌋₊| / ellStar L |b ν a ⌊X s⌋₊|
  have hpoint (s : ℝ) : X s * r ⌊X s⌋₊ = R s := by
    simp only [r, R]
    ring
  have hs := CauchyFunctionalLimit.indexOneStepLaw hν
  obtain ⟨hp, hq, hlog⟩ := berger_lemma73_positive_proof hν ha
  obtain ⟨h, hmeas, hnn, hslow, _hzero, hqrate⟩ :=
    cauchy_exists_bergerRate hs hν.centered hν.slow.pos hν.slow.measurable
      hν.slow.variation hν.tail ha
  have hhN : ∀ᶠ n : ℕ in atTop, h n ≠ 0 :=
    eventually_ne_zero_right_of_div_tendsto_one hqrate
  have hprate : Tendsto (fun n : ℕ => p n / h n) atTop (𝓝 1) := by
    have he := (isEquivalent_of_tendsto_one hp).trans <|
      (isEquivalent_of_tendsto_one hq).symm.trans (isEquivalent_of_tendsto_one hqrate)
    exact (isEquivalent_iff_tendsto_one hhN).1 (by simpa only [p, q, r] using he)
  have hrate : Tendsto (fun n : ℕ => h n / r n) atTop (𝓝 1) := by
    have he := (isEquivalent_of_tendsto_one hqrate).symm.trans (isEquivalent_of_tendsto_one hq)
    have hrN : ∀ᶠ n : ℕ in atTop, r n ≠ 0 :=
      eventually_ne_zero_right_of_div_tendsto_one hq
    exact (isEquivalent_iff_tendsto_one hrN).1 (by simpa only [q, r] using he)
  have hqqrate : Tendsto (fun n : ℕ => q n / h n) atTop (𝓝 1) := by
    simpa only [q] using hqrate
  have hscaleTopAtTop : Tendsto (fun x : ℝ => x * h x) atTop atTop := by
    simpa only [Real.rpow_one] using
      SlowVariation.slow_rpow_mul_tendsto_atTop hmeas hnn hslow one_pos
  have hscaleTop : Tendsto (fun s : ℝ => X s * r ⌊X s⌋₊) (𝓝[<] 1) atTop := by
    have hscale := (scaled_rate_equiv hmeas hnn hslow hrate).comp_tendsto
      (show Tendsto X (𝓝[<] 1) atTop by simpa only [X] using tendsto_left_scale)
    apply hscale.tendsto_atTop
    simpa only [Function.comp_def, X] using hscaleTopAtTop.comp tendsto_left_scale
  have hRpos : ∀ᶠ s : ℝ in 𝓝[<] 1, 0 < R s := by
    filter_upwards [hscaleTop.eventually_gt_atTop 0] with s hs
    rwa [← hpoint]
  have hRne : ∀ᶠ s : ℝ in 𝓝[<] 1, R s ≠ 0 := hRpos.mono fun _ hs => hs.ne'
  have hTargetNe : ∀ᶠ s : ℝ in 𝓝[<] 1, X s * r ⌊X s⌋₊ ≠ 0 := by
    filter_upwards [hRpos] with s hs
    rw [hpoint]
    exact hs.ne'
  have htop : Tendsto (fun s : ℝ => ‖X s * r ⌊X s⌋₊‖) (𝓝[<] 1) atTop :=
    tendsto_norm_atTop_atTop.comp hscaleTop
  have hconstO : (fun s : ℝ => (p 0 : ℝ)) =o[𝓝[<] 1] (fun s => X s * r ⌊X s⌋₊) := by
    apply isLittleO_const_left.mpr
    exact Or.inr htop
  have hconstOQ : (fun s : ℝ => (q 0 : ℝ)) =o[𝓝[<] 1] (fun s => X s * r ⌊X s⌋₊) := by
    apply isLittleO_const_left.mpr
    exact Or.inr htop
  have hfullP0 := (linear_generating_equiv hmeas hnn hslow hprate hrate).comp_tendsto
    (show Tendsto X (𝓝[<] 1) atTop by simpa only [X] using tendsto_left_scale)
  have hfullQ0 := (linear_generating_equiv hmeas hnn hslow hqqrate hrate).comp_tendsto
    (show Tendsto X (𝓝[<] 1) atTop by simpa only [X] using tendsto_left_scale)
  have hfullP : (fun s : ℝ => ∑' n : ℕ, p n * s ^ n) ~[𝓝[<] 1]
      (fun s => X s * r ⌊X s⌋₊) := by
    apply hfullP0.congr_left
    filter_upwards [eventually_generatingBase_left] with s hs
    simp only [Function.comp_apply, X, hs]
  have hfullQ : (fun s : ℝ => ∑' n : ℕ, q n * s ^ n) ~[𝓝[<] 1]
      (fun s => X s * r ⌊X s⌋₊) := by
    apply hfullQ0.congr_left
    filter_upwards [eventually_generatingBase_left] with s hs
    simp only [Function.comp_apply, X, hs]
  have hsubP := hfullP.sub_isLittleO hconstO
  have hsubQ := hfullQ.sub_isLittleO hconstOQ
  have hsubPRatio : Tendsto (fun s : ℝ =>
      ((∑' n : ℕ, p n * s ^ n) - p 0) / (X s * r ⌊X s⌋₊)) (𝓝[<] 1) (𝓝 1) := by
    apply (isEquivalent_iff_tendsto_one hTargetNe).1
    exact hsubP
  have hsid : Tendsto (fun s : ℝ => s) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsecond : Asymptotic (𝓝[<] (1 : ℝ))
      (fun s => ∑' k : ℕ, p (k + 1) * s ^ k) R := by
    have hdiv := hsubPRatio.div hsid one_ne_zero
    rw [div_one] at hdiv
    apply (show Tendsto (fun s : ℝ => (∑' k : ℕ, p (k + 1) * s ^ k) / R s)
      (𝓝[<] 1) (𝓝 1) from hdiv.congr' ?_)
    filter_upwards [eventually_left_mem,
      nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with s hs hspos
    have hc0 : ∀ n, 0 ≤ p n := fun _ => measureReal_nonneg
    have hc1 : ∀ n, p n ≤ 1 := fun _ => measureReal_le_one
    have he := full_series_eq_zero_add_shift hc0 hc1 hs
    change ((∑' n : ℕ, p n * s ^ n) - p 0) / (X s * r ⌊X s⌋₊) / s =
      (∑' k : ℕ, p (k + 1) * s ^ k) / R s
    rw [← hpoint]
    rw [he]
    have hs0pos : 0 < s := hspos
    have hs0 : s ≠ 0 := hs0pos.ne'
    field_simp [hs0]
    ring
  have hthird : Asymptotic (𝓝[<] (1 : ℝ))
      (fun s => ∑' k : ℕ, q (k + 1) * s ^ (k + 1)) R := by
    have heq : (fun s : ℝ => ∑' k : ℕ, q (k + 1) * s ^ (k + 1)) ~[𝓝[<] 1]
        (fun s => X s * r ⌊X s⌋₊) := by
      apply hsubQ.congr_left
      filter_upwards [eventually_left_mem] with s hs
      exact full_series_sub_zero (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one) hs
    have heqR : (fun s : ℝ => ∑' k : ℕ, q (k + 1) * s ^ (k + 1)) ~[𝓝[<] 1] R := by
      apply heq.congr_right
      filter_upwards [] with s
      exact hpoint s
    exact (isEquivalent_iff_tendsto_one hRne).1 heqR
  have hlog0 := (log_generating_equiv hν ha).comp_tendsto
    (show Tendsto X (𝓝[<] 1) atTop by simpa only [X] using tendsto_left_scale)
  have hlog1 : (fun s : ℝ => ∑' k : ℕ, p k * s ^ k / (k : ℝ)) ~[𝓝[<] 1]
      (fun s => H ⌊X s⌋₊) := by
    apply hlog0.congr_left
    filter_upwards [eventually_generatingBase_left] with s hs
    simp only [Function.comp_apply, X, hs]
    apply tsum_congr
    intro k
    dsimp only [p]
    ring
  have hHN : ∀ᶠ s : ℝ in 𝓝[<] 1, H ⌊X s⌋₊ ≠ 0 := by
    have hn : ∀ᶠ n : ℕ in atTop, H n ≠ 0 := by
      simpa only [H] using eventually_ne_zero_right_of_div_tendsto_one hlog
    have hr := (tendsto_nat_floor_atTop : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop).eventually hn
    exact (show Tendsto X (𝓝[<] 1) atTop by simpa only [X] using tendsto_left_scale).eventually hr
  have hfirst : Asymptotic (𝓝[<] (1 : ℝ))
      (fun s => ∑' k : ℕ, p k * s ^ k / (k : ℝ)) (fun s => H ⌊X s⌋₊) :=
    (isEquivalent_iff_tendsto_one hHN).1 hlog1
  exact ⟨by simpa only [p, H, X] using hfirst,
    by simpa only [p, R, X] using hsecond,
    by simpa only [q, R, X] using hthird⟩

end CriticalCauchyCondensation

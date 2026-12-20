module

public import CriticalCauchyCondensation.Defs

import BGW.StableTrees.Attraction.TailTransfer
import all BGW.StableTrees.IndexOne.ArmendarizLoulakis

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccBergerLemma73SummationListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccBergerLemma73SummationGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccBergerLemma73SummationMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation.BergerLemma73

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

private theorem ratio_of_increments {U V : ℕ → ℝ}
    (hV : Tendsto V atTop atTop)
    (h : Tendsto (fun k => (U (k + 1) - U k) / (V (k + 1) - V k)) atTop (𝓝 1))
    (hpos : ∀ᶠ k in atTop, V k < V (k + 1)) :
    Tendsto (fun k => U k / V k) atTop (𝓝 1) := by
  have bound (c : ℝ) (hc : c < 1) : ∀ᶠ k in atTop, c < U k / V k := by
    obtain ⟨d, hcd, hd⟩ := exists_between hc
    obtain ⟨K, hK⟩ := eventually_atTop.1
      ((h.eventually_const_lt hd).and hpos)
    have hinc (k : ℕ) (hk : K ≤ k) :
        d * (V (k + 1) - V k) ≤ U (k + 1) - U k :=
      ((lt_div_iff₀ (sub_pos.mpr (hK k hk).2)).1 (hK k hk).1).le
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

set_option maxHeartbeats 600000 in
private theorem tail_pos_and_step (hL : Slow L)
    (hs : Summable (fun k : ℕ => L k / (k : ℝ))) :
    (∀ x, 0 < ellStar L x) ∧
    ∀ k : ℕ, ellStar L k = L k / (k : ℝ) + ellStar L (k + 1 : ℕ) := by
  let w (k : ℕ) := L k / (k : ℝ)
  refine ⟨integratedTail_pos hL.pos hs, fun k => ?_⟩
  have hshift : Summable (fun j : ℕ => w (k + j)) :=
    by simpa only [w, Nat.add_comm] using ((summable_nat_add_iff k).2 hs)
  have h := hshift.tsum_eq_zero_add
  simp only [indexOneIntegratedTail, Nat.floor_natCast, ← Nat.cast_add]
  change (∑' j, w (k + j)) = w k + ∑' j, w (k + 1 + j)
  rw [h, Nat.add_zero]
  simp only [Nat.add_assoc, Nat.add_comm 1]

private theorem tail_tendsto_zero (L : ℝ → ℝ) : Tendsto (ellStar L) atTop (𝓝 0) := by
  change Tendsto (fun x : ℝ => ∑' j : ℕ, L ((⌊x⌋₊ : ℝ) + (j : ℝ)) /
    ((⌊x⌋₊ + j : ℕ) : ℝ)) atTop (𝓝 0)
  simpa only [Function.comp_def, Nat.cast_add, add_comm] using
    (tendsto_sum_nat_add (fun k : ℕ => L k / (k : ℝ))).comp
      (tendsto_nat_floor_atTop (α := ℝ))

private theorem tail_antitone (hL : Slow L) (hs : Summable (fun k : ℕ => L k / (k : ℝ))) :
    Antitone (ellStar L) := by
  have hstep := (tail_pos_and_step hL hs).2
  have hn : Antitone (fun k : ℕ => ellStar L k) := by
    apply antitone_nat_of_succ_le
    intro k
    have hnon : 0 ≤ L k / (k : ℝ) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · exact (div_pos (hL.pos _ (by exact_mod_cast hk)) (by exact_mod_cast hk)).le
    linarith [hstep k]
  intro x y hxy
  have he (z : ℝ) : ellStar L z = ellStar L (⌊z⌋₊ : ℕ) := by
    simp only [indexOneIntegratedTail, Nat.floor_natCast]
  rw [he x, he y]
  exact hn (Nat.floor_mono hxy)

private theorem log_increment {x y : ℝ} (hy : 0 < y) (hxy : y < x) :
    1 ≤ (Real.log x - Real.log y) / ((x - y) / x) ∧
    (Real.log x - Real.log y) / ((x - y) / x) ≤ x / y := by
  have hx := hy.trans hxy
  have hp := div_pos (sub_pos.mpr hxy) hx
  have h1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hy.ne' hx.ne',
    show y / x - 1 = -((x - y) / x) by field_simp; ring] at h1
  rw [Real.log_div hx.ne' hy.ne',
    show x / y - 1 = (x - y) / y by field_simp] at h2
  refine ⟨(le_div_iff₀ hp).2 (by linarith), (div_le_iff₀ hp).2 (h2.trans_eq ?_)⟩
  field_simp

private theorem clock_increments {J w : ℕ → ℝ} (hJ : ∀ k, 0 < J k)
    (hstep : ∀ k, J k = w k + J (k + 1))
    (hJ0 : Tendsto J atTop (𝓝 0)) (hw : Tendsto (fun k : ℕ => (k : ℝ) * w k / J k) atTop (𝓝 0)) :
    let F (k : ℕ) := (k : ℝ) / J k
    Tendsto (fun k => (↑⌊F (k + 1)⌋₊ - ↑⌊F k⌋₊) * J k) atTop (𝓝 1) ∧
    Tendsto (fun k => J (k + 1) / J k) atTop (𝓝 1) := by
  let F (k : ℕ) := (k : ℝ) / J k
  have hw' : Tendsto (fun k => w k / J k) atTop (𝓝 0) := by
    have H := hw.mul (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop))
    rw [zero_mul] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    change ((k : ℝ) * w k / J k) * (k : ℝ)⁻¹ = w k / J k
    field_simp
  have ha : Tendsto (fun k => J (k + 1) / J k) atTop (𝓝 1) := by
    have H := (tendsto_const_nhds (x := (1 : ℝ))).sub hw'
    rw [sub_zero] at H
    refine H.congr' (Eventually.of_forall fun k => ?_)
    change 1 - w k / J k = J (k + 1) / J k
    field_simp [(hJ k).ne']
    linarith [hstep k]
  have hdiff : Tendsto (fun k => (F (k + 1) - F k) * J k) atTop (𝓝 1) := by
    have H := ha.inv₀ one_ne_zero
    have H' := H.add ((hw.div ha one_ne_zero))
    simp only [inv_one, div_one, add_zero] at H'
    refine H'.congr' (Eventually.of_forall fun k => ?_)
    change (J (k + 1) / J k)⁻¹ + ((k : ℝ) * w k / J k) / (J (k + 1) / J k) = _
    simp only [F, Nat.cast_add, Nat.cast_one, inv_div]
    field_simp [(hJ k).ne', (hJ (k + 1)).ne']
    linear_combination -(k : ℝ) * hstep k
  have hF0 (k : ℕ) : 0 ≤ F k := div_nonneg (Nat.cast_nonneg _) (hJ k).le
  have he (k : ℕ) : |(↑⌊F (k + 1)⌋₊ - ↑⌊F k⌋₊ - (F (k + 1) - F k)) * J k| ≤ J k := by
    rw [abs_mul, abs_of_pos (hJ k)]
    refine (mul_le_mul_of_nonneg_right ?_ (hJ k).le).trans_eq (one_mul _)
    have h₁ := Nat.floor_le (hF0 k)
    have h₂ := Nat.floor_le (hF0 (k + 1))
    have h₃ := Nat.lt_floor_add_one (F k)
    have h₄ := Nat.lt_floor_add_one (F (k + 1))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have herr := squeeze_zero (fun k => abs_nonneg _) he hJ0
  have herr' : Tendsto (fun k => (↑⌊F (k + 1)⌋₊ - ↑⌊F k⌋₊ -
      (F (k + 1) - F k)) * J k) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).2 herr
  refine ⟨?_, ha⟩
  have H := hdiff.add herr'
  rw [add_zero] at H
  exact H.congr' (Eventually.of_forall fun k => by dsimp only; ring)

private theorem compare_clock {J : ℝ → ℝ} (hJ : ∀ x, 0 < J x) (hm : Antitone J)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |x / y - 1| ≤ |(x / J x) / (y / J y) - 1| := by
  have e : (x / J x) / (y / J y) = (x / y) * (J y / J x) := by
    field_simp [(hJ x).ne', (hJ y).ne', hy.ne']
  rw [e]
  rcases le_total x y with h | h
  · have hxy : x / y ≤ 1 := (div_le_one hy).2 h
    have hp : x / y * (J y / J x) ≤ x / y :=
      mul_le_of_le_one_right (div_nonneg hx.le hy.le) ((div_le_one (hJ x)).2 (hm h))
    rw [abs_of_nonpos (sub_nonpos.mpr hxy), abs_of_nonpos (sub_nonpos.mpr (hp.trans hxy))]
    linarith
  · have hxy : 1 ≤ x / y := (one_le_div hy).2 h
    have hp : x / y ≤ x / y * (J y / J x) :=
      le_mul_of_one_le_right (div_nonneg hx.le hy.le) ((one_le_div (hJ x)).2 (hm h))
    rw [abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (sub_nonneg.mpr (hxy.trans hp))]
    linarith

private theorem block_sum_ratio {N : ℕ → ℕ} (hm : Monotone N)
    {f q : ℕ → ℝ} (hq : ∀ᶠ k in atTop, 0 < q k)
    (hcard : ∀ᶠ k in atTop, N k < N (k + 1))
    (h : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ n ∈ Finset.Ico (N k) (N (k + 1)),
      |f n / q k - 1| < ε) :
    Tendsto (fun k => (∑ n ∈ Finset.Ico (N k) (N (k + 1)), f n) /
      ((↑(N (k + 1)) - ↑(N k)) * q k)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h ε hε, hq, hcard] with k hk hqk hNk
  have hn : (N k : ℝ) < N (k + 1) := by exact_mod_cast hNk
  have hp := mul_pos (sub_pos.mpr hn) hqk
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, add_comm ε,
    lt_div_iff₀ hp, div_lt_iff₀ hp]
  have hc : ((Finset.Ico (N k) (N (k + 1))).card : ℝ) =
      (N (k + 1) : ℝ) - (N k : ℝ) := by
    rw [Nat.card_Ico, Nat.cast_sub (hm k.le_succ)]
  have he : (Finset.Ico (N k) (N (k + 1))).Nonempty := Finset.nonempty_Ico.mpr hNk
  constructor
  · rw [← hc, ← mul_assoc, mul_right_comm (-(ε) + 1), mul_comm _ (↑(Finset.Ico (N k) (N (k + 1))).card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_lt_sum_of_nonempty he
    intro n hn'
    have hlow := (abs_lt.1 (hk n hn')).1
    exact (lt_div_iff₀ hqk).1 (by linarith)
  · rw [← hc, ← mul_assoc, mul_right_comm (1 + ε), mul_comm _ (↑(Finset.Ico (N k) (N (k + 1))).card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_lt_sum_of_nonempty he
    intro n hn'
    have hhigh := (abs_lt.1 (hk n hn')).2
    exact (div_lt_iff₀ hqk).1 (by linarith)

private theorem block_squeeze {N : ℕ → ℕ} {S V W : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hmono : Monotone N) (hN0 : N 0 = 0)
    (hS : Monotone S) (hV : Tendsto V atTop atTop) (hW : Tendsto W atTop atTop)
    (hSN : Tendsto (fun k => S (N k) / V k) atTop (𝓝 1))
    (hVsucc : Tendsto (fun k => V (k + 1) / V k) atTop (𝓝 1))
    (hVB : Tendsto (fun r : ℕ × ℕ => V r.1 / W r.2)
      (comap Prod.fst atTop ⊓ 𝓟 {r | N r.1 ≤ r.2 ∧ r.2 < N (r.1 + 1)}) (𝓝 1)) :
    Tendsto (fun n => S (n + 1) / W n) atTop (𝓝 1) := by
  let G : Set (ℕ × ℕ) := {r | N r.1 ≤ r.2 ∧ r.2 < N (r.1 + 1)}
  let l : Filter (ℕ × ℕ) := comap Prod.fst atTop ⊓ 𝓟 G
  have hk : Tendsto (Prod.fst : ℕ × ℕ → ℕ) l atTop :=
    tendsto_comap.mono_left inf_le_left
  have hg : ∀ᶠ r in l, r ∈ G :=
    (eventually_principal.2 fun _ hr => hr).filter_mono inf_le_right
  have hn : Tendsto (Prod.snd : ℕ × ℕ → ℕ) l atTop :=
    tendsto_atTop_mono' l (hg.mono fun _ hr => hr.1) (hN.comp hk)
  have hlo : Tendsto (fun r : ℕ × ℕ => S (N r.1) / W r.2) l (𝓝 1) := by
    have H := (hSN.comp hk).mul hVB
    rw [one_mul] at H
    apply H.congr'
    filter_upwards [(hV.comp hk).eventually_gt_atTop 0] with r hr
    change S (N r.1) / V r.1 * (V r.1 / W r.2) = _
    exact div_mul_div_cancel₀ hr.ne'
  have hup : Tendsto (fun r : ℕ × ℕ => S (N (r.1 + 1)) / W r.2) l (𝓝 1) := by
    have H := ((hSN.comp ((tendsto_add_atTop_nat 1).comp hk)).mul
      (hVsucc.comp hk)).mul hVB
    simp only [one_mul] at H
    apply H.congr'
    filter_upwards [(hV.comp hk).eventually_gt_atTop 0,
      (hV.comp ((tendsto_add_atTop_nat 1).comp hk)).eventually_gt_atTop 0]
      with r hr hs'
    change S (N (r.1 + 1)) / V (r.1 + 1) * (V (r.1 + 1) / V r.1) *
      (V r.1 / W r.2) = _
    change 0 < V r.1 at hr
    change 0 < V (r.1 + 1) at hs'
    rw [div_mul_div_cancel₀ hs'.ne', div_mul_div_cancel₀ hr.ne']
  have hmid : Tendsto (fun r : ℕ × ℕ => S (r.2 + 1) / W r.2) l (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
    · filter_upwards [hg, (hW.comp hn).eventually_gt_atTop 0] with r hr hv
      exact div_le_div_of_nonneg_right (hS (hr.1.trans r.2.le_succ)) hv.le
    · filter_upwards [hg, (hW.comp hn).eventually_gt_atTop 0] with r hr hv
      exact div_le_div_of_nonneg_right (hS hr.2) hv.le
  classical
  have hex (n : ℕ) : ∃ k, n < N k :=
    (hN.eventually_gt_atTop n).exists
  let K (n : ℕ) := Nat.find (hex n) - 1
  have hKG (n : ℕ) : (K n, n) ∈ G := by
    have hfind := Nat.find_spec (hex n)
    have hpos : 0 < Nat.find (hex n) := by
      apply Nat.pos_of_ne_zero
      intro hz
      rw [hz, hN0] at hfind
      exact Nat.not_lt_zero _ hfind
    have hlt : K n < Nat.find (hex n) := by dsimp [K]; omega
    exact ⟨Nat.le_of_not_gt (Nat.find_min (hex n) hlt), by
      change n < N (K n + 1)
      simpa only [K, Nat.sub_add_cancel hpos] using hfind⟩
  have hK : Tendsto K atTop atTop := by
    rw [tendsto_atTop]
    intro m
    filter_upwards [eventually_ge_atTop (N m)] with n hn
    by_contra! hkn
    exact (not_lt_of_ge ((hmono (Nat.succ_le_of_lt hkn)).trans hn)) (hKG n).2
  have hKl : Tendsto (fun n => (K n, n)) atTop l :=
    tendsto_inf.2 ⟨tendsto_comap_iff.2 hK, tendsto_principal.2 (Eventually.of_forall hKG)⟩
  exact hmid.comp hKl

private theorem scaled_probability_cancel (p Lb Lk J b n k : ℝ)
    (hLb : Lb ≠ 0) (hLk : Lk ≠ 0) (hJ : J ≠ 0)
    (hb : b ≠ 0) (hn : n ≠ 0) (hk : k ≠ 0) :
    (p / (Lb / J) * (b / (n * J)) * (Lb / Lk)) / (b / k) =
      (p / n) / (Lk / k) := by
  field_simp [hLb, hLk, hJ, hb, hn, hk]

private theorem scale_block_cancel (s C j w d : ℝ)
    (hC : C ≠ 0) (hj : j ≠ 0) (hw : w ≠ 0) (hd : d ≠ 0) :
    (s / (C * w) * (C * j)) / (d / (w / j)) = s / d := by
  field_simp [hC, hj, hw, hd]

set_option maxHeartbeats 1400000 in
/-- Logarithmic summation for Berger, Lemma 7.3. The block with spatial index
`k` consists of times between the integer parts of `k / ℓ*(k)` and
`(k + 1) / ℓ*(k + 1)`. Its weight approaches the corresponding log increment. -/
theorem logarithmic_sum (hL : Slow L)
    (hs : Summable (fun k : ℕ => L k / (k : ℝ)))
    (hlocal : Tendsto (fun x => L x / ellStar L x) atTop (𝓝 0))
    {B p : ℕ → ℝ} (hB : Tendsto B atTop atTop) (hp : ∀ n, 0 ≤ p n)
    (hcenter : Tendsto (fun n => B n / ((n : ℝ) * ellStar L (B n))) atTop (𝓝 1))
    (hprob : Tendsto (fun n => p n / (L (B n) / ellStar L (B n))) atTop (𝓝 1)) :
    Asymptotic atTop (fun n => ∑ k ∈ Finset.Icc 1 n, p k / (k : ℝ))
      (fun n => -Real.log (ellStar L (B n))) := by
  let J := ellStar L
  let F (x : ℝ) := x / J x
  let N (k : ℕ) := ⌊F k⌋₊
  let V (x : ℝ) := -Real.log (J x)
  let f (n : ℕ) := p n / (n : ℝ)
  let S (n : ℕ) := ∑ k ∈ Finset.range n, f k
  let w (k : ℕ) := L k / (k : ℝ)
  obtain ⟨hJ, hstep⟩ := tail_pos_and_step hL hs
  have hmJ := tail_antitone hL hs
  have hJ0 := tail_tendsto_zero L
  have hF : Tendsto F atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [hJ0.eventually_lt_const zero_lt_one, eventually_ge_atTop (0 : ℝ)]
      with x hj hx
    exact (le_div_iff₀ (hJ x)).2 (mul_le_of_le_one_right hx hj.le)
  have hc : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hN := tendsto_nat_floor_atTop.comp (hF.comp hc)
  have hmono : Monotone N := by
    intro k j hkj
    apply Nat.floor_mono
    have hkj' : (k : ℝ) ≤ j := by exact_mod_cast hkj
    exact (div_le_div_of_nonneg_right hkj' (hJ _).le).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (hJ _) (hmJ hkj'))
  have hN0 : N 0 = 0 := by simp [N, F]
  have hw : Tendsto (fun k : ℕ => (k : ℝ) * w k / J k) atTop (𝓝 0) := by
    refine (hlocal.comp hc).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    change L k / J k = ((k : ℝ) * (L k / k)) / J k
    rw [mul_div_cancel₀ _ hk']
  have hJc : Tendsto (fun k : ℕ => J k) atTop (𝓝 0) := hJ0.comp hc
  obtain ⟨hcard, hJratio⟩ := clock_increments (J := fun k : ℕ => J k) (fun k => hJ k)
    hstep hJc hw
  change Tendsto (fun k : ℕ => ((N (k + 1) : ℝ) - N k) * J k) atTop (𝓝 1) at hcard
  have hdN : ∀ᶠ k in atTop, N k < N (k + 1) := by
    filter_upwards [hcard.eventually_const_lt zero_lt_one] with k hk
    exact_mod_cast sub_pos.mp (pos_of_mul_pos_left hk (hJ k).le)
  have hJs : Tendsto (fun k : ℕ => J k / J (k + 1 : ℕ)) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hJratio.inv₀ one_ne_zero
  have hD : Tendsto (fun k : ℕ => (V (k + 1 : ℕ) - V k) / (w k / J k))
      atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hJs ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
      have hwk := div_pos (hL.pos (k : ℝ) (by exact_mod_cast hk))
        (show (0 : ℝ) < k by exact_mod_cast hk)
      have hd : J k - J (k + 1 : ℕ) = w k := by linarith [hstep k]
      have hlt : J (k + 1 : ℕ) < J k := sub_pos.mp (hd.symm ▸ hwk)
      have H := (log_increment (hJ _) hlt).1
      rwa [hd, show Real.log (J k) - Real.log (J (k + 1 : ℕ)) =
        V (k + 1 : ℕ) - V k by dsimp [V]; ring] at H
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
      have hwk := div_pos (hL.pos (k : ℝ) (by exact_mod_cast hk))
        (show (0 : ℝ) < k by exact_mod_cast hk)
      have hd : J k - J (k + 1 : ℕ) = w k := by linarith [hstep k]
      have hlt : J (k + 1 : ℕ) < J k := sub_pos.mp (hd.symm ▸ hwk)
      have H := (log_increment (hJ _) hlt).2
      rwa [hd, show Real.log (J k) - Real.log (J (k + 1 : ℕ)) =
        V (k + 1 : ℕ) - V k by dsimp [V]; ring] at H
  have hV : Tendsto V atTop atTop := by
    exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨hJ0, Eventually.of_forall hJ⟩))
  have hcal : Tendsto (fun n => F (B n) / (n : ℝ)) atTop (𝓝 1) := by
    apply hcenter.congr'
    exact Eventually.of_forall fun n => by
      change B n / ((n : ℝ) * J (B n)) = (B n / J (B n)) / n
      ring
  have hFsucc : Tendsto (fun k : ℕ => F (k + 1 : ℕ) / F k) atTop (𝓝 1) := by
    have h := hJs.add (hJs.mul (tendsto_inv_atTop_zero.comp hc))
    simp only [mul_zero, add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    change J k / J (k + 1 : ℕ) + J k / J (k + 1 : ℕ) * (k : ℝ)⁻¹ = _
    simp only [F, Nat.cast_add, Nat.cast_one]
    field_simp [hk', (hJ k).ne', (hJ (k + 1 : ℕ)).ne']
  let G : Set (ℕ × ℕ) := {r | N r.1 ≤ r.2 ∧ r.2 < N (r.1 + 1)}
  let l : Filter (ℕ × ℕ) := comap Prod.fst atTop ⊓ 𝓟 G
  have hk : Tendsto (Prod.fst : ℕ × ℕ → ℕ) l atTop :=
    tendsto_comap.mono_left inf_le_left
  have hg : ∀ᶠ r in l, r ∈ G :=
    (eventually_principal.2 fun _ hr => hr).filter_mono inf_le_right
  have hn : Tendsto (Prod.snd : ℕ × ℕ → ℕ) l atTop :=
    tendsto_atTop_mono' l (hg.mono fun _ hr => hr.1) (hN.comp hk)
  have hnb : Tendsto (fun r : ℕ × ℕ => (r.2 : ℝ) / F r.1) l (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((tendsto_nat_floor_div_atTop (R := ℝ)).comp ((hF.comp hc).comp hk))
      (hFsucc.comp hk) ?_ ?_
    · filter_upwards [hg] with r hr
      exact div_le_div_of_nonneg_right (by exact_mod_cast hr.1)
        (div_nonneg (Nat.cast_nonneg _) (hJ _).le)
    · filter_upwards [hg] with r hr
      have hle : (r.2 : ℝ) ≤ N (r.1 + 1) := by exact_mod_cast hr.2.le
      exact div_le_div_of_nonneg_right
        (hle.trans (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) (hJ _).le)))
        (div_nonneg (Nat.cast_nonneg _) (hJ _).le)
  have hclock : Tendsto (fun r : ℕ × ℕ => F (B r.2) / F r.1) l (𝓝 1) := by
    have H := (hcal.comp hn).mul hnb
    rw [one_mul] at H
    apply H.congr'
    filter_upwards [hn.eventually_gt_atTop 0] with r hr
    have hr' : (r.2 : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    change F (B r.2) / (r.2 : ℝ) * ((r.2 : ℝ) / F r.1) = _
    exact div_mul_div_cancel₀ hr'
  have hBnear : Tendsto (fun r : ℕ × ℕ => B r.2 / (r.1 : ℝ)) l (𝓝 1) := by
    rw [Metric.tendsto_nhds] at hclock ⊢
    intro ε hε
    filter_upwards [hclock ε hε, hk.eventually_gt_atTop 0,
      (hB.comp hn).eventually_gt_atTop 0] with r hclose hk' hb'
    rw [Real.dist_eq] at hclose ⊢
    exact (compare_clock hJ hmJ hb' (by exact_mod_cast hk')).trans_lt hclose
  have hLnear : Tendsto (fun r : ℕ × ℕ => L (B r.2) / L r.1) l (𝓝 1) := by
    have H := Attraction.TailTransfer.slow_ratio_tendsto hL.measurable
      (fun x hx => (hL.pos x hx).le) hL.variation one_pos (hc.comp hk) hBnear
    apply H.congr'
    filter_upwards [hk.eventually_gt_atTop 0] with r hr
    have hr' : (r.1 : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    change L (B r.2 / (r.1 : ℝ) * (r.1 : ℝ)) / L r.1 = _
    rw [div_mul_cancel₀ _ hr']
  have hfone : Tendsto (fun r : ℕ × ℕ => f r.2 / w r.1) l (𝓝 1) := by
    have H := (((hprob.comp hn).mul (hcenter.comp hn)).mul hLnear).div hBnear one_ne_zero
    simp only [one_mul, div_one] at H
    apply H.congr'
    filter_upwards [hn.eventually_gt_atTop 0, hk.eventually_gt_atTop 0,
      (hB.comp hn).eventually_gt_atTop 0] with r hr hkr hbr
    have hr' : (r.2 : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have hkr' : (0 : ℝ) < r.1 := by exact_mod_cast hkr
    change (p r.2 / (L (B r.2) / J (B r.2)) *
      (B r.2 / ((r.2 : ℝ) * J (B r.2))) * (L (B r.2) / L r.1)) /
      (B r.2 / (r.1 : ℝ)) = _
    exact scaled_probability_cancel _ _ _ _ _ _ _
      (hL.pos _ hbr).ne' (hL.pos _ hkr').ne' (hJ _).ne' hbr.ne' hr' hkr'.ne'
  have hblocks := block_sum_ratio hmono (f := f) (q := w)
    (by filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
        exact div_pos (hL.pos _ (by exact_mod_cast hk)) (by exact_mod_cast hk))
    hdN (by
      intro ε hε
      have H := Metric.tendsto_nhds.1 hfone ε hε
      simp only [Real.dist_eq, l, eventually_inf_principal, eventually_comap] at H
      filter_upwards [H] with k hk n hn
      exact hk (k, n) rfl (Finset.mem_Ico.1 hn))
  have hVinc : ∀ᶠ k : ℕ in atTop, V k < V (k + 1 : ℕ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hwk : 0 < w k := div_pos (hL.pos _ (by exact_mod_cast hk)) (by exact_mod_cast hk)
    have hlt : J (k + 1 : ℕ) < J k := by linarith [hstep k]
    exact neg_lt_neg (Real.log_lt_log (hJ _) hlt)
  have hinc : Tendsto (fun k : ℕ => (S (N (k + 1)) - S (N k)) /
      (V (k + 1 : ℕ) - V k)) atTop (𝓝 1) := by
    have H := (hblocks.mul hcard).div hD one_ne_zero
    simp only [one_mul, div_one] at H
    apply H.congr'
    filter_upwards [hdN, eventually_gt_atTop (0 : ℕ), hVinc] with k hn hk hv
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hn' : (N k : ℝ) < N (k + 1) := by exact_mod_cast hn
    change ((∑ n ∈ Finset.Ico (N k) (N (k + 1)), f n) /
      (((N (k + 1) : ℝ) - N k) * w k) * (((N (k + 1) : ℝ) - N k) * J k)) /
      ((V (k + 1 : ℕ) - V k) / (w k / J k)) = _
    rw [Finset.sum_Ico_eq_sub _ (hmono k.le_succ)]
    have hw' : 0 < w k := div_pos (hL.pos _ hk') hk'
    exact scale_block_cancel _ _ _ _ _ (sub_pos.mpr hn').ne' (hJ k).ne'
      hw'.ne' (sub_pos.mpr hv).ne'
  have hSN := ratio_of_increments (U := fun k => S (N k)) (V := fun k : ℕ => V k)
    (hV.comp hc) hinc hVinc
  have hVsucc : Tendsto (fun k : ℕ => V (k + 1 : ℕ) / V k) atTop (𝓝 1) := by
    have H := (Real.continuousAt_log one_ne_zero).tendsto.comp hJs
    rw [Real.log_one] at H
    have H' := (tendsto_const_nhds (x := (1 : ℝ))).add (H.div_atTop (hV.comp hc))
    rw [add_zero] at H'
    apply H'.congr'
    filter_upwards [(hV.comp hc).eventually_gt_atTop 0] with k hVk
    change 1 + Real.log (J k / J (k + 1 : ℕ)) / V k = _
    rw [Real.log_div (hJ k).ne' (hJ _).ne']
    rw [show Real.log (J k) = -V k by simp only [V, neg_neg],
      show Real.log (J (k + 1 : ℕ)) = -V (k + 1 : ℕ) by simp only [V, neg_neg]]
    change 0 < V k at hVk
    field_simp [hVk.ne']
    ring
  have hJB : Tendsto (fun r : ℕ × ℕ => J (B r.2) / J r.1) l (𝓝 1) := by
    have H := hBnear.div hclock one_ne_zero
    rw [div_one] at H
    apply H.congr'
    filter_upwards [hk.eventually_gt_atTop 0, (hB.comp hn).eventually_gt_atTop 0] with r hr hb
    have hr' : (0 : ℝ) < r.1 := by exact_mod_cast hr
    change (B r.2 / (r.1 : ℝ)) / ((B r.2 / J (B r.2)) / ((r.1 : ℝ) / J r.1)) = _
    change 0 < B r.2 at hb
    field_simp [hb.ne', hr'.ne', (hJ (B r.2)).ne', (hJ r.1).ne']
  have hVB : Tendsto (fun r : ℕ × ℕ => V r.1 / V (B r.2)) l (𝓝 1) := by
    have H := (Real.continuousAt_log one_ne_zero).tendsto.comp hJB
    rw [Real.log_one] at H
    have H' := (tendsto_const_nhds (x := (1 : ℝ))).add
      (H.div_atTop ((hV.comp hB).comp hn))
    rw [add_zero] at H'
    apply H'.congr'
    filter_upwards [((hV.comp hB).comp hn).eventually_gt_atTop 0] with r hv
    change 1 + Real.log (J (B r.2) / J r.1) / V (B r.2) = _
    rw [Real.log_div (hJ _).ne' (hJ _).ne']
    rw [show Real.log (J (B r.2)) = -V (B r.2) by simp only [V, neg_neg],
      show Real.log (J r.1) = -V r.1 by simp only [V, neg_neg]]
    change 0 < V (B r.2) at hv
    field_simp [hv.ne']
    ring
  have hS : Monotone S := by
    apply monotone_nat_of_le_succ
    intro n
    exact (le_add_of_nonneg_right (a := S n) (div_nonneg (hp n) (Nat.cast_nonneg _))).trans_eq
      (Finset.sum_range_succ f n).symm
  have H := block_squeeze (N := N) (S := S) (V := fun k : ℕ => V k) (W := V ∘ B)
    hN hmono hN0 hS (hV.comp hc) (hV.comp hB) hSN hVsucc hVB
  apply H.congr'
  refine Eventually.of_forall fun n => ?_
  change S (n + 1) / V (B n) = _
  congr 1
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  change (∑ k ∈ Finset.range (n + 1), f k) = _
  rw [hsplit, Finset.sum_insert (by simp)]
  simp [f]

end CriticalCauchyCondensation.BergerLemma73

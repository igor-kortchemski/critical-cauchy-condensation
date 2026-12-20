module

public import CriticalCauchyCondensation.Proofs.Theorem6.SpliceDegrees
import CriticalCauchyCondensation.Proofs.Theorem30
import CriticalCauchyCondensation.Proofs.CauchyFunctionalLimit
import all BGW.StableTrees.IndexOne.LadderTimesAuxCenter
import all BGW.Probability.RandomWalk.WienerHopf
import all BGW.Skorokhod.Basic

@[expose] public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccTheorem6PathwiseListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTheorem6PathwiseGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTheorem6PathwiseMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

open Theorem30

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Theorem6

private theorem grid_value {K : ℝ≥0} {n j : ℕ} (hn : 0 < n) {A c : ℝ} (ω : Increments)
    (hj : (j : ℝ) / n ≤ K) :
    (centeredWalkD n A c ω).restrict K (gridTime hj) =
      (W ω j : ℝ) / A - c / A * ((j : ℝ) / n) := by
  change (W ω ⌊(n : ℝ) * ((j : ℝ) / n - 0)⌋.toNat : ℝ) / A - _ = _
  rw [sub_zero, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'), Int.floor_natCast,
    Int.toNat_natCast]
  rfl

private theorem path_values_near_zero {K : ℝ≥0} {f : D (K : ℝ) ℝ}
    {u : ℕ → D (K : ℝ) ℝ} (hu : Tendsto u atTop (𝓝 f))
    {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : Icc (0 : ℝ) K, (t : ℝ) ≤ ρ n →
      |u n t - f (zeroTime K.coe_nonneg)| < ε := by
  obtain ⟨σ, hd, hv⟩ := tendsto_iff_exists_timeChange.mp hu
  have hc : ContinuousAt f (zeroTime K.coe_nonneg) := by
    apply continuousAt_iff_continuous_left'_right'.mpr
    have hzero : IsBot (zeroTime K.coe_nonneg) := fun t => t.2.1
    exact ⟨by
      change Tendsto f (𝓝[<] zeroTime K.coe_nonneg) (𝓝 (f (zeroTime K.coe_nonneg)))
      simpa only [leftLim_eq_of_isBot (f := f) hzero] using
        (isCadlag f).tendsto_nhdsLT_leftLim (zeroTime K.coe_nonneg),
      (isCadlag f).isRightContinuous _⟩
  obtain ⟨η, hη, hclose⟩ := Metric.continuousAt_iff.mp hc (ε / 2) (half_pos hε)
  filter_upwards [hd.eventually_lt_const (half_pos hη), hv.eventually_lt_const (half_pos hε),
    hρ.eventually_lt_const (half_pos hη)] with n hdn hvn hρn t ht
  let s := (σ n).symm t
  have hσ : σ n s = t := OrderIso.apply_symm_apply _ _
  have htd := (le_ciSup (bddAbove_displacement K.coe_nonneg (σ n)) s).trans_lt hdn
  rw [hσ] at htd
  have hs : dist s (zeroTime K.coe_nonneg) < η := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |(s : ℝ) - 0| < η
    rw [sub_zero, abs_of_nonneg s.2.1]
    linarith [(abs_lt.mp htd).1]
  have hval : dist (u n t) (f s) < ε / 2 := by
    have hb : BddAbove (range fun v => dist (u n (σ n v)) (f v)) := by
      simpa only [dist_comm] using bddAbove_range_dist f (u n) (σ n)
    exact hσ ▸ (le_ciSup hb s).trans_lt hvn
  change dist (u n t) (f (zeroTime K.coe_nonneg)) < ε
  linarith [dist_triangle (u n t) (f s) (f (zeroTime K.coe_nonneg)), hclose hs]

omit [IsProbabilityMeasure ν] in
private theorem prefix_steps_small {K : ℝ≥0} {α : ℕ → Increments} {f : D (K : ℝ) ℝ}
    (hu : Tendsto (fun n => (centeredWalkD n (a n) (b ν a n) (α n)).restrict K) atTop (𝓝 f))
    {p : ℕ → ℕ} (hp : Tendsto (fun n => (p n : ℝ) / n) atTop (𝓝 0))
    (hK : ∀ᶠ n in atTop, (p n : ℝ) / n ≤ K)
    (hc : Tendsto (fun n : ℕ => b ν a n / a n / n) atTop (𝓝 0))
    (hA : Tendsto a atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j < p n, ((α n j : ℝ) + 1) / a n ≤ ε := by
  have hη : 0 < ε / 4 := by positivity
  filter_upwards [path_values_near_zero hu hp hη, hK, eventually_gt_atTop (0 : ℕ),
    hc.eventually_lt_const hη, (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hA |>.eventually_lt_const hη]
    with n hn hKn hn₀ hcn han j hj
  have hj₁ : ((j + 1 : ℕ) : ℝ) / n ≤ (p n : ℝ) / n :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hj)) (Nat.cast_nonneg _)
  have hj₀ : (j : ℝ) / n ≤ (p n : ℝ) / n :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hj.le) (Nat.cast_nonneg _)
  have h₁ := hn (gridTime (hj₁.trans hKn)) hj₁
  have h₀ := hn (gridTime (hj₀.trans hKn)) hj₀
  rw [grid_value hn₀, show W (α n) (j + 1) = W (α n) j + α n j from walkPath_succ _ _,
    Int.cast_add, add_div] at h₁
  rw [grid_value hn₀] at h₀
  have heq : b ν a n / a n * (((j + 1 : ℕ) : ℝ) / n) =
      b ν a n / a n * ((j : ℝ) / n) + b ν a n / a n / n := by
    push_cast
    ring
  rw [heq] at h₁
  rw [add_div]
  linarith [(abs_lt.mp h₁).2, (abs_lt.mp h₀).1]

omit [IsProbabilityMeasure ν] in
private theorem suffix_steps_bound {K : ℕ} {β : ℕ → Increments}
    {f : D ((K : ℝ≥0) : ℝ) ℝ}
    (hu : Tendsto (fun n => (centeredWalkD n (a n) (b ν a n) (β n)).restrict K) atTop (𝓝 f)) :
    ∀ᶠ n in atTop, ∀ j < K * n,
      (β n j : ℝ) / a n ≤ 2 * (dist f (DLoc.zero.restrict K) + 1) +
        b ν a n / a n / n := by
  have hrad := (continuous_id.dist (continuous_const (y := DLoc.zero.restrict K))).continuousAt.tendsto.comp hu
  filter_upwards [hrad.eventually_lt_const (lt_add_one _), eventually_gt_atTop (0 : ℕ)]
    with n hn hn₀ j hj
  have hcast : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
  have hj₁ : ((j + 1 : ℕ) : ℝ) / n ≤ ((K : ℝ≥0) : ℝ) := by
    apply (div_le_iff₀ hcast).mpr
    exact_mod_cast Nat.succ_le_of_lt hj
  have hj₀ : (j : ℝ) / n ≤ ((K : ℝ≥0) : ℝ) := by
    apply (div_le_iff₀ hcast).mpr
    exact_mod_cast hj.le
  have h₁ := abs_eval_le_dist_zero ((centeredWalkD n (a n) (b ν a n) (β n)).restrict K)
    (gridTime hj₁)
  have h₀ := abs_eval_le_dist_zero ((centeredWalkD n (a n) (b ν a n) (β n)).restrict K)
    (gridTime hj₀)
  rw [grid_value hn₀, show W (β n) (j + 1) = W (β n) j + β n j from walkPath_succ _ _,
    Int.cast_add, add_div] at h₁
  rw [grid_value hn₀] at h₀
  have heq : b ν a n / a n * (((j + 1 : ℕ) : ℝ) / n) =
      b ν a n / a n * ((j : ℝ) / n) + b ν a n / a n / n := by
    push_cast
    ring
  rw [heq] at h₁
  change dist ((centeredWalkD n (a n) (b ν a n) (β n)).restrict K)
    (DLoc.zero.restrict K) < dist f (DLoc.zero.restrict K) + 1 at hn
  linarith [(abs_le.mp h₁).2, (abs_le.mp h₀).1]

def reversedPrefix (j : ℕ) (ω : Increments) : Increments :=
  fun i => ω (if i < j then j - 1 - i else i)

theorem tendsto_spliceDegreeVector {K : ℕ} (hν : HX ν L) (ha : IsNorming ν a)
    {r : ℝ} (hr : 1 ≤ r) (hrK : r < K)
    {α β : ℕ → Increments} {x : ℕ → ℤ}
    (hαskip : ∀ n j, -1 ≤ α n j) (hβskip : ∀ n j, -1 ≤ β n j)
    {f g : DLoc}
    (hα : Tendsto (fun n => (centeredWalkD n (a n) (b ν a n) (α n)).restrict K) atTop
      (𝓝 (f.restrict K)))
    (hβ : Tendsto (fun n => (centeredWalkD n (a n) (b ν a n) (β n)).restrict K) atTop
      (𝓝 (g.restrict K)))
    (hx : Tendsto (fun n => (x n : ℝ) / |b ν a n|) atTop (𝓝 r))
    (hgc : ContinuousAt (g.restrict (K : ℝ≥0))
      (⟨r, by linarith, by exact_mod_cast hrK.le⟩ : Icc (0 : ℝ) ((K : ℝ≥0) : ℝ)))
    (k : ℕ) :
    Tendsto (fun n => degreeVector a ν n k (firstPassagePlaneTree
      (spliceIncrements (I n (α n)) (reversedPrefix (I n (α n)) (α n)) (x n) (β n))))
      atTop (𝓝 (r, fun i : Fin k => atomRank (jumpAtoms ⟨r, by linarith⟩ g) i.val)) := by
  let B n := |b ν a n|
  let m n := I n (α n)
  let p n := m n + 1
  let z n := spliceIncrements (m n) (reversedPrefix (m n) (α n)) (x n) (β n)
  let H n := (ζ (z n)).toNat
  let ℓ n := H n - p n
  let d (ω : ℕ → Increments) n := a n / B n * centeredRadius (ν := ν) (a := a) K n (ω n)
  have hstep := CauchyFunctionalLimit.indexOneStepLaw hν
  have hA := hstep.tendsto_scale_atTop ha
  have hB := LadderTimesAux.absCenter_atTop hstep hν.centered ha
  have hAB := LadderTimesAux.a_div_absCenter hstep hν.centered ha
  have hAn := hA.eventually_gt_atTop 0
  have hBn : ∀ᶠ n in atTop, 0 < B n := hB.eventually_gt_atTop 0
  have hn := eventually_gt_atTop (0 : ℕ)
  have hinv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hcent := CauchyFunctionalLimit.tendsto_step_centering hν ha
  have hc : Tendsto (fun n : ℕ => b ν a n / a n / n) atTop (𝓝 0) := by
    refine hcent.congr' ?_
    filter_upwards [hn] with n hn
    change truncMean ν (a n) / a n = ((n : ℝ) * truncMean ν (a n)) / a n / n
    rw [mul_div_assoc, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  have hd {ω : ℕ → Increments} {F : D ((K : ℝ≥0) : ℝ) ℝ}
      (h : Tendsto (fun n => (centeredWalkD n (a n) (b ν a n) (ω n)).restrict K) atTop
        (𝓝 F)) : Tendsto (d ω) atTop (𝓝 0) := by
    simpa only [d, B, LadderTimesAux.absCenter, centeredRadius, Function.comp_apply, id_eq, zero_mul] using
      hAB.mul ((continuous_id.dist continuous_const).continuousAt.tendsto.comp h)
  have hdα := hd hα
  have hdβ := hd hβ
  have hK₀ : (0 : ℝ) < K := by linarith
  have hK : 1 ≤ K := by exact_mod_cast hK₀
  have hm (n : ℕ) : m n ≤ n := (lastWeakLadder_mem n (α n)).1
  have hα₀ (n : ℕ) : 0 ≤ W (α n) (m n) := by
    simpa only [walkPath_zero] using
      (lastWeakLadder_mem n (α n)).2.2.1 0 (Nat.zero_le _)
  have hmn : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hdα
    filter_upwards [uniform_drift_bound hν ha K, hBn] with n hdr hb
    have hj : m n ≤ K * n := (hm n).trans (by simpa using Nat.mul_le_mul_right n hK)
    have h := (abs_le.mp (hdr (α n) (m n) hj)).2
    exact le_trans (le_add_of_nonneg_left (div_nonneg (by exact_mod_cast hα₀ n) hb.le)) h
  have hpn : Tendsto (fun n => (p n : ℝ) / n) atTop (𝓝 0) := by
    simpa only [p, Nat.cast_add, Nat.cast_one, add_div, add_zero] using hmn.add hinv
  have hpre (n j : ℕ) (hj : j < p n) : 0 ≤ W (z n) j := by
    have hj' : j ≤ m n := Nat.le_of_lt_succ hj
    change 0 ≤ walkPath (spliceIncrements (m n) (reversePrefix (m n) (α n)) (x n) (β n)) j
    rw [walkPath_splice_before _ _ _ _ _ hj', walkPath_reversePrefix _ hj']
    exact sub_nonneg.mpr ((lastWeakLadder_mem n (α n)).2.2.1 _ (Nat.sub_le _ _))
  let err n := d α n + d β n + |(x n : ℝ) / B n - r| + (p n : ℝ) / n
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa only [err, add_zero, Real.dist_eq] using
      ((hdα.add hdβ).add (tendsto_iff_dist_tendsto_zero.mp hx)).add hpn
  have hpost : ∀ᶠ n in atTop, ∀ j, p n ≤ j → j ≤ K * n →
      |(W (z n) j : ℝ) / B n - (r - (j : ℝ) / n)| ≤ err n := by
    filter_upwards [uniform_drift_bound hν ha K, hAn, hBn] with n hd ha₀ hb j hj hjK
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    have hw : W (z n) (p n + i) = W (α n) (m n) + x n + W (β n) i := by
      change walkPath (spliceIncrements (m n) (reversePrefix (m n) (α n)) (x n) (β n))
        (m n + 1 + i) = walkPath (α n) (m n) + x n + walkPath (β n) i
      rw [walkPath_splice_after, walkPath_reversePrefix _ (le_rfl : m n ≤ m n)]
      simp only [Nat.sub_self, walkPath_zero, sub_zero]
    rw [hw, Int.cast_add, Int.cast_add, add_div, add_div, Nat.cast_add, add_div]
    have h₁ := (abs_le.mp (hd (α n) (m n)
      ((hm n).trans (by simpa using Nat.mul_le_mul_right n hK)))).2
    have h₃ := abs_le.mp (le_refl |(x n : ℝ) / B n - r|)
    have h₄ : 0 ≤ (W (α n) (m n) : ℝ) / B n :=
      div_nonneg (by exact_mod_cast hα₀ n) hb.le
    have h₅ : 0 ≤ (m n : ℝ) / n := by positivity
    have h₆ : 0 ≤ (p n : ℝ) / n := by positivity
    have h₇ : 0 ≤ d α n := mul_nonneg (div_nonneg ha₀.le hb.le) dist_nonneg
    change _ ≤ d α n at h₁
    have hbeta := (show |(W (β n) i : ℝ) / B n + (i : ℝ) / n| ≤ d β n from
      hd (β n) i (by omega))
    have h₂ := abs_le.mp hbeta
    dsimp only [err]
    apply abs_le.mpr
    constructor <;> linarith [h₂.1, h₂.2, h₃.1, h₃.2]
  have hgood : ∀ᶠ n in atTop, ζ (z n) = (H n : ℕ∞) ∧ p n ≤ H n ∧ H n ≤ K * n ∧
        |(H n : ℝ) / n - r| ≤ err n + 1 / n := by
    have hsmall := (herr.add hinv).eventually_lt_const (by linarith : 0 + 0 < (K : ℝ) - r)
    filter_upwards [hn, hAn, hBn, hpn.eventually_lt_const (show 0 < r by linarith),
      hsmall, hpost] with n hn₀ ha₀ hb hp hsmall hpost
    have hKn : p n ≤ K * n := by
      have hh := hp.trans hrK
      have h := (div_lt_iff₀ (Nat.cast_pos.mpr hn₀ : (0 : ℝ) < n)).mp hh
      exact_mod_cast h.le
    have hneg : W (z n) (K * n) < 0 := by
      have h := (abs_le.mp (hpost (K * n) hKn le_rfl)).2
      rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn₀.ne')] at h
      have hd : (W (z n) (K * n) : ℝ) / B n < 0 := by
        linarith [show 0 ≤ (1 : ℝ) / n by positivity]
      rw [div_lt_iff₀ hb, zero_mul] at hd
      exact_mod_cast hd
    have hle : ζ (z n) ≤ (↑(K * n) : ℕ∞) :=
      hittingAfter_le_of_mem (by have : 0 < p n := Nat.succ_pos _; omega) hneg
    have hfin : ζ (z n) ≠ ⊤ := (hle.trans_lt (ENat.natCast_lt_top _)).ne
    obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.mp hfin
    have hH : (H n : ℕ∞) = ζ (z n) := by change (↑(ζ (z n)).toNat : ℕ∞) = _; simp [← hj]
    have hHn : H n ≤ K * n := ENat.natCast_le_natCast.mp (hH.trans_le hle)
    have hHp : p n ≤ H n := by
      have hhit := hittingAfter_mem_set_of_ne_top
        (u := fun i (ω : Increments) => W ω i) (s := Iio (0 : ℤ)) (n := 1) hfin
      change W (z n) (ζ (z n)).untopA < 0 at hhit
      rw [← hH] at hhit
      exact le_of_not_gt fun h => (not_lt_of_ge (hpre n _ h)) hhit
    have he : 0 ≤ err n := by
      have h₁ : 0 ≤ d α n := mul_nonneg (div_nonneg ha₀.le hb.le) dist_nonneg
      have h₂ : 0 ≤ d β n := mul_nonneg (div_nonneg ha₀.le hb.le) dist_nonneg
      dsimp only [err]
      positivity
    refine ⟨hH.symm, hHp, hHn, ?_⟩
    exact lifetime_of_prefix_and_descent hn₀ (Nat.succ_pos _) hb he hp.le
      (by linarith) (hpre n) hpost
  have hHlim : Tendsto (fun n => (H n : ℝ) / n) atTop (𝓝 r) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (by
      simpa only [add_zero] using herr.add hinv)
    filter_upwards [hgood] with n h using h.2.2.2
  have hℓlim : Tendsto (fun n => (ℓ n : ℝ) / n) atTop (𝓝 r) := by
    refine (by simpa only [sub_zero] using hHlim.sub hpn :
      Tendsto (fun n => (H n : ℝ) / n - (p n : ℝ) / n) atTop (𝓝 r)).congr' ?_
    filter_upwards [hgood] with n h
    dsimp only [ℓ]
    rw [Nat.cast_sub h.2.1, sub_div]
  let R : ℝ≥0 := K
  let s n : Icc (0 : ℝ) R :=
    ⟨min ((ℓ n : ℝ) / n) R, le_min (by positivity) R.coe_nonneg, min_le_right _ _⟩
  let q : Icc (0 : ℝ) R := ⟨r, by linarith, by exact_mod_cast hrK.le⟩
  have hs : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 (q : ℝ)) := by
    simpa only [s, q, min_eq_left (show r ≤ (R : ℝ) by exact_mod_cast hrK.le)] using
      hℓlim.min (tendsto_const_nhds (x := (R : ℝ)))
  have ht := tendsto_cutPath R hβ (r := q) (show (0 : ℝ) < r by linarith)
    (show r < (R : ℝ) by exact_mod_cast hrK) hs hgc
  have hpK : ∀ᶠ n in atTop, (m n : ℝ) / n ≤ (R : ℝ) :=
    (hmn.eventually_lt_const (show (0 : ℝ) < (R : ℝ) from by simpa [R] using hK₀)).mono
      fun _ h => h.le
  have hsmall (ε : ℝ) (hε : 0 < ε) := prefix_steps_small hα hmn hpK hc hA hε
  have hmax : ∀ᶠ n in atTop, -1 ≤ x n ∧
      (∀ j < m n, α n j ≤ x n) ∧ (∀ j < K * n, β n j ≤ x n) := by
    let C := 2 * (dist (g.restrict K) (DLoc.zero.restrict K) + 1) + 1
    have hscaleLim : Tendsto (fun n => a n / B n * max 1 C) atTop (𝓝 0) := by
      simpa only [B, LadderTimesAux.absCenter, zero_mul] using hAB.mul (tendsto_const_nhds (x := max 1 C))
    have hr₂ : 0 < r / 2 := by linarith
    filter_upwards [hAn, hBn, hx.eventually (Ioi_mem_nhds (show r / 2 < r by linarith)),
      hscaleLim.eventually_lt_const hr₂, suffix_steps_bound hβ,
      hc.eventually_lt_const (show (0 : ℝ) < 1 by norm_num), hsmall 1 one_pos]
      with n ha₀ hb hj hscale hβ₁ hc₁ hα₁
    have hpos : (0 : ℝ) < x n := (mul_pos hr₂ hb).trans ((lt_div_iff₀ hb).mp hj)
    have hcompare (y : ℤ) (hy : (y : ℝ) / a n ≤ max 1 C) : y ≤ x n := by
      have h₁ := mul_le_mul_of_nonneg_left hy (div_nonneg ha₀.le hb.le)
      have h₂ : a n / B n * ((y : ℝ) / a n) = y / B n := by field_simp [ha₀.ne', hb.ne']
      rw [h₂] at h₁
      exact_mod_cast (div_le_div_iff_of_pos_right hb).mp (h₁.trans (hscale.trans hj).le)
    refine ⟨by exact_mod_cast hpos.le.trans' (show (-1 : ℝ) ≤ 0 by norm_num), ?_, ?_⟩
    · intro j hj
      apply hcompare
      have h := hα₁ j hj
      rw [add_div] at h
      exact (show (α n j : ℝ) / a n ≤ 1 by linarith [div_nonneg zero_le_one ha₀.le]).trans
        (le_max_left _ _)
    · intro j hj
      apply hcompare
      exact (show (β n j : ℝ) / a n ≤ C by dsimp [C]; linarith [hβ₁ j hj]).trans (le_max_right _ _)
  have hcomp (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      (degreeVector a ν n k (firstPassagePlaneTree (z n))).1 = ((x n : ℝ) + 1) / B n ∧
      ∀ i : Fin k, |(degreeVector a ν n k (firstPassagePlaneTree (z n))).2 i -
        jumpRank i.val (cutPath R ((centeredWalkD n (a n) (b ν a n) (β n)).restrict R) (s n))|
        ≤ ε + 1 / a n := by
    filter_upwards [hn, hAn, hgood, hmax, hsmall ε hε] with n hn₀ ha₀ hh hx hpre
    have hℓ : ℓ n ≤ K * n := (Nat.sub_le _ _).trans hh.2.2.1
    have hrs : (ℓ n : ℝ) / n ≤ R := by
      apply (div_le_iff₀ (Nat.cast_pos.mpr hn₀)).mpr
      change (ℓ n : ℝ) ≤ (K : ℝ) * n
      exact_mod_cast hℓ
    have hs : s n = gridTime hrs := Subtype.ext (min_eq_left hrs)
    have hζ : ζ (z n) = (p n + ℓ n : ℕ) := by
      have hsum : p n + ℓ n = H n := Nat.add_sub_of_le hh.2.1
      simpa only [hsum] using hh.1
    have hrev (j : ℕ) (hj : j < m n) : reversedPrefix (m n) (α n) j = α n (m n - 1 - j) := by
      simp [reversedPrefix, hj]
    have hidx (j : ℕ) (hj : j < m n) : m n - 1 - j < m n := by omega
    rw [hs]
    exact degreeVector_splice hn₀ hrs ha₀ hε.le
      (fun j hj => by rw [hrev j hj]; exact hαskip _ _)
      (fun j _ => hβskip _ _) hx.1
      (fun j hj => by rw [hrev j hj]; exact hpre _ (hidx j hj))
      (fun j hj => by rw [hrev j hj]; exact hx.2.1 _ (hidx j hj))
      (fun j hj => hx.2.2 _ (hj.trans_le hℓ)) hζ
  rw [nhds_prod_eq]
  apply Tendsto.prodMk
  · have hlim := hx.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hB)
    simp only [add_zero, LadderTimesAux.absCenter] at hlim
    refine hlim.congr' ?_
    filter_upwards [hcomp 1 one_pos] with n hn
    change (x n : ℝ) / B n + 1 / B n = (degreeVector a ν n k (firstPassagePlaneTree (z n))).1
    rw [← add_div, hn.1]
  · apply tendsto_pi_nhds.mpr
    intro i
    have hlim := (lipschitz_jumpRank i.val).continuous.continuousAt.tendsto.comp ht
    rw [show jumpRank i.val (cutPath R (g.restrict R) q) =
      atomRank (jumpAtoms ⟨r, by linarith⟩ g) i.val from jumpRank_cutPath_eq_atomRank R g q i.val] at hlim
    let U n := (degreeVector a ν n k (firstPassagePlaneTree (z n))).2 i
    let V n := jumpRank i.val
      (cutPath R ((centeredWalkD n (a n) (b ν a n) (β n)).restrict R) (s n))
    have herror : Tendsto (fun n => U n - V n) atTop (𝓝 0) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      refine tendsto_order.mpr ⟨fun l hl => Eventually.of_forall fun _ => hl.trans_le dist_nonneg,
        fun ε hε => ?_⟩
      filter_upwards [hcomp (ε / 2) (half_pos hε),
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hA).eventually_lt_const (half_pos hε)]
        with n hn hAε
      simp only [Real.dist_eq, sub_zero, U, V]
      linarith [hn.2 i]
    change Tendsto U atTop _
    change Tendsto V atTop _ at hlim
    simpa only [zero_add, sub_add_cancel] using herror.add hlim

end Theorem6
end CriticalCauchyCondensation

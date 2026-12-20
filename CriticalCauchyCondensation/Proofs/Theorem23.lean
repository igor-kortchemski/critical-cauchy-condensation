module

public import CriticalCauchyCondensation.Defs
import CriticalCauchyCondensation.Proofs.Theorem30
import CriticalCauchyCondensation.Proofs.Corollary22
import CriticalCauchyCondensation.Proofs.Corollary22.Deterministic
import CriticalCauchyCondensation.Proofs.Theorem21
import CriticalCauchyCondensation.Proofs.Measurability
import BGW.Probability.RandomWalk.NegativeDriftPathTimeChangeAux
import BGW.Probability.TotalVariation.Discrete
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import all BGW.StableTrees.IndexOne.LadderTimesAuxCenter
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccTheorem23ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTheorem23GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTheorem23MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

open Theorem30

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Theorem23

-- Rotation reads the suffix, the forced jump, and finally the prefix of the original walk.
private theorem rotate_positions {n : ℕ} (hn : 0 < n) (ω : Increments)
    (hneg : W ω (n - 1) < -1) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ n - 1 ∧ W ω r ≤ W ω (n - 1) ∧
      (∀ j < n - r, Z n ω j = W ω (r + j) - W ω r) ∧
      (∀ j, n - r ≤ j → j ≤ n → Z n ω j = -1 - W ω r + W ω (j - (n - r))) := by
  let x := forcedBridge n ω
  let r := vervaatIndex x
  have hx : x.length = n := Corollary22.forced_length hn ω
  have hsum : x.sum = -1 := Corollary22.forced_sum hn ω
  obtain ⟨hr0, hrn, hmin, _⟩ := Corollary22.vervaat_properties x
    ⟨n, by omega, by omega, by rw [← hx, List.take_length, hsum]; decide⟩
  change 1 ≤ r at hr0
  change r ≤ x.length at hrn
  change ∀ j ≤ x.length, (x.take r).sum ≤ (x.take j).sum at hmin
  have hs (j : ℕ) (hj : j ≤ n - 1) : (x.take j).sum = W ω j :=
    Corollary22.forced_prefix_sum hn ω hj
  have hm := hmin (n - 1) (by omega)
  rw [hs _ le_rfl] at hm
  have hr : r ≤ n - 1 := by
    by_contra! h
    have he : r = n := by omega
    rw [show (x.take r).sum = -1 by rw [he, ← hx, List.take_length, hsum]] at hm
    omega
  rw [hs r hr] at hm
  have hz (i : ℕ) (hi : i < n) :
      zIncrements n ω i = if (i + r) % n < n - 1 then ω ((i + r) % n)
        else -1 - W ω (n - 1) := by
    change (x.rotate r)[i]?.getD 0 = _
    rw [List.getElem?_rotate (by omega), hx]
    exact Corollary22.forced_get hn ω (Nat.mod_lt _ hn)
  have hpre (j : ℕ) (hj : j < n - r) : Z n ω j = W ω (r + j) - W ω r := by
    induction j with
    | zero => simp [walkPath_zero]
    | succ j ih =>
      change walkPath (zIncrements n ω) (j + 1) = _
      have hprev : walkPath (zIncrements n ω) j = _ := ih (by omega)
      rw [walkPath_succ, hprev, hz j (by omega), Nat.mod_eq_of_lt (by omega),
        ite_eq_left (by omega), show r + (j + 1) = r + j + 1 by omega, add_comm j r]
      have hnext : W ω (r + j + 1) = W ω (r + j) + ω (r + j) := walkPath_succ ω (r + j)
      omega
  let p := n - r
  have hp : 0 < p := by dsimp [p]; omega
  have hpv : p - 1 + r = n - 1 := by dsimp [p]; omega
  have hbase : Z n ω p = -1 - W ω r := by
    have he : p - 1 + 1 = p := by omega
    have hprev : walkPath (zIncrements n ω) (p - 1) = _ := hpre (p - 1) (by omega)
    change walkPath (zIncrements n ω) p = _
    rw [← he, walkPath_succ, hprev, hz (p - 1) (by omega),
      hpv, Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega),
      show r + (p - 1) = n - 1 by omega]
    omega
  have hpost (k : ℕ) (hk : p + k ≤ n) : Z n ω (p + k) = -1 - W ω r + W ω k := by
    induction k with
    | zero => simpa [walkPath_zero] using hbase
    | succ k ih =>
      have he : p + k + r = n + k := by dsimp [p]; omega
      have hk' : k < n - 1 := by omega
      change walkPath (zIncrements n ω) (p + (k + 1)) = _
      have hprev : walkPath (zIncrements n ω) (p + k) = _ := ih (by omega)
      rw [← Nat.add_assoc, walkPath_succ, hprev, hz (p + k) (by omega),
        he, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : k < n), ite_eq_left hk']
      have hnext : W ω (k + 1) = W ω k + ω k := walkPath_succ ω k
      omega
  refine ⟨r, hr0, hr, hm, hpre, fun j hj hjn => ?_⟩
  simpa only [show p + (j - p) = j by omega] using hpost (j - p) (by omega)

-- Adapted from the time-change estimate in Theorem 30.
-- Align the limiting jump at time one with the sampled jump at time `1 + p / n`.
private theorem dist_path_of_prefix_on_interval {T : ℝ≥0} {n p : ℕ}
    (hn : 0 < n) (hp : 0 < p) (hT : 1 + (p : ℝ) / n < (T : ℝ))
    {w : ℕ → ℤ} (hw : w 0 = 0) (B r δ : ℝ) (hδ : 0 ≤ δ)
    (hpre : ∀ j < p, |(w j : ℝ) / B| ≤ δ)
    (hpost : ∀ j, p ≤ j → (j : ℝ) ≤ n * ((T : ℝ) - 1) →
      |(w j : ℝ) / B - (r - (j : ℝ) / n)| ≤ δ) :
    dist ((walkPathD n B w).restrict T) ((descent false r).restrict T) ≤
      δ + (p : ℝ) / n + 1 / n := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let c : ℝ := 1 + (p : ℝ) / n
  have hc : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  have hc' : |c - 1| = (p : ℝ) / n := by
    rw [show c - 1 = (p : ℝ) / n by dsimp [c]; ring, abs_of_nonneg (by positivity)]
  obtain ⟨σ, halign, hdisp⟩ :=
    exists_align_timeChange (hc.trans_lt hT) (zero_lt_one.trans_le hc) hT
  refine (dist_le_timeChange_cost _ _ σ).trans ?_
  let : Nonempty (Icc (0 : ℝ) (T : ℝ)) := ⟨⟨0, le_rfl, T.coe_nonneg⟩⟩
  refine max_le (ciSup_le fun t => ?_) (ciSup_le fun t => ?_)
  · rw [← hc']
    exact (hdisp t).trans (by rw [hc']; linarith [show 0 ≤ (1 : ℝ) / n by positivity])
  · let s := σ t
    let x := (n : ℝ) * ((s : ℝ) - 1)
    let j := ⌊x⌋₊
    have hcut : p ≤ j ↔ c ≤ (s : ℝ) := by
      rw [Nat.le_floor_iff' hp.ne']
      change (p : ℝ) ≤ (n : ℝ) * ((s : ℝ) - 1) ↔ _
      rw [mul_comm (n : ℝ), ← div_le_iff₀ hn']
      dsimp [c]
      constructor <;> intro h <;> linarith
    change dist ((walkPathD n B w).restrict T s) ((descent false r).restrict T t) ≤ _
    rw [walkPathD_eval_natFloor n B hw, descent_eval, Real.dist_eq]
    change |(w j : ℝ) / B - (if 1 ≤ (t : ℝ) then r - ((t : ℝ) - 1) else 0)| ≤ _
    by_cases ht : 1 ≤ (t : ℝ)
    · rw [ite_eq_left ht]
      have hcs := (halign t).mp ht
      have hs := hc.trans hcs
      have hx : 0 ≤ x := mul_nonneg hn'.le (sub_nonneg.mpr hs)
      have hj₁ : (j : ℝ) / n ≤ (s : ℝ) - 1 := by
        rw [div_le_iff₀ hn', mul_comm]
        exact Nat.floor_le hx
      have hj₂ : (s : ℝ) - 1 < (j : ℝ) / n + 1 / n := by
        rw [← add_div, lt_div_iff₀ hn', mul_comm]
        exact Nat.lt_floor_add_one _
      have hjT : (j : ℝ) ≤ n * ((T : ℝ) - 1) := (Nat.floor_le hx).trans
        (mul_le_mul_of_nonneg_left (by linarith [s.2.2]) hn'.le)
      have herr := hpost j (hcut.mpr hcs) hjT
      have ht' := abs_le.mp (hdisp t)
      rw [hc'] at ht'
      apply abs_le.mpr
      constructor <;> linarith [(abs_le.mp herr).1, (abs_le.mp herr).2]
    · rw [ite_eq_right ht, sub_zero]
      have hj := lt_of_not_ge (fun hj => ht ((halign t).mpr (hcut.mp hj)))
      exact (hpre j hj).trans (by
        have h₁ : 0 ≤ (p : ℝ) / n := by positivity
        have h₂ : 0 ≤ (1 : ℝ) / n := by positivity
        linarith)

private theorem distance_bound {n : ℕ} (hn : 0 < n) {B δ : ℝ}
    (hB : 0 < B) (hδ : 0 ≤ δ) (ω : Increments)
    (hneg : W ω (n - 1) < -1)
    (hd : ∀ j ≤ n - 1, |(W ω j : ℝ) / B + (j : ℝ) / n| ≤ δ) :
    dist ((walkPathD n B (Z n ω)).restrict 2) ((descent false 1).restrict 2) ≤
      6 * δ + 3 / n + 1 / B := by
  obtain ⟨r, hr0, hr, hmin, hpre, hpost⟩ := rotate_positions hn ω hneg
  let p := n - r
  have hp : 0 < p := by dsimp [p]; omega
  have hpn : p < n := by dsimp [p]; omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpr : (p : ℝ) + (r : ℝ) = n := by exact_mod_cast (show p + r = n by dsimp [p]; omega)
  have hm : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast (show n - 1 + 1 = n by omega)
  have hclock : (p : ℝ) / n ≤ 2 * δ + 1 / n := by
    have hcomp := div_le_div_of_nonneg_right (by exact_mod_cast hmin : (W ω r : ℝ) ≤ W ω (n - 1)) hB.le
    have hdiv := congrArg (fun x : ℝ => x / n) (show (p : ℝ) + r = (↑(n - 1 : ℕ) : ℝ) + 1 by linarith)
    simp only [add_div] at hdiv
    linarith [(abs_le.mp (hd r hr)).1, (abs_le.mp (hd (n - 1) le_rfl)).2]
  have hpre' (j : ℕ) (hj : j < p) :
      |(Z n ω j : ℝ) / B| ≤ 4 * δ + 1 / n + 1 / B := by
    have hjr : ((r + j : ℕ) : ℝ) = (r : ℝ) + j := by push_cast; rfl
    have hjp := div_le_div_of_nonneg_right (by exact_mod_cast hj.le : (j : ℝ) ≤ p) hnR.le
    have hj0 : 0 ≤ (j : ℝ) / n := by positivity
    have hb0 : 0 ≤ (1 : ℝ) / B := by positivity
    rw [hpre j hj, Int.cast_sub, sub_div]
    have h₁ := abs_le.mp (hd (r + j) (by dsimp [p] at hj; omega))
    rw [hjr, add_div] at h₁
    exact abs_le.mpr ⟨by linarith [(abs_le.mp (hd r hr)).2, h₁.1],
      by linarith [(abs_le.mp (hd r hr)).1, h₁.2]⟩
  have hpost' (j : ℕ) (hj : p ≤ j) (hjn : (j : ℝ) ≤ n * ((2 : ℝ) - 1)) :
      |(Z n ω j : ℝ) / B - (1 - (j : ℝ) / n)| ≤ 4 * δ + 1 / n + 1 / B := by
    have hjn' : j ≤ n := by exact_mod_cast (show (j : ℝ) ≤ n by linarith)
    have hdiff : ((j - p : ℕ) : ℝ) = (j : ℝ) - p := Nat.cast_sub hj
    have hsum := congrArg (fun x : ℝ => x / n) hpr
    rw [add_div, div_self hnR.ne'] at hsum
    have hh := abs_le.mp (hd (j - p) (by dsimp [p]; omega))
    rw [hdiff, sub_div] at hh
    rw [hpost j hj hjn', Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_one, add_div, sub_div, neg_div]
    have h₁ : 0 ≤ (1 : ℝ) / n := by positivity
    have h₂ : 0 ≤ (1 : ℝ) / B := by positivity
    exact abs_le.mpr ⟨by linarith [(abs_le.mp (hd r hr)).2, hh.1],
      by linarith [(abs_le.mp (hd r hr)).1, hh.2]⟩
  have ht : 1 + (p : ℝ) / n < ((2 : ℝ≥0) : ℝ) := by
    have h := (div_lt_one hnR).mpr (by exact_mod_cast hpn : (p : ℝ) < n)
    norm_num
    linarith
  have hpath := dist_path_of_prefix_on_interval hn hp ht (walkPath_zero _) B 1
    (4 * δ + 1 / n + 1 / B) (by positivity) hpre' hpost'
  exact hpath.trans (by linarith [show (3 : ℝ) / n = 3 * (1 / n) by ring])

private def prefixPath (n : ℕ) (B : ℝ) (x : Fin (n + 1) → ℤ) : D ((2 : ℝ≥0) : ℝ) ℝ :=
  (walkPathD n B (fun j => x ⟨min j n, Nat.lt_succ_of_le (min_le_right _ _)⟩)).restrict 2

private theorem prefixPath_eq (n : ℕ) (B : ℝ) {w : ℕ → ℤ} (hw : w 0 = 0) :
    prefixPath n B (fun i => w i) = (walkPathD n B w).restrict 2 := by
  ext t
  have ht : (t : ℝ) ≤ 2 := t.2.2
  have hj : ⌊(n : ℝ) * ((t : ℝ) - 1)⌋₊ ≤ n := by
    apply Nat.floor_le_of_le
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith)
  unfold prefixPath
  rw [walkPathD_eval_natFloor n B (by simpa only [min_eq_left (Nat.zero_le n)] using hw),
    walkPathD_eval_natFloor n B hw]
  change (w (min _ n) : ℝ) / B = _
  rw [min_eq_left hj]

private def forcedPath (ν : Measure ℤ) (a : ℕ → ℝ) (n : ℕ) (ω : Increments) : D ((2 : ℝ≥0) : ℝ) ℝ :=
  (walkPathD n |b ν a n| (Z n ω)).restrict 2

omit [IsProbabilityMeasure ν] in
private theorem measurable_forcedPath (n : ℕ) : Measurable (forcedPath ν a n) := by
  have he : forcedPath ν a n = prefixPath n |b ν a n| ∘
      (fun ω (i : Fin (n + 1)) => Z n ω i) := by
    funext ω
    exact (prefixPath_eq n _ (walkPath_zero _)).symm
  rw [he]
  exact (measurable_of_countable _).comp (measurable_Z_proof n)

omit [IsProbabilityMeasure ν] in
private theorem measurable_excursionPath (n : ℕ) :
    Measurable (fun ω => (walkPathD n |b ν a n| (W ω)).restrict 2) := by
  have he : (fun ω => (walkPathD n |b ν a n| (W ω)).restrict 2) =
      prefixPath n |b ν a n| ∘ (fun ω (i : Fin (n + 1)) => W ω i) := by
    funext ω
    exact (prefixPath_eq n _ (walkPath_zero _)).symm
  rw [he]
  exact (measurable_of_countable _).comp
    (Measurable.of_eval fun i => measurable_walkPath (i : ℕ))

private theorem forcedPath_inMeasure (hν : HX ν L) (ha : IsNorming ν a) :
    TendstoInMeasure (walkLaw ν) (forcedPath ν a) atTop
      (fun _ => (descent false 1).restrict 2) := by
  let B (n : ℕ) := |b ν a n|
  let d (n : ℕ) (ω : Increments) :=
    a n / B n * centeredRadius (ν := ν) (a := a) 1 n ω
  have hd := centeredRadius_scaled_inProbability hν ha 1
  change TendstoInMeasure (walkLaw ν) d atTop (fun _ => 0) at hd
  have hB : Tendsto B atTop atTop :=
    LadderTimesAux.absCenter_atTop (CauchyFunctionalLimit.indexOneStepLaw hν) hν.centered ha
  have hBinv : Tendsto (fun n => (1 : ℝ) / B n) atTop (𝓝 0) :=
    by simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hB
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  let e := min (ε / 20) (1 / 8)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have he8 : e ≤ 1 / 8 := min_le_right _ _
  have heε : 10 * e < ε := by linarith [min_le_left (ε / 20) (1 / 8 : ℝ)]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendstoInMeasure_iff_dist.mp hd) e he)
  · exact Eventually.of_forall fun _ => bot_le
  · filter_upwards [hB.eventually_gt_atTop 0, hBinv.eventually_lt_const he,
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const he,
      eventually_ge_atTop (2 : ℕ), uniform_drift_bound hν ha 1]
      with n hBn hBsmall hnsmall hn hdrift
    apply measure_mono
    intro ω hω
    by_contra hbad
    change ¬ e ≤ dist (d n ω) 0 at hbad
    have hde : d n ω ≤ e := (le_abs_self _).trans (by
      simpa only [Real.dist_eq, sub_zero] using (lt_of_not_ge hbad).le)
    have hu (j : ℕ) (hj : j ≤ n - 1) : |(W ω j : ℝ) / B n + (j : ℝ) / n| ≤ e :=
      (hdrift ω j (by simp only [one_mul]; omega)).trans hde
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hm : ((n - 1 : ℕ) : ℝ) / n = 1 - 1 / n := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_div, div_self hn'.ne']
    have hneg : W ω (n - 1) < -1 := by
      by_contra! hc
      have hc' := div_le_div_of_nonneg_right
        (by exact_mod_cast hc : (-1 : ℝ) ≤ W ω (n - 1)) hBn.le
      rw [neg_div] at hc'
      have h := (abs_le.mp (hu (n - 1) le_rfl)).2
      rw [hm] at h
      linarith
    have hdist := distance_bound (by omega : 0 < n) hBn he.le ω hneg hu
    change ε ≤ dist ((walkPathD n (B n) (Z n ω)).restrict 2) _ at hω
    have ht : 6 * e + 3 / (n : ℝ) + 1 / B n < ε := by
      rw [show (3 : ℝ) / n = 3 * (1 / n) by ring]
      linarith
    exact (not_lt_of_ge hω) (hdist.trans_lt ht)

end Theorem23

open Theorem23

/-- Theorem 23 (`thm:RW-local`). -/
theorem theorem23_excursion_path_proof (hν : HXLoc ν L) (ha : IsNorming ν a) :
    Weakly (fun n => (excursionLaw ν n).map
      (fun ω => (walkPathD n |b ν a n| (W ω)).restrict 2))
      (Measure.dirac ((descent false 1).restrict 2)) := by
  classical
  let : IsProbabilityMeasure (walkLaw ν) := isProbabilityMeasure_walkLaw_proof
  let lim : D ((2 : ℝ≥0) : ℝ) ℝ := (descent false 1).restrict 2
  let Q (n : ℕ) : ProbabilityMeasure (D ((2 : ℝ≥0) : ℝ) ℝ) :=
    ⟨(walkLaw ν).map (forcedPath ν a n),
      inferInstance⟩
  let R : ProbabilityMeasure (D ((2 : ℝ≥0) : ℝ) ℝ) := ⟨Measure.dirac lim, inferInstance⟩
  have hν' : HX ν L :=
    ⟨hν.skipFree, hν.integrable, hν.centered, hν.slow, Corollary22.tail_asymptotic hν⟩
  have hQ : Tendsto Q atTop (𝓝 R) := by
    have h := ((forcedPath_inMeasure hν' ha).tendstoInDistribution
      (fun n => (measurable_forcedPath n).aemeasurable)).tendsto
    have he : (walkLaw ν).map (fun _ => lim) = Measure.dirac lim := by
      rw [Measure.map_const, measure_univ, one_smul]
    have hR : (⟨(walkLaw ν).map (fun _ => lim), inferInstance⟩ :
        ProbabilityMeasure (D ((2 : ℝ≥0) : ℝ) ℝ)) = R := ProbabilityMeasure.toMeasure_injective he
    change Tendsto Q atTop (𝓝 ⟨(walkLaw ν).map (fun _ => lim), inferInstance⟩) at h
    rwa [hR] at h
  let event (n : ℕ) : Set Increments := {ω | ζ ω = n}
  let excursion (n : ℕ) := (excursionLaw ν n).map
    (fun ω => (walkPathD n |b ν a n| (W ω)).restrict 2)
  -- Total variation forces the conditioning event to have positive mass eventually.
  let p (n : ℕ) : Measure (D ((2 : ℝ≥0) : ℝ) ℝ) :=
    if walkLaw ν (event n) ≠ 0 then excursion n else (Q n).toMeasure
  let P (n : ℕ) : ProbabilityMeasure (D ((2 : ℝ≥0) : ℝ) ℝ) := ⟨p n, by
    dsimp only [p]
    split_ifs with h
    · exact (Measure.isProbabilityMeasure_map_iff (measurable_excursionPath n).aemeasurable).2
        (cond_isProbabilityMeasure h)
    · infer_instance⟩
  let m n := (excursionLaw ν n).map (fun ω (i : Fin (n + 1)) => W ω i)
  let q n := (walkLaw ν).map (fun ω (i : Fin (n + 1)) => Z n ω i)
  have htv : Tendsto (fun n => tvDist (m n) (q n)) atTop (𝓝 0) :=
    theorem21_excursion_tv_proof hν
  have hpos : ∀ᶠ n in atTop, walkLaw ν (event n) ≠ 0 := by
    filter_upwards [htv.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with n hn
    intro h
    have hm : m n = 0 := by
      change ((walkLaw ν)[|event n]).map _ = _
      rw [cond_eq_zero_of_meas_eq_zero h, Measure.map_zero]
    have : IsProbabilityMeasure (q n) := by dsimp [q]; infer_instance
    rw [hm, tvDist_zero_left, probReal_univ] at hn
    exact (lt_irrefl _ hn)
  have hmP : ∀ᶠ n in atTop, (P n).toMeasure =
      (excursionLaw ν n).map (fun ω => (walkPathD n |b ν a n| (W ω)).restrict 2) :=
    hpos.mono fun n hn => by
      change p n = excursion n
      exact ite_eq_left hn
  have htv' : Tendsto (fun n => tvDist (P n).toMeasure (Q n).toMeasure) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htv
    · exact Eventually.of_forall fun _ => tvDist_nonneg
    · filter_upwards [hmP] with n hn
      let F := prefixPath n |b ν a n|
      have hF : Measurable F := measurable_of_countable _
      have hW : Measurable (fun ω (i : Fin (n + 1)) => W ω i) :=
        Measurable.of_eval fun i => measurable_walkPath (i : ℕ)
      have hp : (P n).toMeasure = (m n).map F := by
        rw [hn, show (m n).map F = _ from Measure.map_map hF hW]
        congr 1
        funext ω
        exact (prefixPath_eq n _ (walkPath_zero _)).symm
      have hq : (Q n).toMeasure = (q n).map F := by
        change (walkLaw ν).map (forcedPath ν a n) = _
        rw [show (q n).map F = _ from Measure.map_map hF (measurable_Z_proof n)]
        congr 1
        funext ω
        exact (prefixPath_eq n _ (walkPath_zero _)).symm
      rw [hp, hq]
      let : IsFiniteMeasure (excursionLaw ν n) := by
        unfold excursionLaw
        infer_instance
      let : IsFiniteMeasure (m n) := Measure.isFiniteMeasure_map _ _
      let : IsFiniteMeasure (q n) := Measure.isFiniteMeasure_map _ _
      exact BGW.Probability.TotalVariation.tvDist_map_le _ _ _ hF
  have hP := weakly_transfer_tv P Q (fun _ => id) (fun _ => measurable_id) R htv'
    (by simpa only [Weakly, Measure.map_id] using
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ)
  intro f
  apply (hP f).congr'
  filter_upwards [hmP] with n hn
  rw [Measure.map_id, hn]

end CriticalCauchyCondensation

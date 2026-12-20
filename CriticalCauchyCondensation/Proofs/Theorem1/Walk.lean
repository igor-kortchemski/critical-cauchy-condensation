module

public import CriticalCauchyCondensation.Proofs.Theorem1.Degree
import CriticalCauchyCondensation.Proofs.Theorem21
import CriticalCauchyCondensation.Proofs.Theorem30
import all BGW.StableTrees.IndexOne.LadderTimesAuxCenter

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccTheorem1WalkListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTheorem1WalkGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTheorem1WalkMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

open Theorem30

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Theorem1

@[expose] def pathGood {n : ℕ} (B δ : ℝ) : Set (Fin (n + 1) → ℤ) := {w |
  ∃ i : Fin n,
    |((w i.succ - w i.castSucc : ℤ) + 2 : ℝ) / B - 1| ≤ δ ∧
    (∀ p q : Fin (n + 1), p ≤ q → q ≤ i.castSucc →
      w q - w p ≤ ⌊δ * B⌋) ∧
    (∀ p q : Fin (n + 1), i.castSucc < p → p ≤ q → q.val < n →
      w q - w p ≤ ⌊δ * B⌋)}

private theorem forcedBridge_sum_take {n : ℕ} (hn : 0 < n) (ω : Increments) {k : ℕ}
    (hk : k ≤ n - 1) : ((forcedBridge n ω).take k).sum = W ω k := by
  rw [forcedBridge, ite_eq_right hn.ne', List.take_append_of_le_length (by simpa using hk)]
  rw [CriticalCauchyCondensation.Theorem21.sum_take_ofFn]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk := Finset.mem_range.mp hj
  simp [show j < n - 1 by omega]

private theorem forcedBridge_sum {n : ℕ} (hn : 0 < n) (ω : Increments) :
    (forcedBridge n ω).sum = -1 := by
  have ht := forcedBridge_sum_take hn ω (k := n - 1) le_rfl
  rw [forcedBridge, ite_eq_right hn.ne', List.take_append_of_le_length (by simp),
    List.take_of_length_le (by simp)] at ht
  rw [forcedBridge, ite_eq_right hn.ne', List.sum_append, ht, List.sum_singleton]
  omega

private theorem Z_eq_sum_take (n : ℕ) (ω : Increments) (k : ℕ) :
    Z n ω k = (((forcedBridge n ω).rotate (vervaatIndex (forcedBridge n ω))).take k).sum := by
  exact CriticalCauchyCondensation.Theorem21.walkPath_word _ _

private theorem forced_rotation {n : ℕ} (hn : 0 < n) (ω : Increments) :
    ∃ i : Fin n, ∃ r : ℕ, r + i.val = n - 1 ∧
      (∀ k ≤ i.val, Z n ω k = W ω (r + k) - W ω r) ∧
      (∀ k, i.val < k → k ≤ n → Z n ω k = -1 - W ω r + W ω (k - (i.val + 1))) := by
  let x := forcedBridge n ω
  let r := vervaatIndex x % x.length
  have hx : x.length = n := forcedBridge_length n ω
  have hr : r < n := by rw [← hx]; exact Nat.mod_lt _ (hx ▸ hn)
  let i : Fin n := ⟨n - 1 - r, by omega⟩
  have hri : r + i.val = n - 1 := by dsimp [i]; omega
  have hsplit : x.rotate (vervaatIndex x) = x.drop r ++ x.take r := by
    rw [← List.rotate_mod, List.rotate_eq_drop_append_take (by omega : r ≤ x.length)]
  have hlen : (x.drop r).length = i.val + 1 := by rw [List.length_drop, hx]; omega
  have htake {k : ℕ} (hk : k ≤ n - 1) : (x.take k).sum = W ω k :=
    forcedBridge_sum_take hn ω hk
  have hsum : (x.drop r).sum = -1 - W ω r := by
    have H := congrArg List.sum (List.take_append_drop r x)
    rw [List.sum_append, forcedBridge_sum hn ω, htake (by omega)] at H
    omega
  refine ⟨i, r, hri, ?_, ?_⟩
  · intro k hk
    have H := htake (k := r + k) (by omega)
    rw [List.take_add, List.sum_append, htake (by omega)] at H
    rw [Z_eq_sum_take n ω k, ← show x = forcedBridge n ω by rfl, hsplit,
      List.take_append_of_le_length (by omega)]
    omega
  · intro k hik hk
    have hkr : k - (i.val + 1) ≤ r := by omega
    rw [Z_eq_sum_take n ω k, ← show x = forcedBridge n ω by rfl, hsplit,
      List.take_append, List.take_of_length_le (by omega), hlen,
      List.take_take, Nat.min_eq_left hkr, List.sum_append, hsum, htake (by omega)]

private theorem rotation_good {n : ℕ} (hn : 0 < n) (ω : Increments)
    {B δ η : ℝ} (hB : 0 < B) (hη : η + η ≤ δ)
    (herr : ∀ j ≤ n, |(W ω j : ℝ) / B + (j : ℝ) / n| ≤ η)
    (hend : |(1 - (W ω (n - 1) : ℝ)) / B - 1| ≤ δ) :
    (fun i : Fin (n + 1) => Z n ω i) ∈ pathGood B δ := by
  obtain ⟨i, r, hri, hl, hr⟩ := forced_rotation hn ω
  have hin : i.val + 1 ≤ n := i.isLt
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hdraw (p q : ℕ) (hpq : p ≤ q) (hq : q ≤ n) :
      W ω q - W ω p ≤ ⌊δ * B⌋ := by
    apply Int.le_floor.mpr
    push_cast
    have hp := (abs_le.mp (herr p (hpq.trans hq))).1
    have hq' := (abs_le.mp (herr q hq)).2
    have hle : (p : ℝ) / n ≤ (q : ℝ) / n := by gcongr
    apply (div_le_iff₀ hB).mp
    rw [sub_div]
    linarith
  refine ⟨i, ?_, ?_, ?_⟩
  · change |((Z n ω (i.val + 1) - Z n ω i.val : ℤ) + 2 : ℝ) / B - 1| ≤ δ
    rw [hr (i.val + 1) (by omega) hin, hl i le_rfl, hri, Nat.sub_self]
    rw [show W ω 0 = 0 from walkPath_zero ω]
    push_cast
    convert hend using 3
    ring
  · intro p q hpq hq
    change p.val ≤ q.val at hpq
    change q.val ≤ i.val at hq
    change Z n ω q.val - Z n ω p.val ≤ _
    rw [hl _ hq, hl _ (hpq.trans hq)]
    have H := hdraw (r + p.val) (r + q.val) (by omega) (by omega)
    omega
  · intro p q hp hpq hq
    change i.val < p.val at hp
    change p.val ≤ q.val at hpq
    change Z n ω q.val - Z n ω p.val ≤ _
    rw [hr _ (by omega) (by omega), hr _ hp (by omega)]
    have H := hdraw (p.val - (i.val + 1)) (q.val - (i.val + 1)) (by omega) (by omega)
    omega

theorem tendsto_bad_forced_path (hx : HX ν L) (ha : IsNorming ν a) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => (walkLaw ν).real ((fun i : Increments => fun j : Fin (n + 1) =>
      Z n i j) ⁻¹' (pathGood |b ν a n| δ)ᶜ)) atTop (𝓝 0) := by
  let B (n : ℕ) := |b ν a n|
  let R (n : ℕ) (ω : Increments) := a n / B n * centeredRadius (ν := ν) (a := a) 1 n ω
  let : IsProbabilityMeasure (walkLaw ν) := isProbabilityMeasure_walkLaw_proof
  have htail := (tendstoInMeasure_iff_dist.mp (centeredRadius_scaled_inProbability hx ha 1))
    (δ / 2) (by positivity)
  have htail' : Tendsto (fun n => (walkLaw ν).real {ω | δ / 2 ≤ dist (R n ω) 0})
      atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (f := fun n =>
      (walkLaw ν) {ω | δ / 2 ≤ dist (R n ω) 0}) (fun _ => measure_ne_top _ _)).2 htail
  have hB : Tendsto B atTop atTop :=
    LadderTimesAux.absCenter_atTop (CauchyFunctionalLimit.indexOneStepLaw hx) hx.centered ha
  have hsum := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hB).add
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ htail'
  filter_upwards [uniform_drift_bound hx ha 1, hB.eventually_gt_atTop 0,
    hsum.eventually (Iio_mem_nhds (show (0 : ℝ) + 0 < δ / 2 by rw [zero_add]; exact half_pos hδ)), eventually_gt_atTop (0 : ℕ)]
    with n huni hb hs hn
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  by_contra! h
  have h' : dist (R n ω) 0 < δ / 2 := lt_of_not_ge h
  have hR : R n ω ≤ δ / 2 := (le_abs_self _).trans (by simpa [Real.dist_eq] using h'.le)
  have herr : ∀ j ≤ n, |(W ω j : ℝ) / B n + (j : ℝ) / n| ≤ δ / 2 := fun j hj =>
    (huni ω j (by simpa using hj)).trans hR
  apply hω
  apply rotation_good hn ω hb (by linarith : δ / 2 + δ / 2 ≤ δ) herr
  have he := herr (n - 1) (Nat.sub_le _ _)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_div, div_self hn'] at he
  rw [sub_div]
  change 1 / B n + 1 / (n : ℝ) < δ / 2 at hs
  have := (abs_le.mp he)
  have h1 : 0 ≤ 1 / B n := by positivity
  have h2 : 0 ≤ 1 / (n : ℝ) := by positivity
  exact abs_le.mpr ⟨by linarith [this.2], by linarith [this.1]⟩

end Theorem1

end CriticalCauchyCondensation

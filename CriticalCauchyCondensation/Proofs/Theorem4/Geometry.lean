module

public import CriticalCauchyCondensation.Defs
import CriticalCauchyCondensation.Proofs.Theorem1.Geometry
import CriticalCauchyCondensation.Proofs.Theorem1
import all BGW.Looptrees.TailTreeMaximum
import all BGW.Looptrees.TailTreeMaximumAux4
import all BGW.Probability.RandomWalk.WienerHopf

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccTheorem4GeometryListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTheorem4GeometryGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTheorem4GeometryMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Theorem4

/-- Reverse the walk up to its last weak ladder epoch, then splice in the jump and suffix. -/
@[expose] def reversedSplice (n : ℕ) (α β : Increments) (x : ℤ) : Increments :=
  let k := I n α
  spliceIncrements k (fun i => α (if i < k then k - 1 - i else i)) x β

-- The two blocks have small upward oscillation up to the first passage.
theorem splice_dist_circle {n K : ℕ} (hn : 0 < n) {B r e : ℝ}
    (hB : 0 < B) (he : 0 < e) (he' : e ≤ 1 / 12)
    (hr : 1 ≤ r) (hrK : r + 1 ≤ (K : ℝ)) (hsmall : 1 / (n : ℝ) < e) (hmesh : 1 / B ≤ e)
    (α β : Increments) (x : ℤ)
    (hk : (I n α : ℝ) / n < e) (hx : |(x : ℝ) / B - r| < e)
    (hα : ∀ j ≤ n, |(W α j : ℝ) / B + (j : ℝ) / n| ≤ e)
    (hβ : ∀ j ≤ K * n, |(W β j : ℝ) / B + (j : ℝ) / n| ≤ e)
    (hskip : ∀ j, -1 ≤ reversedSplice n α β x j)
    (hH : ((firstPassagePlaneTree
      (reversedSplice n α β x)).treeHeight : ℝ) ≤ e * B) :
    dist (scaledLoop (1 / B) (firstPassagePlaneTree
      (reversedSplice n α β x))) (circleGH r) ≤ 12 * e := by
  let k := I n α
  let σ := spliceIncrements k (reversePrefix k α) x β
  let t := firstPassagePlaneTree σ
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpn : ((k + 1 : ℕ) : ℝ) / n < 2 * e := by
    rw [Nat.cast_add, Nat.cast_one, add_div]
    exact (add_lt_add hk hsmall).trans_eq (by ring)
  have hk' : k ≤ n := (lastWeakLadder_mem n α).1
  have hpre (j : ℕ) (hj : j ≤ k) : W σ j = W α k - W α (k - j) :=
    (walkPath_splice_before k j _ _ _ hj).trans (walkPath_reversePrefix α hj)
  have hpost (j : ℕ) : W σ (k + 1 + j) = W α k + x + W β j := by
    rw [show W σ (k + 1 + j) = _ from walkPath_splice_after k j _ _ _]
    rw [walkPath_reversePrefix α (show k ≤ k from le_rfl), Nat.sub_self, walkPath_zero, sub_zero]
  have hnonneg (j : ℕ) (hj : j ≤ k) : 0 ≤ W σ j := by
    rw [hpre j hj, sub_nonneg]
    exact (lastWeakLadder_mem n α).2.2.1 _ (Nat.sub_le _ _)
  have hKn : k + 1 ≤ K * n := by
    have hK : 2 * e < (K : ℝ) := by linarith
    have h' := (div_lt_iff₀ hn').mp (hpn.trans hK)
    exact (by exact_mod_cast h' : k + 1 < K * n).le
  let j := K * n - (k + 1)
  have hj : k + 1 + j = K * n := Nat.add_sub_of_le hKn
  have hjr : ((k + 1 : ℕ) : ℝ) / n + (j : ℝ) / n = K := by
    rw [← add_div, ← Nat.cast_add, hj, Nat.cast_mul, mul_div_cancel_right₀ _ hn'.ne']
  have hneg : W σ (K * n) < 0 := by
    rw [← hj, hpost]
    have h₁ := (abs_le.mp (hα k hk')).2
    have h₂ := (abs_le.mp (hβ j (Nat.sub_le _ _))).2
    have h₃ := (abs_lt.mp hx).2
    have h₄ : 0 ≤ (k : ℝ) / n := by positivity
    have hh : ((W α k + x + W β j : ℤ) : ℝ) / B < 0 := by
      push_cast
      rw [add_div, add_div]
      linarith
    have hh' := (div_lt_iff₀ hB).mp hh
    rw [zero_mul] at hh'
    exact_mod_cast hh'
  have hhit : ζ σ ≤ ((K * n : ℕ) : ℕ∞) :=
    hittingAfter_le_of_mem (by omega : 1 ≤ K * n) hneg
  have hfin : ζ σ ≠ ⊤ := (hhit.trans_lt (ENat.natCast_lt_top _)).ne
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
  have hklt : k < m := by
    by_contra! hmk
    have hmem := hittingAfter_mem_set_of_ne_top
      (u := fun i (ω : Increments) => W ω i) (s := Iio (0 : ℤ)) (n := 1) (ω := σ) hfin
    change W σ (ζ σ).untopA < 0 at hmem
    rw [← hm] at hmem
    exact (not_lt_of_ge (hnonneg m hmk)) hmem
  have hs : t.size = m := size_firstPassagePlaneTree hm.symm (fun j _ => hskip j)
  have hcode : (List.range t.size).map σ = t.increments := by
    rw [hs]
    exact (increments_firstPassagePlaneTree hm.symm (fun j _ => hskip j)).symm
  have htK : t.size ≤ K * n := by
    rw [hs]
    rw [← hm, ENat.natCast_le_natCast] at hhit
    exact hhit
  have hW {j : ℕ} (hj : j ≤ t.size) : W σ j = t.lukasiewicz j :=
    TailTreeMaximumGeometry.walkPath_eq_sum_take_tailTreeMaximum hcode hj
  let i : Fin t.size := ⟨k, hs.symm ▸ hklt⟩
  have hL (p q : ℕ) (hpq : p ≤ q) (hq : q ≤ i.val) :
      t.lukasiewicz q - t.lukasiewicz p ≤ ⌊2 * e * B⌋ := by
    change q ≤ k at hq
    have hp := hpq.trans hq
    rw [Int.le_floor, ← hW (hq.trans i.isLt.le), ← hW (hp.trans i.isLt.le),
      hpre q hq, hpre p hp]
    have h₁ := (abs_le.mp (hα (k - p) ((Nat.sub_le _ _).trans hk'))).2
    have h₂ := (abs_le.mp (hα (k - q) ((Nat.sub_le _ _).trans hk'))).1
    have h₃ : ((k - q : ℕ) : ℝ) / n ≤ ((k - p : ℕ) : ℝ) / n :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_left hpq k)) hn'.le
    apply (div_le_iff₀ hB).mp
    push_cast
    rw [sub_div, sub_div, sub_div]
    linarith
  have hR (p q : ℕ) (hp : i.val < p) (hpq : p ≤ q) (hq : q < t.size) :
      t.lukasiewicz q - t.lukasiewicz p ≤ ⌊2 * e * B⌋ := by
    change k < p at hp
    obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hp)
    obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ q by omega)
    rw [Int.le_floor, ← hW hq.le, ← hW (hpq.trans hq.le), hpost, hpost]
    have h₁ := (abs_le.mp (hβ q' (by omega))).2
    have h₂ := (abs_le.mp (hβ p' (by omega))).1
    have h₃ : (p' : ℝ) / n ≤ (q' : ℝ) / n :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hn'.le
    apply (div_le_iff₀ hB).mp
    push_cast
    rw [sub_div, add_div, add_div, add_div, add_div]
    linarith
  let c : Ioi (0 : ℝ) := ⟨1 / B, one_div_pos.mpr hB⟩
  have hd := Theorem1.dist_scaledLoop_circle_le t i c
    (Int.floor_nonneg.mpr (by positivity : 0 ≤ 2 * e * B)) hL hR
  have hjump : t.lukasiewicz (i.val + 1) - t.lukasiewicz i = x := by
    rw [← hW i.isLt, ← hW i.isLt.le]
    change W σ (k + 1) - W σ k = x
    rw [show W σ (k + 1) = W σ k + σ k from walkPath_succ σ k, add_sub_cancel_left]
    exact spliceIncrements_apply_self k _ _ _
  have hc := Theorem1.childCount_eq_jump t i
  rw [hjump] at hc
  have hc' : (childCount t (t.dfsEquiv i).1 : ℝ) + 1 = (x : ℝ) + 2 := by exact_mod_cast hc
  rw [hc'] at hd
  change dist (scaledLoop (1 / B) t) (circleGH (1 / B * ((x : ℝ) + 2))) ≤ _ at hd
  have hfloor := Int.floor_le (2 * e * B)
  have hbound : dist (scaledLoop (1 / B) t) (circleGH (1 / B * ((x : ℝ) + 2))) ≤
      17 / 2 * e := by
    apply hd.trans
    change 1 / B * (2 * (t.treeHeight : ℝ) + 3 * (⌊2 * e * B⌋ : ℝ) + 1 / 2) ≤ _
    rw [one_div_mul_eq_div, div_le_iff₀ hB]
    have hmesh' := (div_le_iff₀ hB).mp hmesh
    change (t.treeHeight : ℝ) ≤ e * B at hH
    linarith
  have hcircle := lipschitzWith_circleGH.dist_le_mul (1 / B * ((x : ℝ) + 2)) r
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at hcircle
  have hcircle' : dist (circleGH (1 / B * ((x : ℝ) + 2))) (circleGH r) ≤ 3 * e := by
    apply hcircle.trans
    rw [show 1 / B * ((x : ℝ) + 2) - r = ((x : ℝ) / B - r) + 2 * (1 / B) by ring]
    have h := abs_add_le ((x : ℝ) / B - r) (2 * (1 / B))
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * (1 / B))] at h
    linarith
  change dist (scaledLoop (1 / B) t) (circleGH r) ≤ _
  exact (dist_triangle _ (circleGH (1 / B * ((x : ℝ) + 2))) _).trans
    ((add_le_add hbound hcircle').trans (by linarith))

end Theorem4
end CriticalCauchyCondensation

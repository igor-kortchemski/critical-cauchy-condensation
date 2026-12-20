module

public import CriticalCauchyCondensation.Defs

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccCorollary22DeterministicListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccCorollary22DeterministicGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccCorollary22DeterministicMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Corollary22

/-- The defining properties of the first minimizing positive prefix, with strictness before it. -/
lemma vervaat_properties (x : List ℤ)
    (hx : ∃ j, 1 ≤ j ∧ j ≤ x.length ∧ (x.take j).sum < 0) :
    1 ≤ vervaatIndex x ∧ vervaatIndex x ≤ x.length ∧
      (∀ j ≤ x.length, (x.take (vervaatIndex x)).sum ≤ (x.take j).sum) ∧
      ∀ j < vervaatIndex x, (x.take (vervaatIndex x)).sum + 1 ≤ (x.take j).sum := by
  classical
  have hspec : 1 ≤ vervaatIndex x ∧ vervaatIndex x ≤ x.length ∧
      ∀ j, 1 ≤ j → j ≤ x.length → (x.take (vervaatIndex x)).sum ≤ (x.take j).sum := by
    apply Nat.sInf_mem (s := {i | 1 ≤ i ∧ i ≤ x.length ∧
      ∀ j, 1 ≤ j → j ≤ x.length → (x.take i).sum ≤ (x.take j).sum})
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 x.length)
      (fun j => (x.take j).sum) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by
        obtain ⟨j, hj, hjlen, _⟩ := hx
        omega⟩⟩
    exact ⟨i, (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2,
      fun j hj hj' => hmin j (Finset.mem_Icc.mpr ⟨hj, hj'⟩)⟩
  obtain ⟨hr0, hrlen, hrmin⟩ := hspec
  obtain ⟨j, hj0, hjlen, hjneg⟩ := hx
  have hrneg : (x.take (vervaatIndex x)).sum < 0 := (hrmin j hj0 hjlen).trans_lt hjneg
  have hmin (j : ℕ) (hj : j ≤ x.length) :
      (x.take (vervaatIndex x)).sum ≤ (x.take j).sum := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa using hrneg.le
    · exact hrmin j hj0 hj
  refine ⟨hr0, hrlen, hmin, fun j hj => ?_⟩
  have hle := hmin j (hj.le.trans hrlen)
  have hne : (x.take (vervaatIndex x)).sum ≠ (x.take j).sum := by
    intro heq
    have hj0 : 1 ≤ j := by
      by_contra! h
      have hjz : j = 0 := by omega
      simp [hjz] at heq
      omega
    have hrj : vervaatIndex x ≤ j := Nat.sInf_le
      ⟨hj0, hj.le.trans hrlen, fun k hk hk' => heq ▸ hrmin k hk hk'⟩
    omega
  omega

theorem forced_length {n : ℕ} (hn : 0 < n) (ω : Increments) :
    (forcedBridge n ω).length = n := by
  simp [forcedBridge, hn.ne', Nat.sub_add_cancel (show 1 ≤ n by omega)]

theorem forced_prefix_sum {n : ℕ} (hn : 0 < n) (ω : Increments)
    {j : ℕ} (hj : j ≤ n - 1) : ((forcedBridge n ω).take j).sum = walkPath ω j := by
  let ds := List.ofFn (fun i : Fin (n - 1) => ω i)
  have he : ds.take j = List.ofFn (fun i : Fin j => ω i) := by
    apply List.ext_getElem (by simp [ds, Nat.min_eq_left hj])
    intro i hi hi'
    simp [ds]
  have hlen : j ≤ ds.length := by simpa [ds] using hj
  rw [show forcedBridge n ω = ds ++ [-1 - walkPath ω (n - 1)] by simp [forcedBridge, hn.ne', ds],
    List.take_append_of_le_length hlen, he, List.sum_ofFn, Fin.sum_univ_eq_sum_range]
  rfl

theorem forced_sum {n : ℕ} (hn : 0 < n) (ω : Increments) :
    (forcedBridge n ω).sum = -1 := by
  have hp := forced_prefix_sum hn ω (j := n - 1) le_rfl
  simp [forcedBridge, hn.ne', W] at hp ⊢
  omega

theorem forced_get {n : ℕ} (hn : 0 < n) (ω : Increments)
    {j : ℕ} (hj : j < n) :
    (forcedBridge n ω)[j]?.getD 0 = if j < n - 1 then ω j else -1 - walkPath ω (n - 1) := by
  let ds := List.ofFn (fun i : Fin (n - 1) => ω i)
  have hlen : ds.length = n - 1 := by simp [ds]
  rw [show forcedBridge n ω = ds ++ [-1 - walkPath ω (n - 1)] by simp [forcedBridge, hn.ne', ds]]
  split
  · rename_i h
    have h' : j < ds.length := hlen ▸ h
    rw [List.getElem?_append_left h', List.getElem?_eq_getElem h', Option.getD_some]
    simp [ds]
  · rename_i h
    have h' : ds.length ≤ j := by omega
    rw [List.getElem?_append_right h']
    simp [show j - ds.length = 0 by omega]

private theorem reversed_path (m : ℕ) (ω : Increments) {j : ℕ} (hj : j ≤ m) :
    walkPath (reverseIncrements m ω) j = walkPath ω m - walkPath ω (m - j) := by
  induction j with
  | zero => simp [walkPath_zero]
  | succ j ih =>
    rw [walkPath_succ, ih (by omega), reverseIncrements, ite_eq_left (by omega),
      show m - 1 - j = m - (j + 1) by omega]
    have h := walkPath_succ ω (m - (j + 1))
    rw [show m - (j + 1) + 1 = m - j by omega] at h
    omega

private theorem firstMaxJump_eq {n v : ℕ} {u : Increments} (hv : v < n)
    (hmax : ∀ i < n, u i ≤ u v) (hbefore : ∀ i < v, u i < u v) :
    firstMaxJump n u = v := by
  have hmem : v ∈ {j | j < n ∧ ∀ i < n, u i ≤ u j} := ⟨hv, hmax⟩
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_of_not_gt
  intro hlt
  have hs := Nat.sInf_mem ⟨v, hmem⟩
  exact (not_lt_of_ge (hs.2 v hv)) (hbefore _ hlt)

theorem reversed_prefix {n : ℕ} (hn : 0 < n) {ω : Increments}
    (hE : ω ∈ uniqueForcedJump n) :
    Vz n ω = hatI n ω ∧ ∀ i ≤ Vz n ω, Z n ω (Vz n ω) - Z n ω (Vz n ω - i) = hatW n ω i := by
  let m := n - 1
  change ∀ i < m, ω i < -1 - walkPath ω m at hE
  by_cases hm : m = 0
  · have hn1 : n = 1 := by dsimp [m] at hm; omega
    subst n
    have hv : Vz 1 ω = 0 := firstMaxJump_eq (by decide)
      (fun i hi => by rw [show i = 0 by omega]) (fun i hi => by omega)
    have hI : hatI 1 ω = 0 := Nat.eq_zero_of_le_zero ((lastWeakLadder_mem _ _).1)
    rw [hv, hI]
    simp [walkPath_zero]
  let x := forcedBridge n ω
  let r := vervaatIndex x
  have hx : x.length = n := forced_length hn ω
  have hsum : x.sum = -1 := forced_sum hn ω
  obtain ⟨hr0, hrn, hmin, hstrict⟩ := vervaat_properties x
    ⟨n, by omega, by omega, by rw [← hx, List.take_length, hsum]; decide⟩
  change 1 ≤ r at hr0
  change r ≤ x.length at hrn
  change ∀ j ≤ x.length, (x.take r).sum ≤ (x.take j).sum at hmin
  change ∀ j < r, (x.take r).sum + 1 ≤ (x.take j).sum at hstrict
  have hn' : n = m + 1 := by dsimp [m]; omega
  have hp (j : ℕ) (hj : j ≤ m) : (x.take j).sum = walkPath ω j := forced_prefix_sum hn ω hj
  have hrm : r ≤ m := by
    by_contra! h
    have hre : r = n := by omega
    have hneg : (x.take r).sum = -1 := by rw [hre, ← hx, List.take_length, hsum]
    have hw (j : ℕ) (hj : j ≤ m) : 0 ≤ walkPath ω j := by
      have hh := hstrict j (by omega)
      rw [hneg, hp j hj] at hh
      omega
    have hzero := hw 1 (by omega)
    have hw1 := walkPath_succ ω 0
    simp only [walkPath_zero, zero_add] at hw1
    change walkPath ω 1 = ω 0 at hw1
    rw [hw1] at hzero
    have hfirst := hE 0 (by omega)
    have hlast := hw m le_rfl
    omega
  let v := m - r
  have hrv : r + v = m := by dsimp [v]; omega
  have hz (i : ℕ) (hi : i < n) :
      zIncrements n ω i = if (i + r) % n < m then ω ((i + r) % n) else -1 - walkPath ω m := by
    change (x.rotate r)[i]?.getD 0 = _
    rw [List.getElem?_rotate (by omega), hx]
    exact forced_get hn ω (Nat.mod_lt _ hn)
  have hv : v < n := by omega
  have hvF : zIncrements n ω v = -1 - walkPath ω m := by
    rw [hz v hv, add_comm v r, hrv, Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega)]
  have hvz : Vz n ω = v := by
    apply firstMaxJump_eq hv
    · intro i hi
      rw [hvF, hz i hi]
      split
      · exact (hE _ (by assumption)).le
      · exact le_rfl
    · intro i hi
      rw [hvF, hz i (hi.trans hv), Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
      exact hE _ (by omega)
  have hI : hatI n ω = v := by
    apply lastWeakLadder_eq_iff.mpr
    refine ⟨by omega, ?_, ?_⟩
    · intro j hj
      rw [reversed_path m ω (by omega), reversed_path m ω (by omega)]
      have hh := hmin (m - j) (by omega)
      rw [hp r hrm, hp (m - j) (by omega)] at hh
      rw [show m - v = r by omega]
      omega
    · intro j hj hjv
      rw [reversed_path m ω hj, reversed_path m ω (by omega)]
      have hh := hstrict (m - j) (by omega)
      rw [hp r hrm, hp (m - j) (by omega)] at hh
      rw [show m - v = r by omega]
      omega
  have hZ (j : ℕ) (hj : j ≤ v) : Z n ω j = walkPath ω (r + j) - walkPath ω r := by
    induction j with
    | zero => simp [walkPath_zero]
    | succ j ih =>
      change walkPath (zIncrements n ω) (j + 1) = _
      have hprev : walkPath (zIncrements n ω) j = _ := ih (by omega)
      rw [walkPath_succ, hprev, hz j (by omega), Nat.mod_eq_of_lt (by omega),
        ite_eq_left (by omega), show r + (j + 1) = r + j + 1 by omega, walkPath_succ, add_comm j r]
      omega
  refine ⟨hvz.trans hI.symm, ?_⟩
  rw [hvz]
  intro i hi
  change Z n ω v - Z n ω (v - i) = walkPath (reverseIncrements m ω) i
  rw [hZ v le_rfl, hZ (v - i) (by omega), reversed_path m ω (by omega), hrv,
    show r + (v - i) = m - i by omega]
  omega

end Corollary22

end CriticalCauchyCondensation

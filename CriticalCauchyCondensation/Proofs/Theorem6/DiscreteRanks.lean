module

public import CriticalCauchyCondensation.Proofs.Theorem6.Ranks
import BGW.Tree.AttachedForestHeight
import Mathlib.Data.List.Sort

@[expose] public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccTheorem6DiscreteRanksListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTheorem6DiscreteRanksGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTheorem6DiscreteRanksMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Theorem6

private theorem exists_le_embedding_fin {N i : ℕ} (e : Fin (i + 1) ↪ Fin N) :
    ∃ j, i ≤ (e j).val := by
  by_contra! h
  let f (j : Fin (i + 1)) : Fin i := ⟨e j, h j⟩
  have hf : Function.Injective f := fun j k hjk =>
    e.injective (Fin.ext (congrArg (Fin.val : Fin i → ℕ) hjk))
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, Nat.not_succ_le_self] at hcard

private theorem rank_fin_of_antitone {N : ℕ} (v : Fin N → ℝ) (hv : Antitone v)
    (hnonneg : ∀ j, 0 ≤ v j) (i : ℕ) :
    rank v i = if hi : i < N then v ⟨i, hi⟩ else 0 := by
  split_ifs with hi
  · apply le_antisymm
    · apply rank_le (hnonneg _)
      rintro x _ ⟨e, he⟩
      obtain ⟨j, hj⟩ := exists_le_embedding_fin e
      exact (he j).trans (hv hj)
    · by_cases h : 0 < v ⟨i, hi⟩
      · let e : Fin (i + 1) ↪ Fin N :=
          ⟨fun j => ⟨j, j.isLt.trans_le (Nat.succ_le_iff.2 hi)⟩,
            fun _ _ he => Fin.ext (congrArg (Fin.val : Fin N → ℕ) he)⟩
        exact le_rank (Set.finite_range _).bddAbove h e fun j => hv (Nat.le_of_lt_succ j.isLt)
      · exact (le_of_not_gt h).trans (rank_nonneg v i)
  · apply le_antisymm _ (rank_nonneg v i)
    apply rank_le le_rfl
    rintro x _ ⟨e, _⟩
    obtain ⟨j, hj⟩ := exists_le_embedding_fin e
    exact (hi (hj.trans_lt (e j).isLt)).elim

private theorem rank_list_perm (l m : List ℕ) (h : l.Perm m) (F : ℕ → ℝ) (i : ℕ) :
    rank (fun j : Fin l.length => F l[j.val]) i =
      rank (fun j : Fin m.length => F m[j.val]) i := by
  let e : Fin l.length ≃ Fin m.length :=
    ⟨h.idxBij, h.symm.idxBij, h.idxBij_rightInverse_idxBij_symm,
      h.idxBij_leftInverse_idxBij_symm⟩
  exact rank_eq_of_equiv i e fun j => congrArg F (h.getElem_idxBij_eq_getElem j).symm

theorem rank_degrees (l : List ℕ) {A : ℝ} (hA : 0 < A) (i : ℕ) :
    rank (fun j : Fin l.length => (l[j.val] : ℝ) / A) i =
      (((l.mergeSort (· ≥ ·))[i]?.getD 0 : ℕ) : ℝ) / A := by
  let s := l.mergeSort (· ≥ ·)
  have hs : s.SortedGE := List.sortedGE_mergeSort
  rw [← rank_list_perm s l (List.mergeSort_perm l _) (fun d => (d : ℝ) / A) i]
  rw [rank_fin_of_antitone _ (fun j k hjk => div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (hs.getElem_ge_getElem_of_le hjk)) hA.le)
    (fun j => div_nonneg (Nat.cast_nonneg _) hA.le)]
  change (if hi : i < s.length then (s[i] : ℝ) / A else 0) = _
  split_ifs with h
  · simp [s, List.getElem?_eq_getElem h]
  · change 0 = (s[i]?.getD 0 : ℕ) / A
    rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]
    simp

theorem rank_append_bounds (l m : List ℕ) {A δ : ℝ} (hδ : 0 ≤ δ)
    (hl : ∀ x ∈ l, (x : ℝ) / A ≤ δ) (i : ℕ) :
    rank (fun j : Fin m.length => (m[j.val] : ℝ) / A) i ≤
      rank (fun j : Fin (l ++ m).length => ((l ++ m)[j.val] : ℝ) / A) i ∧
    rank (fun j : Fin (l ++ m).length => ((l ++ m)[j.val] : ℝ) / A) i ≤
      rank (fun j : Fin m.length => (m[j.val] : ℝ) / A) i + δ := by
  let v (j : Fin m.length) := (m[j.val] : ℝ) / A
  let w (j : Fin (l ++ m).length) := ((l ++ m)[j.val] : ℝ) / A
  constructor
  · let e : Fin m.length ↪ Fin (l ++ m).length :=
      ⟨fun j => ⟨l.length + j, by simp [j.isLt]⟩,
        fun j k hk => Fin.ext (by have he := congrArg Fin.val hk; dsimp at he; omega)⟩
    have h := rank_le_add_of_embedding (v := v) (w := w) (Set.finite_range _).bddAbove i
      (show (0 : ℝ) ≤ 0 from le_rfl) e (fun j => by
        change (m[j.val] : ℝ) / A ≤ ((l ++ m)[l.length + j.val] : ℝ) / A + 0
        simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, add_zero, le_refl])
    simpa only [add_zero] using h
  · apply rank_le (add_nonneg (rank_nonneg v i) hδ)
    rintro x hx ⟨e, he⟩
    by_cases hxd : x ≤ δ
    · linarith [rank_nonneg v i]
    · have hpost (j : Fin (i + 1)) : l.length ≤ (e j).val := by
        by_contra! hj
        have hpre := hl l[(e j).val] (List.getElem_mem hj)
        have h := he j
        rw [List.getElem_append_left hj] at h
        linarith
      let g : Fin (i + 1) ↪ Fin m.length :=
        ⟨fun j => ⟨(e j).val - l.length, by
          have hj : (e j).val < l.length + m.length := by simpa only [List.length_append] using (e j).isLt
          have := hpost j
          omega⟩, fun j k hjk => by
          apply e.injective
          apply Fin.ext
          have h := congrArg Fin.val hjk
          have h₁ := hpost j
          have h₂ := hpost k
          dsimp at h
          omega⟩
      have h := le_rank (v := v) (Set.finite_range _).bddAbove hx g fun j => by
        have hj := he j
        rwa [List.getElem_append_right (hpost j)] at hj
      linarith

theorem sorted_cons_of_max (l m : List ℕ) (d : ℕ)
    (h : l.Perm (d :: m)) (hd : ∀ x ∈ m, x ≤ d) :
    l.mergeSort (· ≥ ·) = d :: m.mergeSort (· ≥ ·) := by
  have hs : (d :: m.mergeSort (· ≥ ·)).SortedGE := by
    apply List.Pairwise.sortedGE
    rw [List.pairwise_cons]
    exact ⟨fun x hx => hd x ((List.mergeSort_perm m _).mem_iff.mp hx),
      List.sortedGE_mergeSort.pairwise⟩
  exact ((List.mergeSort_perm l _).trans (h.trans
    ((List.mergeSort_perm m _).symm.cons d))).eq_of_sortedGE List.sortedGE_mergeSort hs

theorem maxDegree_of_degrees_perm (t : PlaneTree) (m : List ℕ) (d : ℕ)
    (h : t.degrees.Perm (d :: m)) (hd : ∀ x ∈ m, x ≤ d) : Δ t = d := by
  change t.maxDegree = d
  rw [PlaneTree.maxDegree_eq_degrees_sup]
  apply le_antisymm
  · apply Finset.sup_le
    intro x hx
    have hx' := h.mem_iff.mp (List.mem_toFinset.mp hx)
    rcases List.mem_cons.mp hx' with rfl | hx'
    · exact le_rfl
    · exact hd _ hx'
  · exact Finset.le_sup (f := id) (List.mem_toFinset.mpr (h.mem_iff.mpr (by simp)))

end Theorem6
end CriticalCauchyCondensation

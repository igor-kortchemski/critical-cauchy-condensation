module

public import CriticalCauchyCondensation.Proofs.RichierPartition.DartDeletion
public import BGW.RandomMaps.ScoopAuxEuler
import all BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxMaps

/-! Deleting a root edge with distinct incident faces merges those faces. -/

public section

noncomputable section

open Equiv Equiv.Perm BGW.RandomMaps
open BGW.RandomMaps.RootDecomposition (merge_sameCycle card_merge rc_iff closed_sameCycle)

namespace CriticalCauchyCondensation.RichierPartition

section

variable {D : Type} [DecidableEq D]

/-- The deletion data when the two root darts lie on distinct, nontrivial face cycles. -/
structure RootFaceDeletion (e v : Perm D) (a b : D) : Prop where
  edge_involutive : ∀ x, e (e x) = x
  edge_fixedPointFree : ∀ x, e x ≠ x
  paired : e a = b
  distinctFaces : ¬ (v * e).SameCycle a b
  leftKept : v a ≠ a ∧ v a ≠ b
  rightKept : v b ≠ a ∧ v b ≠ b

namespace RootFaceDeletion

variable {e v : Perm D} {a b : D} (h : RootFaceDeletion e v a b)

omit [DecidableEq D] in
include h in
theorem distinct : a ≠ b := fun he => h.edge_fixedPointFree a (h.paired.trans he.symm)

omit [DecidableEq D] in
include h in
theorem paired_rev : e b = a := by rw [← h.paired, h.edge_involutive]

omit [DecidableEq D] in
include h in
theorem kept_edge (x : D) : (e x ≠ a ∧ e x ≠ b) ↔ (x ≠ a ∧ x ≠ b) := by
  have ha : e x = a ↔ x = b := by nth_rw 1 [← h.paired_rev]; exact e.apply_eq_iff_eq
  have hb : e x = b ↔ x = a := by nth_rw 1 [← h.paired]; exact e.apply_eq_iff_eq
  exact (and_congr ha.not hb.not).trans and_comm

/-- The unchanged matching on surviving darts. -/
@[expose] def edge : Perm (KeptDart a b) := e.subtypePerm h.kept_edge

/-- The vertex permutation after bypassing the two root darts. -/
@[expose] def vertex : Perm (KeptDart a b) := deleteDarts v a b h.distinct h.rightKept.1

omit [DecidableEq D] in
theorem edge_val (x : KeptDart a b) : (h.edge x).val = e x.val := rfl

omit [DecidableEq D] in
theorem edge_inv (x : KeptDart a b) : h.edge (h.edge x) = x :=
  Subtype.ext (h.edge_involutive _)

omit [DecidableEq D] in
theorem edge_free (x : KeptDart a b) : h.edge x ≠ x :=
  fun hx => h.edge_fixedPointFree _ (congrArg Subtype.val hx)

/-- Merge the incident faces while keeping the two root darts in the merged cycle. -/
@[expose] def mergedFace (e v : Perm D) (a b : D) : Perm D :=
  swap (v a) (v b) * (v * e)

include h in
theorem mergedFace_left : mergedFace e v a b a = v a := by
  change swap (v a) (v b) (v (e a)) = v a
  rw [h.paired, swap_apply_right]

include h in
theorem mergedFace_right : mergedFace e v a b b = v b := by
  change swap (v a) (v b) (v (e b)) = v b
  rw [h.paired_rev, swap_apply_left]

include h in
theorem mergedFace_kept (x : KeptDart a b) : mergedFace e v a b x = (v * e) x := by
  apply swap_apply_of_ne_of_ne
  · exact v.injective.ne ((h.kept_edge x).mpr x.2).1
  · exact v.injective.ne ((h.kept_edge x).mpr x.2).2

theorem face_eq :
    h.vertex * h.edge =
      deleteDarts (mergedFace e v a b) a b h.distinct (by rw [h.mergedFace_right]; exact h.rightKept.1) := by
  ext x
  change (h.vertex (h.edge x)).val = _
  rw [vertex, deleteDarts_val, deleteDarts_val, edge_val, h.mergedFace_left,
    h.mergedFace_right, h.mergedFace_kept]
  rfl

include h in
theorem mergedFace_sameCycle [Fintype D] (x y : D) :
    (mergedFace e v a b).SameCycle x y ↔
      (v * e).SameCycle x y ∨
      (((v * e).SameCycle a x ∨ (v * e).SameCycle b x) ∧
        ((v * e).SameCycle a y ∨ (v * e).SameCycle b y)) := by
  let f := v * e
  have ha : f a = v b := by change v (e a) = v b; rw [h.paired]
  have hb : f b = v a := by change v (e b) = v a; rw [h.paired_rev]
  have hne : ¬ f.SameCycle (v a) (v b) := by
    rw [← ha, ← hb, sameCycle_apply_right, sameCycle_apply_left, sameCycle_comm]
    exact h.distinctFaces
  unfold mergedFace
  rw [merge_sameCycle hne, ← ha, ← hb, sameCycle_apply_left, sameCycle_apply_left,
    sameCycle_apply_left, sameCycle_apply_left]
  simp only [f, or_comm]

theorem face_sameCycle [Fintype D] (x y : KeptDart a b) :
    (h.vertex * h.edge).SameCycle x y ↔
      (v * e).SameCycle x.val y.val ∨
      (((v * e).SameCycle a x.val ∨ (v * e).SameCycle b x.val) ∧
        ((v * e).SameCycle a y.val ∨ (v * e).SameCycle b y.val)) := by
  rw [h.face_eq, deleteDarts_sameCycle, h.mergedFace_sameCycle]

theorem card_faces [Fintype D] :
    Nat.card (OrbitClass (h.vertex * h.edge)) + 1 = Nat.card (OrbitClass (v * e)) := by
  rw [h.face_eq, card_orbit_deleteDarts h.distinct
    (by rw [h.mergedFace_left]; exact h.leftKept.1) _
    (by rw [h.mergedFace_right]; exact h.rightKept.2)]
  apply card_merge (v.injective.ne h.distinct)
  intro hs
  have ha : (v * e).SameCycle a (v b) := by
    rw [← show (v * e) a = v b from congrArg v h.paired]
    exact sameCycle_apply_right.mpr (SameCycle.refl _ _)
  have hb : (v * e).SameCycle b (v a) := by
    rw [← show (v * e) b = v a from congrArg v h.paired_rev]
    exact sameCycle_apply_right.mpr (SameCycle.refl _ _)
  exact h.distinctFaces (ha.trans (hs.symm.trans hb.symm))

theorem card_vertices [Fintype D] :
    Nat.card (OrbitClass h.vertex) = Nat.card (OrbitClass v) :=
  card_orbit_deleteDarts h.distinct h.leftKept.1 h.rightKept.1 h.rightKept.2

end RootFaceDeletion

end

end CriticalCauchyCondensation.RichierPartition

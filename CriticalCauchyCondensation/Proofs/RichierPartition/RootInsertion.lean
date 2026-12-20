module

public import CriticalCauchyCondensation.Proofs.RichierPartition.RootFaceDeletion
import all BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxMaps

/-! Insert a root edge between two corners of a disk. -/

public section

noncomputable section

open Equiv Equiv.Perm BGW.RandomMaps
open BGW.RandomMaps.RootDecomposition (rc_iff closed_sameCycle card_orbit_conj)

namespace CriticalCauchyCondensation.RichierPartition.RootInsertion

variable {D : Type} [DecidableEq D]

/-- The newly inserted root dart. -/
abbrev root : D ⊕ Bool := Sum.inr true

/-- The reverse of the newly inserted root dart. -/
abbrev reverseRoot : D ⊕ Bool := Sum.inr false

/-- Add one pair to the edge involution. -/
@[expose] def edge (e : Perm D) : Perm (D ⊕ Bool) := Perm.sumCongr e (swap true false)

/-- Insert the new darts before the selected corners in the vertex rotation. -/
@[expose] def vertex (v : Perm D) (x y : D) : Perm (D ⊕ Bool) :=
  swap root (Sum.inl x) * (swap reverseRoot (Sum.inl y) * Perm.sumCongr v 1)

theorem vertex_root (v : Perm D) (x y : D) : vertex v x y root = Sum.inl x := by
  change swap root (Sum.inl x) (swap reverseRoot (Sum.inl y) root) = _
  have hs : swap (reverseRoot : D ⊕ Bool) (Sum.inl y) root = root :=
    swap_apply_of_ne_of_ne (by simp) (by simp)
  rw [hs, swap_apply_left]

theorem vertex_reverse (v : Perm D) {x y : D} (hxy : x ≠ y) :
    vertex v x y reverseRoot = Sum.inl y := by
  change swap root (Sum.inl x) (swap reverseRoot (Sum.inl y) reverseRoot) = _
  rw [swap_apply_left, swap_apply_of_ne_of_ne (by simp) (by simpa using hxy.symm)]

omit [DecidableEq D] in
theorem edge_inv {e : Perm D} (he : ∀ z, e (e z) = z) (z : D ⊕ Bool) :
    edge e (edge e z) = z := by
  cases z with
  | inl z => exact congrArg Sum.inl (he z)
  | inr t =>
    exact congrArg (Sum.inr : Bool → D ⊕ Bool)
      (show swap true false (swap true false t) = t from swap_apply_self _ _ _)

omit [DecidableEq D] in
theorem edge_free {e : Perm D} (he : ∀ z, e z ≠ z) (z : D ⊕ Bool) : edge e z ≠ z := by
  cases z with
  | inl z => exact fun hh => he z (Sum.inl_injective hh)
  | inr t =>
    intro ht
    have hb : swap true false t = t := Sum.inr_injective ht
    cases t <;> simp at hb

/-- The old darts regarded as the surviving darts of the inserted map. -/
@[expose] def oldDarts : D ≃ KeptDart (root : D ⊕ Bool) reverseRoot where
  toFun x := ⟨Sum.inl x, by simp, by simp⟩
  invFun z := match z with
    | ⟨Sum.inl x, _⟩ => x
    | ⟨Sum.inr false, h⟩ => (h.2 rfl).elim
    | ⟨Sum.inr true, h⟩ => (h.1 rfl).elim
  left_inv _ := rfl
  right_inv := by
    rintro ⟨z | t, hz⟩
    · rfl
    · cases t
      · exact (hz.2 rfl).elim
      · exact (hz.1 rfl).elim

omit [DecidableEq D] in
theorem oldDarts_val (z : D) : (oldDarts z).val = Sum.inl z := rfl

theorem oldDarts_edge {e v : Perm D} {x y : D}
    (h : RootFaceDeletion (edge e) (vertex v x y) root reverseRoot) (z : D) :
    oldDarts (e z) = h.edge (oldDarts z) := rfl

theorem oldDarts_vertex {e v : Perm D} {x y : D} (hxy : x ≠ y)
    (h : RootFaceDeletion (edge e) (vertex v x y) root reverseRoot) (z : D) :
    oldDarts (v z) = h.vertex (oldDarts z) := by
  apply Subtype.ext
  rw [RootFaceDeletion.vertex, deleteDarts_val, vertex_root, vertex_reverse v hxy, oldDarts_val, oldDarts_val]
  change Sum.inl (v z) = swap reverseRoot (Sum.inl y) (swap root (Sum.inl x)
    (swap root (Sum.inl x) (swap reverseRoot (Sum.inl y) (Sum.inl (v z)))))
  rw [swap_apply_self, swap_apply_self]

theorem face_root (e v : Perm D) {x y : D} (hxy : x ≠ y) :
    (vertex v x y * edge e) root = Sum.inl y := vertex_reverse v hxy

theorem face_reverse (e v : Perm D) (x y : D) :
    (vertex v x y * edge e) reverseRoot = Sum.inl x := vertex_root v x y

theorem face_old_left (e v : Perm D) {x y : D} (hxy : x ≠ y) (z : D)
    (hz : (v * e) z = x) : (vertex v x y * edge e) (Sum.inl z) = root := by
  change swap root (Sum.inl x) (swap reverseRoot (Sum.inl y) (Sum.inl ((v * e) z))) = _
  rw [hz, swap_apply_of_ne_of_ne (by simp) (Sum.inl_injective.ne hxy), swap_apply_right]

theorem face_old_right (e v : Perm D) (x y z : D) (hz : (v * e) z = y) :
    (vertex v x y * edge e) (Sum.inl z) = reverseRoot := by
  change swap root (Sum.inl x) (swap reverseRoot (Sum.inl y) (Sum.inl ((v * e) z))) = _
  rw [hz, swap_apply_right, swap_apply_of_ne_of_ne (by simp) (by simp)]

theorem face_old (e v : Perm D) {x y : D} (z : D)
    (hx : (v * e) z ≠ x) (hy : (v * e) z ≠ y) :
    (vertex v x y * edge e) (Sum.inl z) = Sum.inl ((v * e) z) := by
  change swap root (Sum.inl x) (swap reverseRoot (Sum.inl y) (Sum.inl ((v * e) z))) = _
  rw [swap_apply_of_ne_of_ne (by simp) (Sum.inl_injective.ne hy),
    swap_apply_of_ne_of_ne (by simp) (Sum.inl_injective.ne hx)]

section

variable [Fintype D]

theorem connected {e v : Perm D} {x y : D} (hxy : x ≠ y)
    (h : RootFaceDeletion (edge e) (vertex v x y) root reverseRoot)
    (hc : RotationConnected e v) : RotationConnected (edge e) (vertex v x y) := by
  apply (rc_iff _ _).mpr
  intro C hC z hz w
  have hcV : ∀ t, C t → C (vertex v x y t) := fun t ht => (hC t ht).2
  have hvx : (vertex v x y).SameCycle root (Sum.inl x) := by
    rw [← vertex_root v x y, sameCycle_apply_right]
  have hvy : (vertex v x y).SameCycle reverseRoot (Sum.inl y) := by
    rw [← vertex_reverse v hxy, sameCycle_apply_right]
  let C' : D → Prop := fun t => C (Sum.inl t)
  have hc' : BGW.RandomMaps.RootDecomposition.Closed e v C' := by
    intro t ht
    refine ⟨(hC (Sum.inl t) ht).1, ?_⟩
    change C (Sum.inl (v t))
    apply closed_sameCycle hcV ht
    have hu : h.vertex.SameCycle (oldDarts t) (oldDarts (v t)) := by
      rw [oldDarts_vertex hxy h, sameCycle_apply_right]
    exact (deleteDarts_sameCycle h.distinct h.rightKept.1 _ _).mp hu
  have hsome : ∃ t, C' t := by
    rcases z with t | (_ | _)
    · exact ⟨t, hz⟩
    · exact ⟨y, closed_sameCycle hcV hz hvy⟩
    · exact ⟨x, closed_sameCycle hcV hz hvx⟩
  obtain ⟨t, ht⟩ := hsome
  have hall := (rc_iff _ _).mp hc C' hc' t ht
  rcases w with u | (_ | _)
  · exact hall u
  · exact closed_sameCycle hcV (hall y) hvy.symm
  · exact closed_sameCycle hcV (hall x) hvx.symm

theorem genus {e v : Perm D} {x y : D} (hxy : x ≠ y)
    (h : RootFaceDeletion (edge e) (vertex v x y) root reverseRoot)
    (hg : 2 * (Nat.card (OrbitClass v) + Nat.card (OrbitClass (v * e))) = Nat.card D + 4) :
    2 * (Nat.card (OrbitClass (vertex v x y)) +
      Nat.card (OrbitClass (vertex v x y * edge e))) = Nat.card (D ⊕ Bool) + 4 := by
  have hface (z : D) : oldDarts ((v * e) z) = (h.vertex * h.edge) (oldDarts z) := by
    rw [mul_apply, mul_apply, oldDarts_vertex hxy h, oldDarts_edge h]
  have hv := (card_orbit_conj oldDarts (oldDarts_vertex hxy h)).trans h.card_vertices
  have hf := (card_orbit_conj oldDarts hface)
  have hadd := h.card_faces
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  omega

end

end CriticalCauchyCondensation.RichierPartition.RootInsertion

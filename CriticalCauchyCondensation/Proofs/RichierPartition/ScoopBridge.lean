module

public import BGW.RandomMaps.ScoopLawAuxBase
import all BGW.RandomMaps.ScoopAuxSplitFill
import all BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxMaps

/-! The scoop component at a root edge with two external darts is a single edge. -/

public section

noncomputable section

open Equiv Equiv.Perm BGW.RandomMaps
open BGW.RandomMaps.RootDecomposition (closed_sameCycle)
open scoped NNReal

namespace CriticalCauchyCondensation.RichierPartition

variable {m : ℕ} (R : RawBoundaryMap m) (d : R.ExternalDart)
variable (hd : R.IsExternal (R.rotation.edge d.val))

include hd

private theorem isthmus_scoopVertex_left :
    R.scoopVertexPerm d.val = d.val := by
  rw [R.scoopVertexPerm_apply, R.scoopFacePerm_of_isExternal_edge hd
    (by rw [R.rotation.edge_involutive]; exact d.2), R.rotation.edge_involutive]

private theorem isthmus_scoopVertex_right :
    R.scoopVertexPerm (R.rotation.edge d.val) = R.rotation.edge d.val := by
  rw [R.scoopVertexPerm_apply, R.rotation.edge_involutive,
    R.scoopFacePerm_of_isExternal_edge d.2 hd]

private theorem orbit_isthmus (x : R.ExternalDart)
    (hx : R.scoopPerm.SameCycle d x) :
    x.val = d.val ∨ x.val = R.rotation.edge d.val := by
  apply closed_sameCycle (f := R.scoopPerm)
    (C := fun y => y.val = d.val ∨ y.val = R.rotation.edge d.val) ?_ (Or.inl rfl) hx
  intro y hy
  rw [R.scoopPerm_apply]
  rcases hy with hy | hy
  · rw [hy, R.scoopFacePerm_of_isExternal_edge d.2 hd]
    exact Or.inr rfl
  · rw [hy, R.scoopFacePerm_of_isExternal_edge hd (by rw [R.rotation.edge_involutive]; exact d.2),
      R.rotation.edge_involutive]
    exact Or.inl rfl

private theorem closure_isthmus (g : Perm (Fin (2 * m)))
    (hg : g ∈ Subgroup.closure ({R.rotation.edge, R.scoopVertexPerm} : Set (Perm (Fin (2 * m))))) :
    ∀ x, (g x = d.val ∨ g x = R.rotation.edge d.val) ↔
      (x = d.val ∨ x = R.rotation.edge d.val) := by
  induction hg using Subgroup.closure_induction with
  | mem g hm =>
    rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm :
      g = R.rotation.edge ∨ g = R.scoopVertexPerm) with rfl | rfl
    · intro x
      have hinv := R.rotation.edge_involutive d.val
      rw [show R.rotation.edge x = d.val ↔ x = R.rotation.edge d.val by
        nth_rw 1 [← hinv]; exact R.rotation.edge.apply_eq_iff_eq,
        show R.rotation.edge x = R.rotation.edge d.val ↔ x = d.val from
          R.rotation.edge.apply_eq_iff_eq, or_comm]
    · intro x
      have ha := isthmus_scoopVertex_left R d hd
      have hb := isthmus_scoopVertex_right R d hd
      exact or_congr
        (by nth_rw 1 [← ha]; exact R.scoopVertexPerm.apply_eq_iff_eq)
        (by nth_rw 1 [← hb]; exact R.scoopVertexPerm.apply_eq_iff_eq)
  | one => intro x; rfl
  | mul g g' hg hg' ih ih' => intro x; exact (ih (g' x)).trans (ih' x)
  | inv g hg ih =>
    intro x
    have hh := (ih (g.symm x)).symm
    rwa [g.apply_symm_apply] at hh

/-- The filling of an external dart whose reverse is also external has exactly those two darts. -/
theorem inFilling_isthmus_iff (x : Fin (2 * m)) :
    R.InFilling (orbit R.scoopPerm d) x ↔ x = d.val ∨ x = R.rotation.edge d.val := by
  constructor
  · rintro ⟨y, hy, g, hg, rfl⟩
    rw [orbit_eq_mk, orbit_eq_mk, Quotient.eq] at hy
    exact (closure_isthmus R d hd g hg y.val).mpr (orbit_isthmus R d hd y hy.symm)
  · have hself : R.InFilling (orbit R.scoopPerm d) d.val :=
      ⟨d, rfl, 1, Subgroup.one_mem _, rfl⟩
    rintro (rfl | rfl)
    · exact hself
    · exact (R.inFilling_edge_iff (orbit R.scoopPerm d) d.val).mpr hself

/-- An isthmus contributes a one-edge filling to the scoop split. -/
theorem isthmus_fillingEdges :
    R.fillingEdges (orbit R.scoopPerm d) = 1 := by
  classical
  rw [RawBoundaryMap.fillingEdges, Nat.card_congr
    (Equiv.subtypeEquivRight (inFilling_isthmus_iff R d hd))]
  rw [Nat.card_eq_fintype_card,
    Fintype.card_subtype_eq_or_eq_of_ne (R.rotation.edge_fixedPointFree d.val).symm]

/-- The single-edge scoop filling has no internal faces and contributes weight one. -/
theorem isthmus_fillingWeight (q : ℕ → ℝ≥0) :
    fillingWeight q ⟨R.fillingEdges (orbit R.scoopPerm d), R.filling (orbit R.scoopPerm d)⟩ = 1 := by
  classical
  let c := orbit R.scoopPerm d
  let S := R.rawFilling c
  change fillingWeight q ⟨R.fillingEdges c, BoundaryMap.ofRaw S⟩ = 1
  rw [fillingWeight_ofRaw]
  have hExternal (x : Fin (2 * R.fillingEdges c)) : S.IsExternal x := by
    apply R.filling_isExternal_backward c
    let y := (R.fillingEquiv c).symm x
    change ∃ h : R.IsExternal y.val, orbit R.scoopPerm ⟨y.val, h⟩ = c
    rcases (inFilling_isthmus_iff R d hd y.val).mp y.2 with hy | hy
    · have h : R.IsExternal y.val := hy.symm ▸ d.2
      refine ⟨h, congrArg (orbit R.scoopPerm) (Subtype.ext hy)⟩
    · let z : R.ExternalDart := ⟨R.rotation.edge d.val, hd⟩
      have hz : R.scoopPerm d = z := by
        apply Subtype.ext
        rw [R.scoopPerm_apply, R.scoopFacePerm_of_isExternal_edge d.2 hd]
      have h : R.IsExternal y.val := hy.symm ▸ hd
      refine ⟨h, ?_⟩
      rw [show (⟨y.val, h⟩ : R.ExternalDart) = z from Subtype.ext hy, ← hz]
      exact Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl _ _))
  have hEmpty : Finset.univ.erase S.externalFace = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    have he := (S.orbit_eq_externalFace_iff f.out).mpr (hExternal f.out)
    rw [orbit_eq_mk, Quotient.out_eq] at he
    exact (Finset.mem_erase.mp hf).1 he
  rw [rawFillingWeight, hEmpty, Finset.prod_empty]

end CriticalCauchyCondensation.RichierPartition

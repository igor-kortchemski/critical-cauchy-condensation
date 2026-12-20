module

public import CriticalCauchyCondensation.Defs
public import CriticalCauchyCondensation.Proofs.RichierPartition.RootInsertion
import all BGW.RandomMaps.ScoopAuxSplitOrbits
import all BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxMaps

/-! The two faces obtained by inserting along a prescribed arc of the external face. -/

public section

noncomputable section

open Equiv Equiv.Perm BGW.RandomMaps
open BGW.RandomMaps.RootDecomposition (closed_sameCycle)

namespace CriticalCauchyCondensation.RichierPartition.RootInsertion

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Cutting the face at its `k`-th successor gives the inserted root two distinct incident faces.
The external face consists of the first `k` old darts and the reverse of the new root. -/
theorem insertedFace_spec (e v : Perm D) (x : D) (k : ℕ)
    (hk : 0 < k) (hkr : k < Nat.card {z // (v * e).SameCycle x z}) :
    let y := ((v * e) ^ k) x
    let g := vertex v x y * edge e
    x ≠ y ∧
      ¬ g.SameCycle root reverseRoot ∧ Nat.card {z // g.SameCycle reverseRoot z} = k + 1 := by
  let f := v * e
  let y := (f ^ k) x
  let g := vertex v x y * edge e
  obtain ⟨r, _, _, hfirst, E, hE⟩ := BGW.RandomMaps.orbitCycleDataOfFinite f x
  have hr : Nat.card {z // f.SameCycle x z} = r := by
    rw [← Nat.card_congr E]
    simp
  change k < Nat.card {z // f.SameCycle x z} at hkr
  rw [hr] at hkr
  have hxy : x ≠ y := (hfirst k hk hkr).symm
  have hpow_inj {i j : ℕ} (hi : i < r) (hj : j < r)
      (he : (f ^ i) x = (f ^ j) x) : i = j := by
    apply congrArg Fin.val (E.injective (Subtype.ext ?_) : (⟨i, hi⟩ : Fin r) = ⟨j, hj⟩)
    exact (hE ⟨i, hi⟩).trans (he.trans (hE ⟨j, hj⟩).symm)
  have hstep (i : ℕ) (hi : i + 1 < k) :
      g (Sum.inl ((f ^ i) x)) = Sum.inl ((f ^ (i + 1)) x) := by
    have hnext : f ((f ^ i) x) = (f ^ (i + 1)) x := by rw [pow_succ' f]; rfl
    have hx : f ((f ^ i) x) ≠ x := by rw [hnext]; exact hfirst _ (by omega) (by omega)
    have hy : f ((f ^ i) x) ≠ y := by
      intro he
      rw [hnext] at he
      exact (Nat.ne_of_lt hi) (hpow_inj (by omega) hkr he)
    exact (face_old e v _ hx hy).trans (congrArg Sum.inl hnext)
  have hrun (i : ℕ) (hi : i < k) :
      (g ^ (i + 1)) reverseRoot = Sum.inl ((f ^ i) x) := by
    induction i with
    | zero => simpa only [zero_add, pow_zero, pow_one, one_apply] using face_reverse e v x y
    | succ i ih =>
      rw [pow_succ', mul_apply, ih (by omega)]
      exact hstep i hi
  let P : D ⊕ Bool → Prop := fun z =>
    z = reverseRoot ∨ ∃ i : Fin k, z = Sum.inl ((f ^ (i : ℕ)) x)
  have hclosed (z : D ⊕ Bool) (hz : P z) : P (g z) := by
    rcases hz with rfl | ⟨i, rfl⟩
    · exact Or.inr ⟨⟨0, hk⟩, by simpa only [pow_zero, one_apply] using face_reverse e v x y⟩
    · by_cases hi : (i : ℕ) + 1 < k
      · exact Or.inr ⟨⟨i + 1, hi⟩, hstep i hi⟩
      · have he : (i : ℕ) + 1 = k := by omega
        apply Or.inl
        apply face_old_right e v x y
        change f ((f ^ (i : ℕ)) x) = y
        rw [← mul_apply, ← pow_succ', he]
  have hchar (z : D ⊕ Bool) : g.SameCycle reverseRoot z ↔ P z := by
    constructor
    · exact closed_sameCycle hclosed (Or.inl rfl)
    · rintro (rfl | ⟨i, rfl⟩)
      · exact SameCycle.refl _ _
      · rw [← hrun i i.isLt, sameCycle_pow_right]
  have hdistinct : ¬ g.SameCycle root reverseRoot := by
    intro he
    rcases (hchar root).mp he.symm with h | ⟨i, h⟩ <;> cases h
  have hb : ∀ i : Fin k, g.SameCycle reverseRoot (Sum.inl ((f ^ (i : ℕ)) x)) :=
    fun i => (hchar _).mpr (Or.inr ⟨i, rfl⟩)
  let B : Option (Fin k) ≃ {z // g.SameCycle reverseRoot z} :=
    Equiv.ofBijective (fun o => match o with
      | none => ⟨reverseRoot, SameCycle.refl _ _⟩
      | some i => ⟨Sum.inl ((f ^ (i : ℕ)) x), hb i⟩) (by
        constructor
        · intro i j hh
          have he := congrArg Subtype.val hh
          cases i with
          | none =>
            cases j with
            | none => rfl
            | some j => cases he
          | some i =>
            cases j with
            | none => cases he
            | some j =>
              exact congrArg some (Fin.ext (hpow_inj (i.isLt.trans hkr) (j.isLt.trans hkr)
                (Sum.inl_injective he)))
        · rintro ⟨z, hz⟩
          rcases (hchar z).mp hz with rfl | ⟨i, rfl⟩
          · exact ⟨none, rfl⟩
          · exact ⟨some i, rfl⟩)
  exact ⟨hxy, hdistinct, by rw [← Nat.card_congr B]; simp⟩

end CriticalCauchyCondensation.RichierPartition.RootInsertion

public section

noncomputable section

open Equiv Equiv.Perm BGW.RandomMaps
open BGW.RandomMaps.RootDecomposition (rc_iff closed_sameCycle AMap toRaw toA toA_valid realize
  realize_perimeter)

namespace CriticalCauchyCondensation.RichierPartition

namespace RootFaceDeletion

variable {D : Type} [Fintype D] [DecidableEq D]
variable {e v : Perm D} {a b : D} (h : RootFaceDeletion e v a b)

private def leftDart : KeptDart a b := ⟨v a, h.leftKept⟩
private def rightDart : KeptDart a b := ⟨v b, h.rightKept⟩

private def retain (x : D) : KeptDart a b :=
  if ha : x = a then h.leftDart else
  if hb : x = b then h.rightDart else ⟨x, ha, hb⟩

omit [Fintype D] in
private theorem retain_left : h.retain a = h.leftDart := by simp [retain]

omit [Fintype D] in
private theorem retain_right : h.retain b = h.rightDart := by simp [retain, h.distinct.symm]

omit [Fintype D] in
private theorem retain_kept (x : KeptDart a b) : h.retain x.val = x := by
  simp [retain, x.2.1, x.2.2]

omit [Fintype D] in
private theorem retain_sameVertex (x : D) : v.SameCycle x (h.retain x).val := by
  by_cases ha : x = a
  · subst x
    rw [h.retain_left]
    exact sameCycle_apply_right.mpr (SameCycle.refl _ _)
  by_cases hb : x = b
  · subst x
    rw [h.retain_right]
    exact sameCycle_apply_right.mpr (SameCycle.refl _ _)
  rw [h.retain_kept ⟨x, ha, hb⟩]

omit [Fintype D] [DecidableEq D] in
include h in
theorem oldFace_left : (v * e).SameCycle a (v b) := by
  rw [← show (v * e) a = v b from congrArg v h.paired]
  exact sameCycle_apply_right.mpr (SameCycle.refl _ _)

omit [Fintype D] [DecidableEq D] in
include h in
theorem oldFace_right : (v * e).SameCycle b (v a) := by
  rw [← show (v * e) b = v a from congrArg v h.paired_rev]
  exact sameCycle_apply_right.mpr (SameCycle.refl _ _)

private theorem face_left_right : (h.vertex * h.edge).SameCycle h.leftDart h.rightDart :=
  (h.face_sameCycle _ _).mpr (Or.inr ⟨Or.inr h.oldFace_right, Or.inl h.oldFace_left⟩)

theorem connected (hc : RotationConnected e v) : RotationConnected h.edge h.vertex := by
  apply (rc_iff _ _).mpr
  intro C hC x hx y
  have hedge : ∀ z, C z → C (h.edge z) := fun z hz => (hC z hz).1
  have hvertex : ∀ z, C z → C (h.vertex z) := fun z hz => (hC z hz).2
  have hface : ∀ z, C z → C ((h.vertex * h.edge) z) :=
    fun z hz => hvertex _ (hedge z hz)
  let C' : D → Prop := fun z => C (h.retain z)
  have hclosed : BGW.RandomMaps.RootDecomposition.Closed e v C' := by
    intro z hz
    change C (h.retain z) at hz
    constructor
    · change C (h.retain (e z))
      by_cases ha : z = a
      · subst z
        rw [h.paired, h.retain_right]
        rw [h.retain_left] at hz
        exact closed_sameCycle hface hz h.face_left_right
      by_cases hb : z = b
      · subst z
        rw [h.paired_rev, h.retain_left]
        rw [h.retain_right] at hz
        exact closed_sameCycle hface hz h.face_left_right.symm
      let z' : KeptDart a b := ⟨z, ha, hb⟩
      change C (h.retain (h.edge z').val)
      rw [h.retain_kept]
      exact hedge z' (by rwa [← h.retain_kept z'])
    · change C (h.retain (v z))
      apply closed_sameCycle hvertex hz
      apply (deleteDarts_sameCycle h.distinct h.rightKept.1 _ _).mpr
      exact (h.retain_sameVertex z).symm.trans
        ((sameCycle_apply_right.mpr (SameCycle.refl v z)).trans (h.retain_sameVertex (v z)))
  have hx' : C' x.val := by simpa only [C', h.retain_kept] using hx
  have hy : C' y.val := (rc_iff _ _).mp hc C' hclosed x.val hx' y.val
  simpa only [C', h.retain_kept] using hy

end RootFaceDeletion

open RootFaceDeletion

/-- The deletion conditions for a raw map whose root and reverse root lie on distinct
face cycles of length at least two. -/
theorem rawRootFaceDeletion {m : ℕ} (R : RawBoundaryMap m)
    (hfaces : ¬ R.IsExternal R.rootDart)
    (hroot : R.rotation.facePerm R.rootDart ≠ R.rootDart)
    (hext : R.rotation.facePerm (R.rotation.edge R.rootDart) ≠ R.rotation.edge R.rootDart) :
    RootFaceDeletion R.rotation.edge R.rotation.vertex R.rootDart
      (R.rotation.edge R.rootDart) := by
  let a := R.rootDart
  let b := R.rotation.edge a
  let f := R.rotation.facePerm
  have hf₁ : f a = R.rotation.vertex b := rfl
  have hf₂ : f b = R.rotation.vertex a := congrArg _ (R.rotation.edge_involutive a)
  have hne : ¬ f.SameCycle b a := hfaces
  have h₁ : f b ≠ a := fun he => hne
    (he ▸ sameCycle_apply_right.mpr (SameCycle.refl f b))
  have h₂ : f a ≠ b := fun he => hne
    ((he ▸ sameCycle_apply_right.mpr (SameCycle.refl f a)).symm)
  exact ⟨R.rotation.edge_involutive, R.rotation.edge_fixedPointFree, rfl,
    fun hc => hne hc.symm, ⟨hf₂ ▸ h₁, hf₂ ▸ hext⟩, ⟨hf₁ ▸ hroot, hf₁ ▸ h₂⟩⟩

end CriticalCauchyCondensation.RichierPartition

public section

noncomputable section

open Equiv Equiv.Perm BGW.RandomMaps
open BGW.RandomMaps.RootDecomposition (rc_iff closed_sameCycle AMap toRaw toA toA_valid realize
  realize_perimeter)

namespace CriticalCauchyCondensation.RichierPartition

namespace RootFaceDeletion

variable {D : Type} [Fintype D] [DecidableEq D]
variable {e v : Perm D} {a b : D} (h : RootFaceDeletion e v a b)

private def asMap : AMap (KeptDart a b) where
  edge := h.edge
  vertex := h.vertex
  root := h.edge h.leftDart

private theorem asMap_valid (hc : RotationConnected e v)
    (hg : 2 * (Nat.card (OrbitClass v) + Nat.card (OrbitClass (v * e))) = Nat.card D + 4) :
    h.asMap.Valid := by
  refine ⟨h.edge_inv, h.edge_free, h.connected hc, ?_⟩
  change 2 * (Nat.card (OrbitClass h.vertex) + Nat.card (OrbitClass (h.vertex * h.edge))) =
    Nat.card (KeptDart a b) + 4
  have he := card_keptDart h.distinct
  have hv := h.card_vertices
  have hf := h.card_faces
  omega

end RootFaceDeletion

open RootFaceDeletion

/-- Delete the root edge, rooting the resulting disk at the corner after the old external dart. -/
def deleteNonBridgeRoot {m : ℕ} (R : RawBoundaryMap m)
    (h : RootFaceDeletion R.rotation.edge R.rotation.vertex R.rootDart
      (R.rotation.edge R.rootDart)) : Σ m, BoundaryMap m :=
  realize h.asMap (h.asMap_valid R.rotation.connected (toA_valid R).2.2.2)

/-- The map obtained by non-bridge root deletion has one fewer edge. -/
theorem deleteNonBridgeRoot_edges {m : ℕ} (R : RawBoundaryMap m)
    (h : RootFaceDeletion R.rotation.edge R.rotation.vertex R.rootDart
      (R.rotation.edge R.rootDart)) :
    (deleteNonBridgeRoot R h).1 + 1 = m := by
  have hcard := card_keptDart h.distinct
  simp only [Nat.card_fin] at hcard
  change Nat.card (KeptDart R.rootDart (R.rotation.edge R.rootDart)) / 2 + 1 = m
  omega

end CriticalCauchyCondensation.RichierPartition

public section

noncomputable section

open Equiv Equiv.Perm BGW.RandomMaps

namespace CriticalCauchyCondensation.RichierPartition.RootFaceDeletion

variable {D : Type} [Fintype D] [DecidableEq D]
variable {e v : Perm D} {a b : D} (h : RootFaceDeletion e v a b)

omit [Fintype D] in
private theorem newFace_apply_val (x : KeptDart a b) :
    ((h.vertex * h.edge) x).val =
      swap b (v b) (swap a (v a) ((v * e) x.val)) := by
  rw [h.face_eq, deleteDarts_val, h.mergedFace_left, h.mergedFace_right, h.mergedFace_kept]

omit [Fintype D] in
private theorem newFace_kept_next (x : KeptDart a b)
    (ha : (v * e) x.val ≠ a) (hb : (v * e) x.val ≠ b) :
    ((h.vertex * h.edge) x).val = (v * e) x.val := by
  have hva : (v * e) x.val ≠ v a := v.injective.ne ((h.kept_edge x.val).mpr x.2).1
  have hvb : (v * e) x.val ≠ v b := v.injective.ne ((h.kept_edge x.val).mpr x.2).2
  rw [h.newFace_apply_val, swap_apply_of_ne_of_ne ha hva, swap_apply_of_ne_of_ne hb hvb]

omit [Fintype D] in
private theorem newFace_cross (x : KeptDart a b) (hx : (v * e) x.val = b) :
    ((h.vertex * h.edge) x).val = v b := by
  rw [h.newFace_apply_val, hx, swap_apply_of_ne_of_ne h.distinct.symm h.leftKept.2.symm,
    swap_apply_left]

/-- Walking the old perimeter minus one step along the merged face reaches the start of the
other original face. This determines the second insertion corner from the perimeter alone. -/
theorem deletedCorner_of_perimeter :
    ((h.vertex * h.edge) ^ (Nat.card {x // (v * e).SameCycle b x} - 1))
        (⟨v a, h.leftKept⟩ : KeptDart a b) = ⟨v b, h.rightKept⟩ := by
  let f := v * e
  let g := h.vertex * h.edge
  have hfa : f b = v a := congrArg v h.paired_rev
  obtain ⟨r, hr, hreturn, hfirst, E, -⟩ := BGW.RandomMaps.orbitCycleDataOfFinite f b
  have hcard : Nat.card {x // f.SameCycle b x} = r := by
    rw [← Nat.card_congr E]
    simp
  have hr₂ : 2 ≤ r := by
    by_contra hn
    obtain rfl : r = 1 := by omega
    exact h.leftKept.2 (hfa.symm.trans (by simpa using hreturn))
  have havoid (j : ℕ) : (f ^ j) b ≠ a := by
    intro he
    have hc : f.SameCycle b ((f ^ j) b) := sameCycle_pow_right.mpr (SameCycle.refl _ _)
    rw [he] at hc
    exact h.distinctFaces hc.symm
  have hrun (j : ℕ) (hj : j + 1 < r) :
      ((g ^ j) h.leftDart).val = (f ^ (j + 1)) b := by
    induction j with
    | zero => simpa [leftDart] using hfa.symm
    | succ j ih =>
      have hj' : j + 1 < r := by omega
      have hnext : f ((g ^ j) h.leftDart).val = (f ^ (j + 1 + 1)) b := by
        rw [ih hj', ← mul_apply, ← pow_succ']
      have ha : f ((g ^ j) h.leftDart).val ≠ a := by rw [hnext]; exact havoid _
      have hb : f ((g ^ j) h.leftDart).val ≠ b := by
        rw [hnext]
        exact hfirst _ (by omega) hj
      rw [pow_succ' g, mul_apply, h.newFace_kept_next _ ha hb]
      exact hnext
  change (g ^ (Nat.card {x // f.SameCycle b x} - 1)) h.leftDart = h.rightDart
  rw [hcard, show r - 1 = (r - 2) + 1 by omega, pow_succ', mul_apply]
  apply Subtype.ext
  apply h.newFace_cross
  rw [hrun _ (by omega), ← mul_apply, ← pow_succ',
    show r - 2 + 1 + 1 = r by omega, hreturn]

end CriticalCauchyCondensation.RichierPartition.RootFaceDeletion

public section

noncomputable section

open Equiv Equiv.Perm BGW.RandomMaps
open BGW.RandomMaps.RootDecomposition (realize_perimeter)
open scoped NNReal

namespace CriticalCauchyCondensation.RichierPartition

/-- Adapted from BGW's private `equiv_swap` proof. -/
private theorem ccc_equiv_swap {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (a b x : α) : e (Equiv.swap a b x) = Equiv.swap (e a) (e b) (e x) := by
  by_cases ha : x = a
  · subst ha
    simp
  by_cases hb : x = b
  · subst hb
    simp
  rw [Equiv.swap_apply_of_ne_of_ne ha hb,
    Equiv.swap_apply_of_ne_of_ne (e.injective.ne ha) (e.injective.ne hb)]


private theorem card_kept_pred {D : Type} [Fintype D] [DecidableEq D] {a b : D}
    (hab : a ≠ b) (P : D → Prop) (ha : P a) (hb : P b) :
    Nat.card {x : KeptDart a b // P x.val} + 2 = Nat.card {x // P x} := by
  classical
  let a' : {x // P x} := ⟨a, ha⟩
  let b' : {x // P x} := ⟨b, hb⟩
  let equiv : {x : KeptDart a b // P x.val} ≃ KeptDart a' b' :=
    { toFun := fun x => ⟨⟨x.1.1, x.2⟩, fun h => x.1.2.1 (congrArg Subtype.val h),
        fun h => x.1.2.2 (congrArg Subtype.val h)⟩
      invFun := fun x => ⟨⟨x.1.1, fun h => x.2.1 (Subtype.ext h),
        fun h => x.2.2 (Subtype.ext h)⟩, x.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr equiv]
  exact card_keptDart (fun h => hab (congrArg Subtype.val h))

namespace RootFaceDeletion

variable {D : Type} [Fintype D] [DecidableEq D]
variable {e v : Perm D} {a b : D} (h : RootFaceDeletion e v a b)

private theorem asMap_isExt (x : KeptDart a b) :
    h.asMap.IsExt x ↔ (v * e).SameCycle a x.val ∨ (v * e).SameCycle b x.val := by
  change (h.vertex * h.edge).SameCycle (h.edge (h.edge h.leftDart)) x ↔ _
  rw [h.edge_inv, h.face_sameCycle]
  change ((v * e).SameCycle (v a) x.val ∨ ((_ ∨ _) ∧ (_ ∨ _))) ↔ _
  constructor
  · rintro (hx | ⟨_, hx⟩)
    · exact Or.inr (h.oldFace_right.trans hx)
    · exact hx
  · exact fun hx => Or.inr ⟨Or.inr h.oldFace_right, hx⟩

private theorem asMap_perimeter :
    h.asMap.perim + 2 =
      Nat.card {x // (v * e).SameCycle b x} + Nat.card {x // (v * e).SameCycle a x} := by
  classical
  let p := (v * e).SameCycle a
  let q := (v * e).SameCycle b
  have hd : Disjoint p q := by
    intro s hsp hsq x hx
    exact h.distinctFaces ((hsp x hx).trans (hsq x hx).symm)
  change Nat.card {x // h.asMap.IsExt x} + 2 = _
  rw [Nat.card_congr (Equiv.subtypeEquivRight h.asMap_isExt)]
  rw [card_kept_pred h.distinct (fun x => p x ∨ q x)
    (Or.inl (SameCycle.refl _ _)) (Or.inr (SameCycle.refl _ _))]
  rw [Nat.card_congr (subtypeOrEquiv p q hd), Nat.card_sum, add_comm]

end RootFaceDeletion

/-- The non-bridge surgery joins the two incident face boundaries and loses the two root darts. -/
theorem deleteNonBridgeRoot_perimeter {m : ℕ} (R : RawBoundaryMap m)
    (h : RootFaceDeletion R.rotation.edge R.rotation.vertex R.rootDart
      (R.rotation.edge R.rootDart)) :
    (deleteNonBridgeRoot R h).2.perimeter + 2 =
      R.perimeter + R.rotation.faceDegree (orbit R.rotation.facePerm R.rootDart) := by
  unfold deleteNonBridgeRoot
  rw [realize_perimeter, h.asMap_perimeter]
  congr 1
  unfold PlanarRotationSystem.faceDegree
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro d
  rw [orbit_eq_mk, orbit_eq_mk, Quotient.eq]
  exact ⟨SameCycle.symm, SameCycle.symm⟩


end CriticalCauchyCondensation.RichierPartition

public section

noncomputable section

open Equiv Equiv.Perm BGW.RandomMaps
open BGW.RandomMaps.RootDecomposition (AIso realize_eq_iff toA_valid sigma_eq_iff)

namespace CriticalCauchyCondensation.RichierPartition

private def sumRootEquiv {D : Type} [DecidableEq D] {a b : D} (hab : a ≠ b) :
    KeptDart a b ⊕ Bool ≃ D where
  toFun := Sum.elim Subtype.val (fun t => if t then a else b)
  invFun x := if ha : x = a then Sum.inr true else
    if hb : x = b then Sum.inr false else Sum.inl ⟨x, ha, hb⟩
  left_inv := by
    rintro (⟨x, hx, hx'⟩ | t)
    · simp [hx, hx']
    · cases t <;> simp [hab.symm]
  right_inv := by
    intro x
    by_cases ha : x = a
    · simp [ha]
    by_cases hb : x = b
    · subst x
      simp [hab.symm]
    · simp [ha, hb]

namespace RootFaceDeletion

variable {D E : Type} [DecidableEq D] [DecidableEq E]
variable {e v : Perm D} {a b : D} (h : RootFaceDeletion e v a b)
variable {e' v' : Perm E} {a' b' : E} (h' : RootFaceDeletion e' v' a' b')

private def extendKept (T : KeptDart a b ≃ KeptDart a' b') : D ≃ E :=
  (sumRootEquiv h.distinct).symm.trans ((Equiv.sumCongr T (Equiv.refl Bool)).trans
    (sumRootEquiv h'.distinct))

private theorem extendKept_kept (T : KeptDart a b ≃ KeptDart a' b') (x : KeptDart a b) :
    h.extendKept h' T x.val = (T x).val := by
  change (sumRootEquiv h'.distinct) ((Equiv.sumCongr T (Equiv.refl Bool))
    ((sumRootEquiv h.distinct).symm ((sumRootEquiv h.distinct) (Sum.inl x)))) = _
  rw [symm_apply_apply]
  rfl

private theorem extendKept_left (T : KeptDart a b ≃ KeptDart a' b') :
    h.extendKept h' T a = a' := by
  change (sumRootEquiv h'.distinct) ((Equiv.sumCongr T (Equiv.refl Bool))
    ((sumRootEquiv h.distinct).symm ((sumRootEquiv h.distinct) (Sum.inr true)))) = _
  rw [symm_apply_apply]
  rfl

private theorem extendKept_right (T : KeptDart a b ≃ KeptDart a' b') :
    h.extendKept h' T b = b' := by
  change (sumRootEquiv h'.distinct) ((Equiv.sumCongr T (Equiv.refl Bool))
    ((sumRootEquiv h.distinct).symm ((sumRootEquiv h.distinct) (Sum.inr false)))) = _
  rw [symm_apply_apply]
  rfl

private theorem extendKept_edge (T : KeptDart a b ≃ KeptDart a' b')
    (he : ∀ x, T (h.edge x) = h'.edge (T x)) (x : D) :
    h.extendKept h' T (e x) = e' (h.extendKept h' T x) := by
  by_cases ha : x = a
  · subst x
    rw [h.paired, h.extendKept_right, h.extendKept_left, h'.paired]
  by_cases hb : x = b
  · subst x
    rw [h.paired_rev, h.extendKept_left, h.extendKept_right, h'.paired_rev]
  let x' : KeptDart a b := ⟨x, ha, hb⟩
  change h.extendKept h' T (h.edge x').val = e' (h.extendKept h' T x'.val)
  rw [h.extendKept_kept, h.extendKept_kept, he]
  rfl

private theorem extendKept_bypass (T : KeptDart a b ≃ KeptDart a' b')
    (hv : ∀ x, T (h.vertex x) = h'.vertex (T x)) (x : D) :
    h.extendKept h' T (bypassDarts v a b x) = bypassDarts v' a' b' (h.extendKept h' T x) := by
  by_cases ha : x = a
  · subst x
    rw [bypassDarts_fix_left h.distinct h.rightKept.1, h.extendKept_left,
      bypassDarts_fix_left h'.distinct h'.rightKept.1]
  by_cases hb : x = b
  · subst x
    rw [bypassDarts_fix_right h.distinct h.rightKept.1, h.extendKept_right,
      bypassDarts_fix_right h'.distinct h'.rightKept.1]
  let x' : KeptDart a b := ⟨x, ha, hb⟩
  change h.extendKept h' T (h.vertex x').val = bypassDarts v' a' b' (h.extendKept h' T x'.val)
  rw [h.extendKept_kept, h.extendKept_kept, hv]
  rfl

private theorem extendKept_vertex (T : KeptDart a b ≃ KeptDart a' b')
    (hv : ∀ x, T (h.vertex x) = h'.vertex (T x))
    (hl : T h.leftDart = h'.leftDart) (hr : T h.rightDart = h'.rightDart) (x : D) :
    h.extendKept h' T (v x) = v' (h.extendKept h' T x) := by
  have ha : h.extendKept h' T (v a) = v' a' := by
    change h.extendKept h' T h.leftDart.val = h'.leftDart.val
    rw [h.extendKept_kept, hl]
  have hb : h.extendKept h' T (v b) = v' b' := by
    change h.extendKept h' T h.rightDart.val = h'.rightDart.val
    rw [h.extendKept_kept, hr]
  have hback : swap a (v a) (swap b (v b) (bypassDarts v a b x)) = v x := by
    rw [bypassDarts_apply, swap_apply_self, swap_apply_self]
  rw [← hback, ccc_equiv_swap, ccc_equiv_swap, h.extendKept_left, h.extendKept_right, ha, hb,
    h.extendKept_bypass h' T hv, bypassDarts_apply, swap_apply_self, swap_apply_self]

private theorem deletedIso_recovers [Fintype D] [Fintype E]
    (hperim : Nat.card {x // (v * e).SameCycle b x} = Nat.card {x // (v' * e').SameCycle b' x})
    (hi : AIso h.asMap h'.asMap) :
    ∃ T : D ≃ E, (∀ x, T (e x) = e' (T x)) ∧ (∀ x, T (v x) = v' (T x)) ∧ T a = a' := by
  obtain ⟨T, he, hv, ht⟩ := hi
  change ∀ x, T (h.edge x) = h'.edge (T x) at he
  change ∀ x, T (h.vertex x) = h'.vertex (T x) at hv
  have hl : T h.leftDart = h'.leftDart := by
    have hh := he h.asMap.root
    change T (h.edge (h.edge h.leftDart)) = h'.edge (T h.asMap.root) at hh
    rw [h.edge_inv, ht] at hh
    change T h.leftDart = h'.edge (h'.edge h'.leftDart) at hh
    simpa only [h'.edge_inv] using hh
  have hp (n : ℕ) (x : KeptDart a b) :
      T (((h.vertex * h.edge) ^ n) x) = ((h'.vertex * h'.edge) ^ n) (T x) := by
    induction n with
    | zero => simp
    | succ n ih => simp only [pow_succ', mul_apply, hv, he, ih]
  have hr : T h.rightDart = h'.rightDart := by
    have hL := h.deletedCorner_of_perimeter
    have hR := h'.deletedCorner_of_perimeter
    change ((h.vertex * h.edge) ^ (Nat.card {x // (v * e).SameCycle b x} - 1))
      h.leftDart = h.rightDart at hL
    change ((h'.vertex * h'.edge) ^ (Nat.card {x // (v' * e').SameCycle b' x} - 1))
      h'.leftDart = h'.rightDart at hR
    rw [← hL, hp, hl, hperim, hR]
  exact ⟨h.extendKept h' T, h.extendKept_edge h' T he, h.extendKept_vertex h' T hv hl hr,
    h.extendKept_left h' T⟩

end RootFaceDeletion

/-- At fixed input perimeter, the deleted rooted map determines the original rooted map. -/
theorem deleteNonBridgeRoot_inj_at_perimeter {m n : ℕ}
    (R : RawBoundaryMap m) (S : RawBoundaryMap n)
    (hR : RootFaceDeletion R.rotation.edge R.rotation.vertex R.rootDart
      (R.rotation.edge R.rootDart))
    (hS : RootFaceDeletion S.rotation.edge S.rotation.vertex S.rootDart
      (S.rotation.edge S.rootDart))
    (hp : R.perimeter = S.perimeter)
    (he : deleteNonBridgeRoot R hR = deleteNonBridgeRoot S hS) :
    (⟨m, BoundaryMap.ofRaw R⟩ : Σ m, BoundaryMap m) = ⟨n, BoundaryMap.ofRaw S⟩ := by
  unfold deleteNonBridgeRoot at he
  have hi := (realize_eq_iff (hR.asMap_valid R.rotation.connected (toA_valid R).2.2.2)
    (hS.asMap_valid S.rotation.connected (toA_valid S).2.2.2)).mp he
  apply (sigma_eq_iff R S).mpr
  exact hR.deletedIso_recovers hS hp hi

namespace RootFaceDeletion

/-- Deletion is compatible with conjugacy of the original rotations and root. -/
private theorem asMap_congr {D E : Type} [DecidableEq D] [DecidableEq E]
    {e v : Perm D} {a b : D} {e' v' : Perm E} {a' b' : E}
    (h : RootFaceDeletion e v a b) (h' : RootFaceDeletion e' v' a' b')
    (T : D ≃ E) (he : ∀ x, T (e x) = e' (T x)) (hv : ∀ x, T (v x) = v' (T x))
    (hr : T a = a') : AIso h.asMap h'.asMap := by
  have hb : T b = b' := by rw [← h.paired, he, hr, h'.paired]
  let T' : KeptDart a b ≃ KeptDart a' b' :=
    T.subtypeEquiv (fun x => by
      rw [← hb, ← hr]
      exact and_congr T.injective.eq_iff.not.symm T.injective.eq_iff.not.symm)
  have hEdge (x : KeptDart a b) : T' (h.edge x) = h'.edge (T' x) := Subtype.ext (he x.val)
  have hVert (x : KeptDart a b) : T' (h.vertex x) = h'.vertex (T' x) := by
    apply Subtype.ext
    change T ((h.vertex x).val) = (h'.vertex (T' x)).val
    rw [RootFaceDeletion.vertex, RootFaceDeletion.vertex, deleteDarts_val, deleteDarts_val,
      ccc_equiv_swap, ccc_equiv_swap, hv, hv, hv, hr, hb]
    rfl
  refine ⟨T', hEdge, hVert, ?_⟩
  change T' (h.edge h.leftDart) = h'.edge h'.leftDart
  rw [hEdge]
  congr 1
  apply Subtype.ext
  change T (v a) = v' a'
  rw [hv, hr]

end RootFaceDeletion

/-- Root renaming commutes with the non-bridge deletion. -/
theorem deleteNonBridgeRoot_congr {m : ℕ} {R S : RawBoundaryMap m}
    (iso : RawBoundaryMapIso R S)
    (hR : RootFaceDeletion R.rotation.edge R.rotation.vertex R.rootDart
      (R.rotation.edge R.rootDart))
    (hS : RootFaceDeletion S.rotation.edge S.rotation.vertex S.rootDart
      (S.rotation.edge S.rootDart)) :
    deleteNonBridgeRoot R hR = deleteNonBridgeRoot S hS := by
  obtain ⟨T, he, hv, hr⟩ := rawBoundaryMapIso_iff.mp iso
  unfold deleteNonBridgeRoot
  exact (realize_eq_iff (hR.asMap_valid R.rotation.connected (toA_valid R).2.2.2)
    (hS.asMap_valid S.rotation.connected (toA_valid S).2.2.2)).mpr
      (hR.asMap_congr hS T he hv hr)

end CriticalCauchyCondensation.RichierPartition

public section

noncomputable section

open Equiv Equiv.Perm BGW.RandomMaps
open BGW.RandomMaps.RootDecomposition (orbitEquiv aiso_toRaw iso_face)
open scoped NNReal BigOperators Classical

namespace CriticalCauchyCondensation.RichierPartition

private theorem orbit_eq_iff {D : Type} (p : Perm D) (x y : D) :
    orbit p x = orbit p y ↔ p.SameCycle x y := by
  rw [orbit_eq_mk, orbit_eq_mk, Quotient.eq]
  rfl

private theorem orbit_out {D : Type} (p : Perm D) (F : OrbitClass p) :
    orbit p F.out = F := by
  rw [orbit_eq_mk]
  exact Quotient.out_eq F

namespace RootFaceDeletion

variable {D : Type} [Fintype D] [DecidableEq D]
variable {e v : Perm D} {a b : D} (h : RootFaceDeletion e v a b)

private abbrev OtherOldFace (_ : RootFaceDeletion e v a b) :=
  {F : OrbitClass (v * e) // F ≠ orbit (v * e) a ∧ F ≠ orbit (v * e) b}

private abbrev OtherNewFace (h : RootFaceDeletion e v a b) :=
  {F : OrbitClass (h.vertex * h.edge) // F ≠ orbit (h.vertex * h.edge) h.leftDart}

private theorem otherNewFace_iff (x : KeptDart a b) :
    orbit (h.vertex * h.edge) x ≠ orbit (h.vertex * h.edge) h.leftDart ↔
      ¬ ((v * e).SameCycle a x.val ∨ (v * e).SameCycle b x.val) := by
  rw [ne_comm]
  change (¬ orbit (h.vertex * h.edge) h.leftDart = orbit (h.vertex * h.edge) x) ↔ _
  rw [orbit_eq_iff]
  have hx := h.asMap_isExt x
  change (h.vertex * h.edge).SameCycle (h.edge (h.edge h.leftDart)) x ↔ _ at hx
  rw [h.edge_inv] at hx
  exact hx.not

private theorem otherFace_sameCycle (x y : KeptDart a b)
    (hx : ¬ ((v * e).SameCycle a x.val ∨ (v * e).SameCycle b x.val)) :
    (h.vertex * h.edge).SameCycle x y ↔ (v * e).SameCycle x.val y.val := by
  rw [h.face_sameCycle]
  exact ⟨fun hs => hs.elim id fun hz => (hx hz.1).elim, Or.inl⟩

private def oldFaceDart (F : h.OtherOldFace) : KeptDart a b :=
  ⟨F.val.out, fun hx => F.2.1 (by simpa only [hx] using (orbit_out _ F.val).symm),
    fun hx => F.2.2 (by simpa only [hx] using (orbit_out _ F.val).symm)⟩

omit [Fintype D] [DecidableEq D] in
private theorem oldFaceDart_spec (F : h.OtherOldFace) :
    ¬ ((v * e).SameCycle a (h.oldFaceDart F).val ∨
      (v * e).SameCycle b (h.oldFaceDart F).val) := by
  rw [← orbit_eq_iff, ← orbit_eq_iff]
  change ¬ (orbit (v * e) a = orbit (v * e) F.val.out ∨
    orbit (v * e) b = orbit (v * e) F.val.out)
  rw [orbit_out]
  exact fun hs => hs.elim (fun ha => F.2.1 ha.symm) (fun hb => F.2.2 hb.symm)

private def otherFaceToNew (F : h.OtherOldFace) : h.OtherNewFace :=
  ⟨orbit (h.vertex * h.edge) (h.oldFaceDart F),
    (h.otherNewFace_iff _).mpr (h.oldFaceDart_spec F)⟩

private def otherFaceEquiv : h.OtherOldFace ≃ h.OtherNewFace :=
  Equiv.ofBijective h.otherFaceToNew (by
    constructor
    · intro F G he
      apply Subtype.ext
      have hh := congrArg Subtype.val he
      change orbit (h.vertex * h.edge) (h.oldFaceDart F) =
        orbit (h.vertex * h.edge) (h.oldFaceDart G) at hh
      rw [orbit_eq_iff, h.otherFace_sameCycle _ _ (h.oldFaceDart_spec F),
        ← orbit_eq_iff] at hh
      change orbit (v * e) F.val.out = orbit (v * e) G.val.out at hh
      simpa only [orbit_out] using hh
    · intro G
      let x : KeptDart a b := G.val.out
      have hG : orbit (h.vertex * h.edge) x = G.val := orbit_out _ _
      have hx := (h.otherNewFace_iff x).mp (hG ▸ G.2)
      let F : h.OtherOldFace := ⟨orbit (v * e) x.val,
        fun he => hx (Or.inl ((orbit_eq_iff _ _ _).mp he.symm)),
        fun he => hx (Or.inr ((orbit_eq_iff _ _ _).mp he.symm))⟩
      refine ⟨F, Subtype.ext ?_⟩
      change orbit (h.vertex * h.edge) (h.oldFaceDart F) = G.val
      rw [← hG, orbit_eq_iff, h.otherFace_sameCycle _ _ (h.oldFaceDart_spec F),
        ← orbit_eq_iff]
      exact orbit_out _ _)

private theorem otherFace_degree (F : h.OtherOldFace) :
    Nat.card {x // orbit (v * e) x = F.val} =
      Nat.card {x // orbit (h.vertex * h.edge) x = (h.otherFaceEquiv F).val} := by
  have hkept (x : D) (hx : orbit (v * e) x = F.val) : x ≠ a ∧ x ≠ b :=
    ⟨fun ha => F.2.1 (ha ▸ hx.symm), fun hb => F.2.2 (hb ▸ hx.symm)⟩
  have he (x : KeptDart a b) : orbit (v * e) x.val = F.val ↔
      orbit (h.vertex * h.edge) x = (h.otherFaceEquiv F).val := by
    change orbit (v * e) x.val = F.val ↔
      orbit (h.vertex * h.edge) x = orbit (h.vertex * h.edge) (h.oldFaceDart F)
    rw [show orbit (h.vertex * h.edge) x = orbit (h.vertex * h.edge) (h.oldFaceDart F) ↔
      orbit (h.vertex * h.edge) (h.oldFaceDart F) = orbit (h.vertex * h.edge) x from eq_comm,
      orbit_eq_iff, h.otherFace_sameCycle _ _ (h.oldFaceDart_spec F),
      ← orbit_eq_iff]
    change orbit (v * e) x.val = F.val ↔ orbit (v * e) F.val.out = orbit (v * e) x.val
    rw [orbit_out]
    exact eq_comm
  apply Nat.card_congr
  exact
    { toFun := fun x => ⟨⟨x.val, hkept x.val x.2⟩, (he _).mp x.2⟩
      invFun := fun x => ⟨x.val.val, (he _).mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end RootFaceDeletion

private def faceFactor (q : ℕ → ℝ≥0) {D : Type} (p : Perm D) (F : OrbitClass p) : ℝ≥0 :=
  let d := Nat.card {x // orbit p x = F}
  if Even d then q (d / 2) else 0

private def faceProduct (q : ℕ → ℝ≥0) {D : Type} [Fintype D] (p : Perm D) (r : D) : ℝ≥0 :=
  ∏ F ∈ Finset.univ.erase (orbit p r), faceFactor q p F

private theorem faceProduct_conj (q : ℕ → ℝ≥0) {D E : Type} [Fintype D] [Fintype E]
    {p : Perm D} {p' : Perm E} (E' : D ≃ E) (he : ∀ x, E' (p x) = p' (E' x)) (r : D) :
    faceProduct q p r = faceProduct q p' (E' r) := by
  classical
  unfold faceProduct
  apply Finset.prod_equiv (RootDecomposition.orbitEquiv E' he)
  · intro F
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    change F ≠ orbit p r ↔ RootDecomposition.orbitEquiv E' he F ≠ RootDecomposition.orbitEquiv E' he (orbit p r)
    exact (RootDecomposition.orbitEquiv E' he).injective.eq_iff.not.symm
  · intro F _
    have hdeg : Nat.card {x // orbit p x = F} =
        Nat.card {x // orbit p' x = RootDecomposition.orbitEquiv E' he F} := by
      apply Nat.card_congr (E'.subtypeEquiv ?_)
      intro d
      change orbit p d = F ↔ RootDecomposition.orbitEquiv E' he (orbit p d) = RootDecomposition.orbitEquiv E' he F
      exact (RootDecomposition.orbitEquiv E' he).injective.eq_iff.symm
    unfold faceFactor
    rw [hdeg]

private theorem faceProduct_delete {D : Type} [Fintype D] [DecidableEq D]
    {e v : Perm D} {a b : D} (h : RootFaceDeletion e v a b) (q : ℕ → ℝ≥0) :
    faceProduct q (v * e) b =
      faceFactor q (v * e) (orbit (v * e) a) * faceProduct q (h.vertex * h.edge) h.leftDart := by
  classical
  have hne : orbit (v * e) a ≠ orbit (v * e) b :=
    fun he => h.distinctFaces ((orbit_eq_iff _ _ _).mp he)
  have hmem : orbit (v * e) a ∈ Finset.univ.erase (orbit (v * e) b) :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  unfold faceProduct
  rw [← Finset.mul_prod_erase _ _ hmem]
  congr 1
  rw [Finset.prod_subtype (p := fun F => F ≠ orbit (v * e) a ∧ F ≠ orbit (v * e) b)
    _ (by simp), Finset.prod_subtype (p := fun F => F ≠ orbit (h.vertex * h.edge) h.leftDart)
    _ (by simp)]
  apply Fintype.prod_equiv h.otherFaceEquiv
  intro F
  unfold faceFactor
  rw [h.otherFace_degree F]

/-- Root deletion in the distinct-face case removes exactly the weight of the newly exposed face. -/
theorem deleteNonBridgeRoot_weight {m : ℕ} (R : RawBoundaryMap m)
    (h : RootFaceDeletion R.rotation.edge R.rotation.vertex R.rootDart
      (R.rotation.edge R.rootDart)) (q : ℕ → ℝ≥0) :
    rawFillingWeight q R =
      (if Even (R.rotation.faceDegree (orbit R.rotation.facePerm R.rootDart)) then
        q (R.rotation.faceDegree (orbit R.rotation.facePerm R.rootDart) / 2) else 0) *
        fillingWeight q (deleteNonBridgeRoot R h) := by
  unfold deleteNonBridgeRoot BGW.RandomMaps.RootDecomposition.realize
  rw [fillingWeight_ofRaw]
  let S := BGW.RandomMaps.RootDecomposition.toRaw
    (h.asMap_valid R.rotation.connected
      (BGW.RandomMaps.RootDecomposition.toA_valid R).2.2.2)
  change faceProduct q (R.rotation.vertex * R.rotation.edge) (R.rotation.edge R.rootDart) =
    faceFactor q (R.rotation.vertex * R.rotation.edge)
      (orbit R.rotation.facePerm R.rootDart) *
    faceProduct q (S.rotation.vertex * S.rotation.edge) (S.rotation.edge S.rootDart)
  rw [faceProduct_delete h]
  congr 1
  obtain ⟨E, hα, hσ, hr⟩ := aiso_toRaw
    (h.asMap_valid R.rotation.connected
      (BGW.RandomMaps.RootDecomposition.toA_valid R).2.2.2)
  have hφ : ∀ d, E ((h.vertex * h.edge) d) =
      (S.rotation.vertex * S.rotation.edge) (E d) := iso_face hα hσ
  have he : E h.leftDart = S.rotation.edge S.rootDart := by
    have hh := hα h.asMap.root
    change E (h.edge (h.edge h.leftDart)) = S.rotation.edge (E h.asMap.root) at hh
    rw [h.edge_inv, hr] at hh
    exact hh
  rw [faceProduct_conj q E hφ, he]

end CriticalCauchyCondensation.RichierPartition

public section

noncomputable section

open Equiv Equiv.Perm BGW.RandomMaps
open BGW.RandomMaps.RootDecomposition (AMap AIso toRaw aiso_toRaw toA toA_valid realize
  realize_eq_iff sigma_eq_iff conj_sameCycle iso_face)
open scoped ENNReal NNReal

namespace CriticalCauchyCondensation.RichierPartition

/-- Split the external face of a disk so that the new external face has perimeter `2*n`
and the other face has degree `2*(j+2)`. Deleting the new root edge recovers the disk. -/
theorem exists_nonBridgeInsertion {m n j : ℕ} (S : RawBoundaryMap m) (hn : 0 < n)
    (hp : S.perimeter = 2 * (n + j + 1)) :
    ∃ (m' : ℕ) (R : RawBoundaryMap m')
      (hR : RootFaceDeletion R.rotation.edge R.rotation.vertex R.rootDart
        (R.rotation.edge R.rootDart)),
      R.perimeter = 2 * n ∧ ¬ R.IsExternal R.rootDart ∧
        R.rotation.faceDegree (orbit R.rotation.facePerm R.rootDart) = 2 * (j + 2) ∧
        deleteNonBridgeRoot R hR = ⟨m, BoundaryMap.ofRaw S⟩ := by
  let e := S.rotation.edge
  let v := S.rotation.vertex
  let x := e S.rootDart
  let k := 2 * n - 1
  let y := ((v * e) ^ k) x
  let I : AMap (Fin (2 * m) ⊕ Bool) :=
    ⟨RootInsertion.edge e, RootInsertion.vertex v x y, RootInsertion.root⟩
  have hk : 0 < k := by dsimp [k]; omega
  have hkr : k < Nat.card {z // (v * e).SameCycle x z} := by
    change k < S.perimeter
    dsimp [k]
    omega
  obtain ⟨hxy, hdistinct, hperim⟩ := RootInsertion.insertedFace_spec e v x k hk hkr
  have hI : RootFaceDeletion I.edge I.vertex I.root RootInsertion.reverseRoot :=
    ⟨RootInsertion.edge_inv S.rotation.edge_involutive,
      RootInsertion.edge_free S.rotation.edge_fixedPointFree, rfl, hdistinct,
      by rw [show I.vertex I.root = Sum.inl x from RootInsertion.vertex_root v x y]; simp [I],
      by rw [show I.vertex RootInsertion.reverseRoot = Sum.inl y from
        RootInsertion.vertex_reverse v hxy]; simp [I]⟩
  have hValid : I.Valid :=
    ⟨hI.edge_involutive, hI.edge_fixedPointFree,
      RootInsertion.connected hxy hI S.rotation.connected,
      RootInsertion.genus hxy hI (toA_valid S).2.2.2⟩
  let R := toRaw hValid
  have hiso : AIso I (toA R) := aiso_toRaw hValid
  obtain ⟨T, he, hv, hroot⟩ := hiso
  change T I.root = R.rootDart at hroot
  have hrev : T RootInsertion.reverseRoot = R.rotation.edge R.rootDart := by
    have hh := he I.root
    change T RootInsertion.reverseRoot = R.rotation.edge (T I.root) at hh
    rwa [hroot] at hh
  have hφ : ∀ z, T (I.face z) = R.rotation.facePerm (T z) := iso_face he hv
  have hnot : ¬ R.IsExternal R.rootDart := by
    intro hext
    change R.rotation.facePerm.SameCycle (R.rotation.edge R.rootDart) R.rootDart at hext
    rw [← hrev, ← hroot, conj_sameCycle T hφ] at hext
    exact hdistinct hext.symm
  have hR : RootFaceDeletion R.rotation.edge R.rotation.vertex R.rootDart
      (R.rotation.edge R.rootDart) := by
    refine rawRootFaceDeletion R hnot ?_ ?_
    · intro h
      rw [← hroot, ← hφ] at h
      have hh := T.injective h
      change (RootInsertion.vertex v x y * RootInsertion.edge e) RootInsertion.root =
        RootInsertion.root at hh
      rw [RootInsertion.face_root e v hxy] at hh
      cases hh
    · intro h
      rw [← hrev, ← hφ] at h
      have hh := T.injective h
      change (RootInsertion.vertex v x y * RootInsertion.edge e) RootInsertion.reverseRoot =
        RootInsertion.reverseRoot at hh
      rw [RootInsertion.face_reverse e v x y] at hh
      cases hh
  have hper : R.perimeter = 2 * n := by
    have h := (show AIso I (toA R) from ⟨T, he, hv, hroot⟩).perim_eq
    change Nat.card {z // (RootInsertion.vertex v x y * RootInsertion.edge e).SameCycle
      RootInsertion.reverseRoot z} = R.perimeter at h
    rw [hperim] at h
    dsimp [k] at h
    omega
  have hDel : deleteNonBridgeRoot R hR = ⟨m, BoundaryMap.ofRaw S⟩ := by
    let V := hI.asMap_valid hValid.2.2.1 hValid.2.2.2
    have hA : AIso hI.asMap hR.asMap := hI.asMap_congr hR T he hv hroot
    have hB : AIso (toA S) hI.asMap := by
      refine ⟨RootInsertion.oldDarts, RootInsertion.oldDarts_edge hI,
        RootInsertion.oldDarts_vertex hxy hI, ?_⟩
      change RootInsertion.oldDarts S.rootDart = hI.edge (RootInsertion.oldDarts x)
      rw [← RootInsertion.oldDarts_edge hI]
      exact congrArg RootInsertion.oldDarts (S.rotation.edge_involutive S.rootDart).symm
    have hrV := hR.asMap_valid R.rotation.connected (toA_valid R).2.2.2
    have hEq := (realize_eq_iff hrV V).mpr hA.symm
    unfold deleteNonBridgeRoot
    change realize hR.asMap hrV = _
    rw [hEq]
    exact (sigma_eq_iff _ S).mpr ((aiso_toRaw V).symm.trans hB.symm)
  refine ⟨_, R, hR, hper, hnot, ?_, hDel⟩
  have hdegree := deleteNonBridgeRoot_perimeter R hR
  rw [hDel, BoundaryMap.perimeter_ofRaw, hp, hper] at hdegree
  omega


end CriticalCauchyCondensation.RichierPartition

module

public import BGW.RandomMaps.Scoop
import all BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxMaps

/-! Removing two darts from a finite permutation by bypassing each removed dart in its cycle. -/

public section

noncomputable section

open Equiv Equiv.Perm BGW.RandomMaps
open BGW.RandomMaps.RootDecomposition (insert_sameCycle card_split card_orbit_split)

namespace CriticalCauchyCondensation.RichierPartition

section

variable {D : Type} [DecidableEq D]

/-- The two darts that are removed are fixed by the modified permutation. -/
@[expose] def bypassDarts (p : Perm D) (a b : D) : Perm D :=
  (swap b (p b) * swap a (p a)) * p

theorem bypassDarts_apply (p : Perm D) (a b x : D) :
    bypassDarts p a b x = swap b (p b) (swap a (p a) (p x)) := rfl

theorem bypassDarts_fix_left {p : Perm D} {a b : D}
    (hab : a ≠ b) (hb : p b ≠ a) : bypassDarts p a b a = a := by
  rw [bypassDarts_apply, swap_apply_right]
  exact swap_apply_of_ne_of_ne hab (Ne.symm hb)

theorem bypassDarts_fix_right {p : Perm D} {a b : D}
    (hab : a ≠ b) (hb : p b ≠ a) : bypassDarts p a b b = b := by
  rw [bypassDarts_apply, swap_apply_of_ne_of_ne hb (p.injective.ne hab.symm),
    swap_apply_right]

/-- The surviving darts of an edge deletion. -/
abbrev KeptDart (a b : D) := {x : D // x ≠ a ∧ x ≠ b}

omit [DecidableEq D] in
theorem kept_iff_of_fixed {p : Perm D} {a b : D}
    (ha : p a = a) (hb : p b = b) (x : D) :
    (p x ≠ a ∧ p x ≠ b) ↔ (x ≠ a ∧ x ≠ b) := by
  have h₁ : p x = a ↔ x = a := by nth_rw 1 [← ha]; exact p.apply_eq_iff_eq
  have h₂ : p x = b ↔ x = b := by nth_rw 1 [← hb]; exact p.apply_eq_iff_eq
  exact and_congr h₁.not h₂.not

/-- The permutation on the surviving darts when two points are already fixed. -/
@[expose] def restrictDarts (p : Perm D) (a b : D)
    (ha : p a = a) (hb : p b = b) : Perm (KeptDart a b) :=
  p.subtypePerm (kept_iff_of_fixed ha hb)

/-- Remove two darts whose cycles each contain a surviving dart. -/
@[expose] def deleteDarts (p : Perm D) (a b : D) (hab : a ≠ b) (hb : p b ≠ a) :
    Perm (KeptDart a b) :=
  restrictDarts (bypassDarts p a b) a b (bypassDarts_fix_left hab hb) (bypassDarts_fix_right hab hb)

theorem deleteDarts_val (p : Perm D) (a b : D) (hab : a ≠ b) (hb : p b ≠ a)
    (x : KeptDart a b) :
    (deleteDarts p a b hab hb x).val = swap b (p b) (swap a (p a) (p x.val)) := rfl

private theorem isolate_sameCycle [Fintype D] (p : Perm D) (a : D)
    {x y : D} (hx : x ≠ a) (hy : y ≠ a) :
    (swap a (p a) * p).SameCycle x y ↔ p.SameCycle x y := by
  by_cases ha : p a = a
  · rw [ha, swap_self, ← Perm.one_def, one_mul]
  · let q := swap a (p a) * p
    have hqa : q a = a := swap_apply_right _ _
    have hq : swap a (p a) * q = p := by simp [q, ← mul_assoc]
    have h := insert_sameCycle hqa ha hx hy
    rwa [hq, iff_comm] at h

theorem deleteDarts_sameCycle [Fintype D] {p : Perm D} {a b : D}
    (hab : a ≠ b) (hb : p b ≠ a) (x y : KeptDart a b) :
    (deleteDarts p a b hab hb).SameCycle x y ↔ p.SameCycle x.val y.val := by
  unfold deleteDarts restrictDarts
  rw [Perm.sameCycle_subtypePerm]
  have h : (swap a (p a) * p) b = p b :=
    swap_apply_of_ne_of_ne hb (p.injective.ne hab.symm)
  unfold bypassDarts
  rw [mul_assoc, ← h, isolate_sameCycle _ _ x.2.2 y.2.2, isolate_sameCycle _ _ x.2.1 y.2.1]

end

section

variable {D : Type} [Fintype D] [DecidableEq D]

private def removedDartsEquiv {a b : D} (hab : a ≠ b) :
    {x : D // ¬ (x ≠ a ∧ x ≠ b)} ≃ Bool where
  toFun x := decide (x.val = a)
  invFun t := if t then ⟨a, fun h => h.1 rfl⟩ else ⟨b, fun h => h.2 rfl⟩
  left_inv := by
    rintro ⟨x, hx⟩
    by_cases h : x = a
    · subst x
      simp
    · have h' : x = b := by
        by_contra hb
        exact hx ⟨h, hb⟩
      subst x
      simp [h]
  right_inv := by intro t; cases t <;> simp [hab.symm]

theorem card_keptDart {a b : D} (hab : a ≠ b) :
    Nat.card (KeptDart a b) + 2 = Nat.card D := by
  have h := Nat.card_congr (sumCompl (fun x : D => x ≠ a ∧ x ≠ b))
  rw [Nat.card_sum, Nat.card_congr (removedDartsEquiv hab)] at h
  simpa using h

theorem card_orbit_restrictDarts {p : Perm D} {a b : D}
    (hab : a ≠ b) (ha : p a = a) (hb : p b = b) :
    Nat.card (OrbitClass (restrictDarts p a b ha hb)) + 2 = Nat.card (OrbitClass p) := by
  have h := card_orbit_split p (fun x => x ≠ a ∧ x ≠ b) (kept_iff_of_fixed ha hb)
  have he (x : {x : D // ¬ (x ≠ a ∧ x ≠ b)}) :
      (p.subtypePerm (p := fun x => ¬ (x ≠ a ∧ x ≠ b)) (fun d => (kept_iff_of_fixed ha hb d).not)) x = x := by
    apply Subtype.ext
    change p x.val = x.val
    by_cases hxa : x.val = a
    · rw [hxa, ha]
    · have hxb : x.val = b := by
        by_contra hxb
        exact x.2 ⟨hxa, hxb⟩
      rw [hxb, hb]
  have htwo :
      Nat.card (OrbitClass (p.subtypePerm (p := fun x => ¬ (x ≠ a ∧ x ≠ b)) (fun d => (kept_iff_of_fixed ha hb d).not))) = 2 := by
    rw [BGW.RandomMaps.RootDecomposition.card_orbit_conj (removedDartsEquiv hab)
      (g := (1 : Perm Bool)) (fun d => by rw [he, one_apply])]
    exact BGW.RandomMaps.RootDecomposition.card_orbit_one_bool
  rw [htwo] at h
  exact h.symm

/-- Bypassing two darts that each have a surviving successor preserves the number of cycles
after restricting to the surviving darts. -/
theorem card_orbit_deleteDarts {p : Perm D} {a b : D}
    (hab : a ≠ b) (ha : p a ≠ a) (hb : p b ≠ a) (hb' : p b ≠ b) :
    Nat.card (OrbitClass (deleteDarts p a b hab hb)) = Nat.card (OrbitClass p) := by
  let q := swap a (p a) * p
  have hq : q b = p b := swap_apply_of_ne_of_ne hb (p.injective.ne hab.symm)
  have hq' := card_split ha.symm (sameCycle_apply_right.mpr (SameCycle.refl p a))
  change Nat.card (OrbitClass q) = Nat.card (OrbitClass p) + 1 at hq'
  have hr' := card_split (show b ≠ q b by rw [hq]; exact hb'.symm)
    (sameCycle_apply_right.mpr (SameCycle.refl q b))
  have hr : swap b (q b) * q = bypassDarts p a b := by
    rw [hq]
    exact (mul_assoc _ _ _).symm
  rw [hr] at hr'
  have h := card_orbit_restrictDarts hab (bypassDarts_fix_left (p := p) hab hb)
    (bypassDarts_fix_right (p := p) hab hb)
  change Nat.card (OrbitClass (deleteDarts p a b hab hb)) + 2 =
    Nat.card (OrbitClass (bypassDarts p a b)) at h
  omega

end

end CriticalCauchyCondensation.RichierPartition

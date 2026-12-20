module

public import CriticalCauchyCondensation.Defs
public import CriticalCauchyCondensation.Proofs.RichierPartition.NonBridgeMap
import CriticalCauchyCondensation.Proofs.RichierPartition.NonBridgeMap
import all BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxMaps

/-! The perimeter of the disk after non-bridge root deletion. -/

public section

noncomputable section

open Equiv Equiv.Perm BGW.RandomMaps
open BGW.RandomMaps.RootDecomposition (realize_perimeter)
open scoped NNReal

namespace CriticalCauchyCondensation.RichierPartition

theorem faceDegree_eq_one_of_fixed {m : ℕ} (R : RawBoundaryMap m) (x : Fin (2 * m))
    (h : R.rotation.facePerm x = x) :
    R.rotation.faceDegree (orbit R.rotation.facePerm x) = 1 := by
  unfold PlanarRotationSystem.faceDegree
  have hasOne : Unique {d // orbit R.rotation.facePerm d = orbit R.rotation.facePerm x} :=
    { default := ⟨x, rfl⟩
      uniq := by
        intro ⟨d, hd⟩
        apply Subtype.ext
        rw [orbit_eq_mk, orbit_eq_mk, Quotient.eq] at hd
        exact (hd.symm.eq_of_left h).symm }
  let := hasOne
  exact Nat.card_unique

/-- Each nonexternal face of a map with nonzero weight has even degree at least four. -/
theorem nonexternal_degree_of_fillingWeight_ne_zero {m : ℕ} (R : RawBoundaryMap m)
    (hw : rawFillingWeight qStar R ≠ 0) {f : OrbitClass R.rotation.facePerm}
    (hf : f ≠ R.externalFace) :
    Even (R.rotation.faceDegree f) ∧ 4 ≤ R.rotation.faceDegree f := by
  classical
  have hfactor :
      (if Even (R.rotation.faceDegree f) then qStar (R.rotation.faceDegree f / 2)
        else (0 : ℝ≥0)) ≠ 0 := by
    intro hz
    exact hw (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hf, Finset.mem_univ _⟩) hz)
  have he : Even (R.rotation.faceDegree f) := by
    by_contra ho
    exact hfactor (ite_eq_right ho)
  refine ⟨he, ?_⟩
  by_contra hl
  have ht : ¬ 2 ≤ R.rotation.faceDegree f / 2 := by omega
  exact hfactor (by simp [he, qStar, ht])

/-- Every positive-weight map with even perimeter and distinct root faces admits the deletion. -/
theorem rawRootFaceDeletion_of_weight {m : ℕ} (R : RawBoundaryMap m)
    (hw : rawFillingWeight qStar R ≠ 0) (hp : Even R.perimeter)
    (hfaces : ¬ R.IsExternal R.rootDart) :
    RootFaceDeletion R.rotation.edge R.rotation.vertex R.rootDart
      (R.rotation.edge R.rootDart) := by
  apply rawRootFaceDeletion R hfaces
  · intro h
    have hne : orbit R.rotation.facePerm R.rootDart ≠ R.externalFace :=
      fun he => hfaces ((R.orbit_eq_externalFace_iff _).mp he)
    have hdeg := (nonexternal_degree_of_fillingWeight_ne_zero R hw hne).2
    rw [faceDegree_eq_one_of_fixed R _ h] at hdeg
    omega
  · intro h
    have hdeg := faceDegree_eq_one_of_fixed R _ h
    change R.rotation.faceDegree R.externalFace = 1 at hdeg
    rw [R.perimeter_eq_faceDegree, hdeg] at hp
    norm_num at hp

end CriticalCauchyCondensation.RichierPartition

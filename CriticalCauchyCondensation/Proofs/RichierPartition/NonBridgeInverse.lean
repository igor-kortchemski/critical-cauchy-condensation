module

public import CriticalCauchyCondensation.Proofs.RichierPartition.InsertedFaces
public import CriticalCauchyCondensation.Proofs.RichierPartition.NonBridgeCell
import CriticalCauchyCondensation.Proofs.RichierPartition.DeletedIso
import CriticalCauchyCondensation.Proofs.RichierPartition.NonBridgeMap
import CriticalCauchyCondensation.Proofs.RichierPartition.NonBridgeCell
import all BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxMaps

/-! The inverse of the non-bridge branch of root deletion. -/

public section

noncomputable section

open Equiv Equiv.Perm BGW.RandomMaps
open BGW.RandomMaps.RootDecomposition (AMap AIso toRaw aiso_toRaw toA toA_valid realize
  realize_eq_iff sigma_eq_iff conj_sameCycle iso_face)
open scoped ENNReal NNReal

namespace CriticalCauchyCondensation.RichierPartition

namespace NonBridgeCell

/-- Every rooted disk of the merged perimeter is the deletion of a disk in the stratum. -/
theorem delete_surjective {n j : ℕ} (hn : 0 < n)
    (M : Σ m, BoundaryMap m) (hp : M.2.perimeter = 2 * (n + j + 1)) :
    ∃ A : NonBridgeCell n j, A.delete hn = M := by
  obtain ⟨m, M⟩ := M
  obtain ⟨S, rfl⟩ := BoundaryMap.ofRaw_surjective M
  rw [BoundaryMap.perimeter_ofRaw] at hp
  obtain ⟨_, R, hR, hr, hnot, hdegree, hdel⟩ := exists_nonBridgeInsertion S hn hp
  let A : NonBridgeCell n j := ⟨⟨_, BoundaryMap.ofRaw R⟩, R, rfl, hr, hnot, hdegree⟩
  have hIso : RawBoundaryMapIso A.raw R := BoundaryMap.ofRaw_eq_iff.mp A.raw_spec.1
  exact ⟨A, (deleteNonBridgeRoot_congr hIso (A.canDelete hn) hR).trans hdel⟩

/-- Non-bridge deletion is a bijection at fixed perimeter and opposite face degree. -/
def deleteEquiv {n j : ℕ} (hn : 0 < n) :
    NonBridgeCell n j ≃ {M : (Σ m, BoundaryMap m) // M.2.perimeter = 2 * (n + j + 1)} :=
  Equiv.ofBijective (fun M => ⟨M.delete hn, M.delete_perimeter hn⟩)
    ⟨fun _ _ h => delete_injective hn (congrArg Subtype.val h),
     fun M => (delete_surjective hn M.val M.2).imp (fun _ h => Subtype.ext h)⟩

theorem deleteEquiv_apply {n j : ℕ} (hn : 0 < n) (M : NonBridgeCell n j) :
    ((deleteEquiv hn) M).val = M.delete hn := by rfl

theorem deleteEquiv_weight {n j : ℕ} (hn : 0 < n) (M : NonBridgeCell n j) :
    fillingWeight qStar M.val = qStar (j + 2) * fillingWeight qStar ((deleteEquiv hn) M).val :=
  M.delete_weight hn

/-- The non-bridge contribution to the full unscaled recurrence at a fixed opposite face degree. -/
theorem tsum_deleteEquiv {n j : ℕ} (hn : 0 < n) :
    (∑' M : NonBridgeCell n j, (fillingWeight qStar M.val : ℝ≥0∞)) =
      (qStar (j + 2) : ℝ≥0∞) *
        ∑' M : {M : (Σ m, BoundaryMap m) // M.2.perimeter = 2 * (n + j + 1)},
          (fillingWeight qStar M.val : ℝ≥0∞) := by
  simp_rw [deleteEquiv_weight hn, ENNReal.coe_mul]
  rw [ENNReal.tsum_mul_left]
  exact congrArg (fun x : ℝ≥0∞ => (qStar (j + 2) : ℝ≥0∞) * x)
    ((deleteEquiv hn).tsum_eq (fun M => (fillingWeight qStar M.val : ℝ≥0∞)))


end NonBridgeCell

end CriticalCauchyCondensation.RichierPartition

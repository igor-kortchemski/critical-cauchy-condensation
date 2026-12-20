module

public import CriticalCauchyCondensation.Proofs.RichierPartition.DeletedWeights
public import CriticalCauchyCondensation.Proofs.RichierPartition.DeletedIso
import CriticalCauchyCondensation.Proofs.RichierPartition.DeletedPerimeter

/-! The non-bridge contribution to the edge-truncated Tutte inequality. -/

public section

noncomputable section

open Equiv Equiv.Perm BGW.RandomMaps
open scoped ENNReal NNReal

namespace CriticalCauchyCondensation.RichierPartition

/-- The non-bridge stratum with perimeter `2*n` and opposite face degree `2*(j+2)`. -/
abbrev NonBridgeCell (n j : ℕ) :=
  {M : Σ m, BoundaryMap m // ∃ R : RawBoundaryMap M.1,
    BoundaryMap.ofRaw R = M.2 ∧ R.perimeter = 2 * n ∧ ¬ R.IsExternal R.rootDart ∧
      R.rotation.faceDegree (orbit R.rotation.facePerm R.rootDart) = 2 * (j + 2)}

namespace NonBridgeCell

variable {n j : ℕ}

def raw (M : NonBridgeCell n j) : RawBoundaryMap M.val.1 := M.2.choose

theorem raw_spec (M : NonBridgeCell n j) :
    BoundaryMap.ofRaw M.raw = M.val.2 ∧ M.raw.perimeter = 2 * n ∧
      ¬ M.raw.IsExternal M.raw.rootDart ∧
      M.raw.rotation.faceDegree (orbit M.raw.rotation.facePerm M.raw.rootDart) = 2 * (j + 2) :=
  M.2.choose_spec

theorem canDelete (M : NonBridgeCell n j) (hn : 0 < n) :
    RootFaceDeletion M.raw.rotation.edge M.raw.rotation.vertex M.raw.rootDart
      (M.raw.rotation.edge M.raw.rootDart) := by
  apply rawRootFaceDeletion M.raw M.raw_spec.2.2.1
  · intro h
    have hc := faceDegree_eq_one_of_fixed M.raw _ h
    rw [M.raw_spec.2.2.2] at hc
    omega
  · intro h
    have hc := M.raw.perimeter_eq_faceDegree.trans (faceDegree_eq_one_of_fixed M.raw _ h)
    rw [M.raw_spec.2.1] at hc
    have hpos := Nat.mul_pos (by decide : 0 < 2) hn
    omega

/-- The disk obtained by deleting the root edge in the given stratum. -/
@[expose] def delete (M : NonBridgeCell n j) (hn : 0 < n) : Σ m, BoundaryMap m :=
  deleteNonBridgeRoot M.raw (M.canDelete hn)

theorem delete_perimeter (M : NonBridgeCell n j) (hn : 0 < n) :
    (M.delete hn).2.perimeter = 2 * (n + j + 1) := by
  have hp := deleteNonBridgeRoot_perimeter M.raw (M.canDelete hn)
  rw [M.raw_spec.2.1, M.raw_spec.2.2.2] at hp
  change (M.delete hn).2.perimeter + 2 = _ at hp
  omega

theorem delete_edges (M : NonBridgeCell n j) (hn : 0 < n) :
    (M.delete hn).1 + 1 = M.val.1 :=
  deleteNonBridgeRoot_edges M.raw (M.canDelete hn)

theorem delete_weight (M : NonBridgeCell n j) (hn : 0 < n) :
    fillingWeight qStar M.val = qStar (j + 2) * fillingWeight qStar (M.delete hn) := by
  have hw := deleteNonBridgeRoot_weight M.raw (M.canDelete hn) qStar
  rw [M.raw_spec.2.2.2, ite_eq_left (even_two_mul _),
    show 2 * (j + 2) / 2 = j + 2 by omega] at hw
  change _ = _ * fillingWeight qStar (M.delete hn) at hw
  rw [← hw, ← fillingWeight_ofRaw, M.raw_spec.1]

theorem delete_injective (hn : 0 < n) : Function.Injective (fun M : NonBridgeCell n j => M.delete hn) := by
  intro M S he
  apply Subtype.ext
  have hp : M.raw.perimeter = S.raw.perimeter := M.raw_spec.2.1.trans S.raw_spec.2.1.symm
  have hh := deleteNonBridgeRoot_inj_at_perimeter M.raw S.raw (M.canDelete hn) (S.canDelete hn) hp he
  rwa [M.raw_spec.1, S.raw_spec.1] at hh

end NonBridgeCell

/-- At each opposite face degree, root deletion gives the Tutte upper bound with one fewer
edge in the budget. -/
theorem nonBridge_tsum_le_truncated (N n j : ℕ) (hn : 0 < n) :
    (∑' M : {M : NonBridgeCell n j // M.val.1 ≤ N + 1}, (fillingWeight qStar M.val.val : ℝ≥0∞)) ≤
      (qStar (j + 2) : ℝ≥0∞) *
        ∑' M : {M : (Σ m, BoundaryMap m) // M.2.perimeter = 2 * (n + j + 1) ∧ M.1 ≤ N},
          (fillingWeight qStar M.val : ℝ≥0∞) := by
  let D (M : {M : NonBridgeCell n j // M.val.1 ≤ N + 1}) :
      {M : (Σ m, BoundaryMap m) // M.2.perimeter = 2 * (n + j + 1) ∧ M.1 ≤ N} :=
    ⟨M.val.delete hn, M.val.delete_perimeter hn, by
      have he := M.val.delete_edges hn
      have hm := M.2
      omega⟩
  have hD : Function.Injective D := by
    intro M S he
    exact Subtype.ext (NonBridgeCell.delete_injective hn (congrArg Subtype.val he))
  calc
    _ = ∑' M : {M : NonBridgeCell n j // M.val.1 ≤ N + 1},
        (qStar (j + 2) : ℝ≥0∞) * (fillingWeight qStar (D M).val : ℝ≥0∞) := by
      apply tsum_congr
      intro M
      rw [M.val.delete_weight hn, ENNReal.coe_mul]
    _ ≤ _ := by
      rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_comp_le_tsum_of_injective hD
        (fun M => (qStar (j + 2) : ℝ≥0∞) * (fillingWeight qStar M.val : ℝ≥0∞))

end CriticalCauchyCondensation.RichierPartition

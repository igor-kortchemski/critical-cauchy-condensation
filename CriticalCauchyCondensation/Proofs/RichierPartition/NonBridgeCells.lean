module

public import CriticalCauchyCondensation.Proofs.RichierPartition.BridgeCells
public import CriticalCauchyCondensation.Proofs.RichierPartition.NonBridgeInverse
import CriticalCauchyCondensation.Proofs.RichierPartition.NonBridgeCell

/-! The disjoint strata of the non-bridge contribution. -/

public section

noncomputable section

open BGW.RandomMaps
open scoped NNReal

namespace CriticalCauchyCondensation.RichierPartition

/-- A nonzero non-bridge stratum at given perimeter and opposite face degree. -/
abbrev PositiveNonBridge (n j : ℕ) :=
  {M : NonBridgeCell n j // fillingWeight qStar M.val ≠ 0}

/-- The nonzero rooted disks of positive perimeter with a non-bridge root. -/
abbrev PositiveNonBridgeRoot (n : ℕ) :=
  {M : (Σ m, BoundaryMap m) // ¬ BridgeRoot M ∧ M.2.perimeter = 2 * n ∧
    fillingWeight qStar M ≠ 0}

theorem qStar_succ_succ_ne_zero (j : ℕ) : qStar (j + 2) ≠ 0 := by
  rw [qStar, ite_eq_left (by omega : 2 ≤ j + 2)]
  have h₁ : 0 < 2 * (j + 2) - 3 := by omega
  have h₂ : 0 < 2 * (j + 2) - 1 := by omega
  positivity

private def forgetOppositeDegree {n : ℕ} (p : Σ j, PositiveNonBridge n j) :
    PositiveNonBridgeRoot n := by
  refine ⟨p.2.val.val, ?_, ?_, p.2.2⟩
  · have hR : (⟨_, BoundaryMap.ofRaw p.2.val.raw⟩ : Σ m, BoundaryMap m) = p.2.val.val :=
      Sigma.ext rfl (heq_of_eq p.2.val.raw_spec.1)
    rw [← hR, bridgeRoot_raw_iff]
    exact p.2.val.raw_spec.2.2.1
  · obtain ⟨R, hR, hperim, _, _⟩ := p.2.val.2
    rw [← hR, BoundaryMap.perimeter_ofRaw, hperim]

private theorem forgetOppositeDegree_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (@forgetOppositeDegree n) := by
  rintro ⟨j, ⟨M, hM⟩, hw⟩ ⟨k, ⟨N, hN⟩, hz⟩ H
  have he := congrArg Subtype.val H
  change M = N at he
  subst N
  let A : NonBridgeCell n j := ⟨M, hM⟩
  let B : NonBridgeCell n k := ⟨M, hN⟩
  have hIso : RawBoundaryMapIso A.raw B.raw :=
    BoundaryMap.ofRaw_eq_iff.mp (A.raw_spec.1.trans B.raw_spec.1.symm)
  have he' : A.delete hn = B.delete hn :=
    deleteNonBridgeRoot_congr hIso (A.canDelete hn) (B.canDelete hn)
  have hp := congrArg (fun M : Σ m, BoundaryMap m => M.2.perimeter) he'
  rw [A.delete_perimeter hn, B.delete_perimeter hn] at hp
  have hj : j = k := by omega
  subst k
  rfl

private theorem forgetOppositeDegree_surjective (n : ℕ) :
    Function.Surjective (@forgetOppositeDegree n) := by
  rintro ⟨⟨m, M⟩, hnon, hp, hw⟩
  obtain ⟨R, rfl⟩ := BoundaryMap.ofRaw_surjective M
  have hnot : ¬ R.IsExternal R.rootDart :=
    fun h => hnon ((bridgeRoot_raw_iff R).mpr h)
  have hneq : BGW.RandomMaps.orbit R.rotation.facePerm R.rootDart ≠ R.externalFace :=
    fun he => hnot ((R.orbit_eq_externalFace_iff R.rootDart).mp he)
  rw [BoundaryMap.perimeter_ofRaw] at hp
  have ⟨he, hdeg⟩ := nonexternal_degree_of_fillingWeight_ne_zero R
    (by simpa only [fillingWeight_ofRaw] using hw) hneq
  obtain ⟨k, hk⟩ := he
  have hk' : R.rotation.faceDegree (BGW.RandomMaps.orbit R.rotation.facePerm R.rootDart) =
      2 * ((k - 2) + 2) := by omega
  exact ⟨⟨k - 2, ⟨⟨_, BoundaryMap.ofRaw R⟩, R, rfl, hp, hnot, hk'⟩, hw⟩, rfl⟩

/-- Partition the non-bridge contribution by the half-degree of the opposite face. -/
def nonBridgeStrataEquiv {n : ℕ} (hn : 0 < n) :
    (Σ j, PositiveNonBridge n j) ≃ PositiveNonBridgeRoot n :=
  Equiv.ofBijective forgetOppositeDegree
    ⟨forgetOppositeDegree_injective hn, forgetOppositeDegree_surjective n⟩

theorem nonBridgeStrataEquiv_val {n : ℕ} (hn : 0 < n) (p : Σ j, PositiveNonBridge n j) :
    (nonBridgeStrataEquiv hn p).val = p.2.val.val := by rfl

/-- Restrict non-bridge deletion to its nonzero terms. -/
def positiveNonBridgeDeleteEquiv {n j : ℕ} (hn : 0 < n) :
    PositiveNonBridge n j ≃ PositiveDisk (n + j + 1) := by
  let e := (NonBridgeCell.deleteEquiv (j := j) hn).subtypeEquiv
    (p := fun M => fillingWeight qStar M.val ≠ 0)
    (q := fun M => fillingWeight qStar M.val ≠ 0)
    (fun M => by
      rw [NonBridgeCell.deleteEquiv_weight hn]
      exact ⟨fun h h0 => h (by rw [h0, mul_zero]), mul_ne_zero (qStar_succ_succ_ne_zero _)⟩)
  let f : {M : {M : (Σ m, BoundaryMap m) // M.2.perimeter = 2 * (n + j + 1)} //
      fillingWeight qStar M.val ≠ 0} ≃ PositiveDisk (n + j + 1) :=
    { toFun := fun M => ⟨some M.val.val, M.val.2, M.2⟩
      invFun := fun M => match M with
        | ⟨none, hm, _⟩ => (show False by change 0 = 2 * (n + j + 1) at hm; omega).elim
        | ⟨some M, hm, hp⟩ => ⟨⟨M, hm⟩, hp⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨(_ | M), hp, hw⟩
        · change 0 = 2 * (n + j + 1) at hp
          omega
        · rfl }
  exact e.trans f

theorem positiveNonBridgeDeleteEquiv_weight {n j : ℕ} (hn : 0 < n) (M : PositiveNonBridge n j) :
    fillingWeight qStar M.val.val =
      qStar (j + 2) * optionalFillingWeight qStar (positiveNonBridgeDeleteEquiv hn M).val :=
  by
    unfold positiveNonBridgeDeleteEquiv
    change fillingWeight qStar M.val.val = qStar (j + 2) *
      fillingWeight qStar ((NonBridgeCell.deleteEquiv hn) M.val).val
    exact NonBridgeCell.deleteEquiv_weight hn M.val

theorem positiveNonBridgeDeleteEquiv_edges {n j : ℕ} (hn : 0 < n) (M : PositiveNonBridge n j) :
    mapEdges (positiveNonBridgeDeleteEquiv hn M).val + 1 = M.val.val.1 :=
  by
    unfold positiveNonBridgeDeleteEquiv
    change ((NonBridgeCell.deleteEquiv hn) M.val).val.1 + 1 = M.val.val.1
    rw [NonBridgeCell.deleteEquiv_apply]
    exact M.val.delete_edges hn

end CriticalCauchyCondensation.RichierPartition

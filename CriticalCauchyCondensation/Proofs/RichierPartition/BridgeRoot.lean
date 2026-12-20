module

public import CriticalCauchyCondensation.Proofs.RichierPartition.ScoopBridge
public import BGW.RandomMaps.ScoopAuxGlue
import all BGW.RandomMaps.ScoopAuxGlue
import all BGW.RandomMaps.ScoopAuxGlueBase
import all BGW.RandomMaps.ScoopAuxGlueRotation
import all BGW.RandomMaps.ScoopAuxGlueSingle
import all BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxMaps

/-! Detect a bridge at the root through the first filling of the scoop tree. -/

public section

noncomputable section

open Equiv Equiv.Perm BGW.RandomMaps BGW.Looptrees
open BGW.RandomMaps.RootDecomposition (toA iso_isExt rc_iff sigma_eq_iff
  aiso_iff_rawIso)

namespace CriticalCauchyCondensation.RichierPartition

/-- Both root darts are external, expressed using any raw representative. -/
def BridgeRoot (M : Σ m, BoundaryMap m) : Prop :=
  ∃ R : RawBoundaryMap M.1, BoundaryMap.ofRaw R = M.2 ∧ R.IsExternal R.rootDart

theorem bridgeRoot_raw_iff {m : ℕ} (R : RawBoundaryMap m) :
    BridgeRoot ⟨m, BoundaryMap.ofRaw R⟩ ↔ R.IsExternal R.rootDart := by
  constructor
  · rintro ⟨S, hS, hs⟩
    obtain ⟨T, he, hv, hr⟩ :=
      (aiso_iff_rawIso S R).mpr (BoundaryMap.ofRaw_eq_iff.mp hS)
    have h := iso_isExt he hv hr S.rootDart
    change T S.rootDart = R.rootDart at hr
    rw [hr] at h
    exact h.mpr hs
  · exact fun h => ⟨R, rfl, h⟩

private theorem simpleBridge_eq_singleEdge {m : ℕ} (R : RawBoundaryMap m)
    (hs : R.IsSimpleBoundary) (hr : R.IsExternal R.rootDart) :
    (⟨m, BoundaryMap.ofRaw R⟩ : Σ m, BoundaryMap m) = ⟨1, singleEdge⟩ := by
  let a := R.rootDart
  let b := R.rotation.edge a
  let e := R.rotation.edge
  let v := R.rotation.vertex
  have hb : R.IsExternal b := SameCycle.refl _ _
  have hev : e b = a := R.rotation.edge_involutive a
  have hinj := (BGW.RandomMaps.RootDecomposition.AMap.simple_iff (toA R)).mp hs
  have hfix (z : Fin (2 * m)) (hz : R.IsExternal z)
      (hz' : R.IsExternal (e z)) : v (e z) = e z := by
    have hex := (R.isExternal_facePerm_iff z).mpr hz
    exact hinj _ _ hex hz'
      (sameCycle_apply_left.mpr (SameCycle.refl v (e z)))
  have hva : v a = a := by
    have h := hfix b hb (by rw [hev]; exact hr)
    rwa [hev] at h
  have hvb : v b = b := hfix a hr hb
  let Q : Fin (2 * m) → Prop := fun z => z = a ∨ z = b
  have hclosed : BGW.RandomMaps.RootDecomposition.Closed e v Q := by
    rintro z (rfl | rfl)
    · exact ⟨Or.inr rfl, Or.inl hva⟩
    · exact ⟨Or.inl hev, Or.inr hvb⟩
  have htwo := (rc_iff e v).mp R.rotation.connected Q hclosed a (Or.inl rfl)
  have hext (z : Fin (2 * m)) : R.IsExternal z := by
    rcases htwo z with h | h
    · simpa only [h] using hr
    · simpa only [h] using hb
  have hcard : Nat.card (Fin (2 * m)) = 2 := by
    apply Nat.card_eq_two_iff.mpr
    refine ⟨a, b, (R.rotation.edge_fixedPointFree _).symm, ?_⟩
    ext z
    simpa using htwo z
  have hperim : R.perimeter = 2 :=
    (Nat.card_congr (Equiv.subtypeUnivEquiv hext)).trans hcard
  have hinner : R.innerVertexCount = 0 := by
    change Nat.card {v : OrbitClass R.rotation.vertex //
      ∀ d, orbit R.rotation.vertex d = v → ¬ R.IsExternal d} = 0
    have : IsEmpty {v : OrbitClass R.rotation.vertex //
      ∀ d, orbit R.rotation.vertex d = v → ¬ R.IsExternal d} := ⟨fun z => z.2 z.1.out (by rw [orbit_eq_mk, Quotient.out_eq])
      (hext z.1.out)⟩
    exact Nat.card_of_isEmpty
  rw [Nat.card_fin] at hcard
  have hm : m = 1 := by omega
  subst m
  rw [singleEdge_eq_ofRaw, BoundaryMap.ofRaw_eq_iff.mpr (raw_iso_singleEdgeRep R hs hperim hinner)]

/-- The first black child of the scoop tree root. -/
@[expose] def firstBridgeBlack (D : ScoopData) : BlackVertex D.1.1 :=
  ⟨⟨[0], isVertex_zero_of_size_ne_one (by have h := D.1.2; omega)⟩, ⟨0, rfl⟩⟩

/-- A root is a bridge precisely when its first scoop filling is the single edge. -/
theorem bridgeRoot_glue_iff (D : ScoopData) :
    BridgeRoot D.glue ↔ (D.2 (firstBridgeBlack D)).1 = ⟨1, singleEdge⟩ := by
  change BridgeRoot D.glue ↔ (D.2 D.firstBlack).1 = ⟨1, singleEdge⟩
  let S := D.fillingRep D.firstBlack
  have hS : BoundaryMap.ofRaw S = (D.2 D.firstBlack).1.2 :=
    Function.rightInverse_surjInv BoundaryMap.ofRaw_surjective _
  change BridgeRoot ⟨D.glueEdges, BoundaryMap.ofRaw D.rawGlue⟩ ↔ _
  rw [bridgeRoot_raw_iff]
  change D.rawGlue.IsExternal (D.glueEquiv ⟨D.firstBlack, S.rootDart⟩) ↔ _
  rw [D.rawGlue_isExternal_glueEquiv]
  change S.IsExternal S.rootDart ↔ _
  constructor
  · intro h
    have hs : S.IsSimpleBoundary := by
      rw [← BoundaryMap.isSimpleBoundary_ofRaw, hS]
      exact (D.2 D.firstBlack).2.1
    simpa only [hS] using simpleBridge_eq_singleEdge S hs h
  · intro h
    have h' : (⟨_, BoundaryMap.ofRaw S⟩ : Σ m, BoundaryMap m) =
        ⟨1, BoundaryMap.ofRaw singleEdgeRep⟩ := by rw [hS, ← singleEdge_eq_ofRaw]; exact h
    obtain ⟨T, he, hv, hr⟩ := (sigma_eq_iff _ _).mp h'
    have hT := iso_isExt he hv hr S.rootDart
    change T S.rootDart = singleEdgeRep.rootDart at hr
    rw [hr] at hT
    exact hT.mp (singleEdge_external singleEdgeRep.rootDart)

end CriticalCauchyCondensation.RichierPartition

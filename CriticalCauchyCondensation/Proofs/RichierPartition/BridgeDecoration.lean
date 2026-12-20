module

public import CriticalCauchyCondensation.Proofs.RichierPartition.BridgeRoot
public import CriticalCauchyCondensation.Proofs.RichierPartition.BridgeTree
public import BGW.RandomMaps.ScoopAuxGlueSingle
import all BGW.RandomMaps.ScoopAuxGlueSingle
import all BGW.RandomMaps.ScoopAuxGlueBase
import all BGW.RandomMaps.ScoopLawAuxBase

/-! The bridge bijection on scoop decorations. A leaf represents a vertex disk. -/

public section

noncomputable section

open BGW BGW.PlaneTree BGW.Looptrees BGW.RandomMaps
open scoped NNReal BigOperators

namespace CriticalCauchyCondensation.RichierPartition

/-- Fillings indexed by black vertices, including the empty decoration of a leaf. -/
abbrev DiskDecoration (t : PlaneTree) :=
  ∀ b : BlackVertex t, SimpleFilling (childCount t b.1.1 + 1)

/-- The scoop representation allowing the vertex disk. -/
abbrev DecoratedDisk := Σ t : PlaneTree, DiskDecoration t

/-- The subspace of scoop data having the single edge as its first filling. -/
abbrev BridgeScoopData := {D : ScoopData // (D.2 (firstBridgeBlack D)).1 = ⟨1, singleEdge⟩}

private theorem bridgeHead_count (l r : PlaneTree) :
    childCount (bridgeTree l r) (bridgeTreeHead l r).1.1 + 1 = 2 := by
  change childCount (bridgeTree l r) [0] + 1 = 2
  rw [bridgeTree_headDegree]

private def bridgeOneFilling : SimpleFilling 2 :=
  ⟨⟨1, singleEdge⟩, (eq_singleEdge_iff singleEdge).mp rfl |>.1,
    (eq_singleEdge_iff singleEdge).mp rfl |>.2.1⟩

private def fillingCast {a b : ℕ} (h : a = b) (F : SimpleFilling a) : SimpleFilling b :=
  ⟨F.val, F.2.1, F.2.2.trans h⟩

private def bridgeAt (L R : DecoratedDisk) (z : Option (BlackVertex L.1 ⊕ BlackVertex R.1)) :
    SimpleFilling (childCount (bridgeTree L.1 R.1) ((bridgeTreeBlackEquiv L.1 R.1) z).1.1 + 1) :=
  match z with
  | none => fillingCast (by rw [bridgeTreeBlackEquiv_none, bridgeHead_count]) bridgeOneFilling
  | some (Sum.inl b) => fillingCast (by rw [bridgeTreeBlackEquiv_left, bridgeTreeLeft_childCount])
      (L.2 b)
  | some (Sum.inr b) => fillingCast (by rw [bridgeTreeBlackEquiv_right, bridgeTreeRight_childCount])
      (R.2 b)

private def joinDecoration (L R : DecoratedDisk) : DiskDecoration (bridgeTree L.1 R.1) :=
  (Equiv.piCongrLeft _ (bridgeTreeBlackEquiv L.1 R.1)) (bridgeAt L R)

private theorem joinDecoration_at (L R : DecoratedDisk)
    (z : Option (BlackVertex L.1 ⊕ BlackVertex R.1)) :
    joinDecoration L R (bridgeTreeBlackEquiv L.1 R.1 z) = bridgeAt L R z :=
  Equiv.piCongrLeft_apply_apply _ _ _ _

private theorem joinDecoration_head (L R : DecoratedDisk) :
    (joinDecoration L R (bridgeTreeHead L.1 R.1)).1 = ⟨1, singleEdge⟩ := by
  rw [← bridgeTreeBlackEquiv_none, joinDecoration_at]
  rfl

private theorem joinDecoration_left (L R : DecoratedDisk) (b : BlackVertex L.1) :
    (joinDecoration L R (bridgeTreeLeft L.1 R.1 b)).1 = (L.2 b).1 := by
  rw [← bridgeTreeBlackEquiv_left, joinDecoration_at]
  rfl

private theorem joinDecoration_right (L R : DecoratedDisk) (b : BlackVertex R.1) :
    (joinDecoration L R (bridgeTreeRight L.1 R.1 b)).1 = (R.2 b).1 := by
  rw [← bridgeTreeBlackEquiv_right, joinDecoration_at]
  rfl

private def joinedScoopData (L R : DecoratedDisk) : ScoopData :=
  ⟨⟨bridgeTree L.1 R.1, by
    rw [bridgeTree_size]
    have hL := size_pos L.1
    omega⟩, joinDecoration L R⟩

/-- Add a bridge between the two roots, making it the first filling in the joined contour. -/
def joinBridge (L R : DecoratedDisk) : BridgeScoopData :=
  ⟨joinedScoopData L R, joinDecoration_head L R⟩

private theorem joinBridge_injective : Function.Injective (fun p : DecoratedDisk × DecoratedDisk =>
    joinBridge p.1 p.2) := by
  rintro ⟨⟨l, f⟩, ⟨r, g⟩⟩ ⟨⟨l', f'⟩, ⟨r', g'⟩⟩ h
  have ht := congrArg (fun D : BridgeScoopData => D.val.1.val) h
  change bridgeTree l r = bridgeTree l' r' at ht
  have he := bridgeTree_injective (a₁ := (l, r)) (a₂ := (l', r')) ht
  have hl := congrArg Prod.fst he
  have hr := congrArg Prod.snd he
  change l = l' at hl
  change r = r' at hr
  subst l'
  subst r'
  have hd := (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2
  have hf : joinDecoration ⟨l, f⟩ ⟨r, g⟩ = joinDecoration ⟨l, f'⟩ ⟨r, g'⟩ :=
    eq_of_heq hd
  congr 2
  · funext b
    apply Subtype.ext
    have hh := congrArg (fun h : DiskDecoration (bridgeTree l r) => (h (bridgeTreeLeft l r b)).1) hf
    rwa [joinDecoration_left, joinDecoration_left] at hh
  · funext b
    apply Subtype.ext
    have hh := congrArg (fun h : DiskDecoration (bridgeTree l r) => (h (bridgeTreeRight l r b)).1) hf
    rwa [joinDecoration_right, joinDecoration_right] at hh

private theorem joinBridge_surjective : Function.Surjective (fun p : DecoratedDisk × DecoratedDisk =>
    joinBridge p.1 p.2) := by
  rintro ⟨⟨⟨t, hs⟩, g⟩, hg⟩
  let D : ScoopData := ⟨⟨t, hs⟩, g⟩
  let b := firstBridgeBlack D
  have hc := (g b).2.2
  change (g b).1 = (⟨1, singleEdge⟩ : Σ n, BoundaryMap n) at hg
  rw [hg] at hc
  change singleEdge.perimeter = childCount t [0] + 1 at hc
  have hp := ((eq_singleEdge_iff singleEdge).mp rfl).2.1
  obtain ⟨l, r, h⟩ := exists_bridgeTree t (by omega)
  subst t
  let L : DecoratedDisk := ⟨l, fun j => fillingCast
    (by rw [bridgeTreeLeft_childCount]) (g (bridgeTreeLeft l r j))⟩
  let R : DecoratedDisk := ⟨r, fun j => fillingCast
    (by rw [bridgeTreeRight_childCount]) (g (bridgeTreeRight l r j))⟩
  refine ⟨(L, R), Subtype.ext ?_⟩
  change joinedScoopData L R = _
  refine Sigma.ext (by rfl) ?_
  apply heq_of_eq
  change joinDecoration L R = g
  funext j
  obtain ⟨z, rfl⟩ := (bridgeTreeBlackEquiv l r).surjective j
  apply Subtype.ext
  rcases z with _ | (j | j)
  · rw [bridgeTreeBlackEquiv_none, joinDecoration_head]
    exact hg.symm
  · rw [bridgeTreeBlackEquiv_left, joinDecoration_left]
    rfl
  · rw [bridgeTreeBlackEquiv_right, joinDecoration_right]
    rfl

/-- Bridge scoop data are equivalent to an ordered pair of decorated disks. -/
def bridgeDecorationEquiv : DecoratedDisk × DecoratedDisk ≃ BridgeScoopData :=
  Equiv.ofBijective (fun p => joinBridge p.1 p.2) ⟨joinBridge_injective, joinBridge_surjective⟩

theorem bridgeDecorationEquiv_apply (L R : DecoratedDisk) :
    bridgeDecorationEquiv (L, R) = joinBridge L R := by rfl

theorem joinBridge_tree (L R : DecoratedDisk) :
    (joinBridge L R).val.1.1 = bridgeTree L.1 R.1 := by rfl

private abbrev blackFintype (t : PlaneTree) : Fintype (BlackVertex t) := by
  let _ : Finite (BlackVertex t) :=
    Finite.of_injective (fun b : BlackVertex t => b.1) Subtype.val_injective
  exact Fintype.ofFinite _

private theorem joinDecoration_cases (L R : DecoratedDisk) :
    (joinDecoration L R (bridgeTreeBlackEquiv L.1 R.1 none)).val = ⟨1, singleEdge⟩ ∧
      (∀ b, (joinDecoration L R (bridgeTreeBlackEquiv L.1 R.1 (some (Sum.inl b)))).val =
        (L.2 b).val) ∧
      (∀ b, (joinDecoration L R (bridgeTreeBlackEquiv L.1 R.1 (some (Sum.inr b)))).val =
        (R.2 b).val) := by
  refine ⟨?_, fun b => ?_, fun b => ?_⟩
  · rw [bridgeTreeBlackEquiv_none, joinDecoration_head]
  · rw [bridgeTreeBlackEquiv_left, joinDecoration_left]
  · rw [bridgeTreeBlackEquiv_right, joinDecoration_right]

private theorem joined_fill_product {A : Type*} [CommMonoid A]
    (F : (Σ m, BoundaryMap m) → A) (L R : DecoratedDisk) :
    (∏ᶠ b, F (((joinBridge L R).val.2 b).val)) =
      F ⟨1, singleEdge⟩ * ((∏ᶠ b, F ((L.2 b).val)) * ∏ᶠ b, F ((R.2 b).val)) := by
  classical
  let _ := blackFintype (bridgeTree L.1 R.1)
  let _ := blackFintype L.1
  let _ := blackFintype R.1
  change (∏ᶠ b, F ((joinDecoration L R b).val)) = _
  simp only [finprod_eq_prod_of_fintype]
  rw [← (bridgeTreeBlackEquiv L.1 R.1).prod_comp, Fintype.prod_option, Fintype.prod_sum_type]
  obtain ⟨h0, hL, hR⟩ := joinDecoration_cases L R
  rw [h0]
  congr 1
  congr 1
  · exact Finset.prod_congr rfl (fun b _ => congrArg F (hL b))
  · exact Finset.prod_congr rfl (fun b _ => congrArg F (hR b))

/-- Every inherited filling contributes its edge count, and the bridge contributes one. -/
theorem joinBridge_edges (L R : DecoratedDisk) :
    (joinBridge L R).val.glueEdges =
      (∑ᶠ b, (L.2 b).val.1) + (∑ᶠ b, (R.2 b).val.1) + 1 := by
  classical
  let _ := blackFintype (bridgeTree L.1 R.1)
  let _ := blackFintype L.1
  let _ := blackFintype R.1
  change (∑ᶠ b, (joinDecoration L R b).val.1) = _
  simp only [finsum_eq_sum_of_fintype]
  rw [← (bridgeTreeBlackEquiv L.1 R.1).sum_comp, Fintype.sum_option, Fintype.sum_sum_type]
  obtain ⟨h0, hL, hR⟩ := joinDecoration_cases L R
  have heL := Finset.sum_congr rfl (fun b (_ : b ∈ Finset.univ) => congrArg Sigma.fst (hL b))
  have heR := Finset.sum_congr rfl (fun b (_ : b ∈ Finset.univ) => congrArg Sigma.fst (hR b))
  rw [h0, heL, heR]
  change 1 + (_ + _) = _
  omega

private theorem singleEdge_fillingWeight (q : ℕ → ℝ≥0) :
    fillingWeight q ⟨1, singleEdge⟩ = 1 := by
  classical
  rw [BGW.RandomMaps.singleEdge_eq_ofRaw, fillingWeight_ofRaw, rawFillingWeight]
  have hEmpty : Finset.univ.erase singleEdgeRep.externalFace = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    have he := (singleEdgeRep.orbit_eq_externalFace_iff f.out).mpr (singleEdge_external f.out)
    rw [orbit_eq_mk, Quotient.out_eq] at he
    exact (Finset.mem_erase.mp hf).1 he
  rw [hEmpty, Finset.prod_empty]

/-- The first filling contributes no internal-face factor. -/
theorem joinBridge_weight (q : ℕ → ℝ≥0) (L R : DecoratedDisk) :
    scoopWeight q (joinBridge L R).val =
      (∏ᶠ b, fillingWeight q (L.2 b).val) * ∏ᶠ b, fillingWeight q (R.2 b).val := by
  rw [scoopWeight, joined_fill_product, singleEdge_fillingWeight, one_mul]

end CriticalCauchyCondensation.RichierPartition

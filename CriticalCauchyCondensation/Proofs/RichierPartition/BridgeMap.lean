module

public import CriticalCauchyCondensation.Proofs.RichierPartition.BridgeDecoration
public import CriticalCauchyCondensation.Proofs.RichierPartition.Truncation
import all BGW.RandomMaps.ScoopLawAuxCell
import all BGW.RandomMaps.ScoopLawAuxBase
import all BGW.RandomMaps.ScoopAuxGlueBase

/-! The bridge bijection, including vertex disks, with perimeter, edge count and weight. -/

public section

noncomputable section

open BGW BGW.PlaneTree BGW.Looptrees BGW.RandomMaps
open scoped NNReal BigOperators

namespace CriticalCauchyCondensation.RichierPartition

private theorem blackLeaf_isEmpty : IsEmpty (BlackVertex PlaneTree.leaf) := by
  refine ⟨fun b => ?_⟩
  have hv := b.1.2
  have ho := b.2
  cases h : b.1.1 with
  | nil => simp [h] at ho
  | cons i u => simp [IsVertex, h] at hv

private def optionDecoration : Option ScoopData → DecoratedDisk
  | none => ⟨PlaneTree.leaf, fun b => (blackLeaf_isEmpty.false b).elim⟩
  | some D => ⟨D.1.1, D.2⟩

private def optionDecorationEquiv : Option ScoopData ≃ DecoratedDisk :=
  Equiv.ofBijective optionDecoration (by
    constructor
    · intro L R h
      cases L with
      | none =>
        cases R with
        | none => rfl
        | some R =>
          have he := congrArg (fun D : DecoratedDisk => D.1.size) h
          change PlaneTree.leaf.size = R.1.1.size at he
          have hr := R.1.2
          simp at he
          omega
      | some L =>
        cases R with
        | none =>
          have he := congrArg (fun D : DecoratedDisk => D.1.size) h
          change L.1.1.size = PlaneTree.leaf.size at he
          have hl := L.1.2
          simp at he
          omega
        | some R =>
          apply congrArg some
          have he := Sigma.mk.inj_iff.mp h
          exact Sigma.ext (Subtype.ext he.1) he.2
    · rintro ⟨t, f⟩
      by_cases h : 2 ≤ t.size
      · exact ⟨some ⟨⟨t, h⟩, f⟩, rfl⟩
      · have ht : t = PlaneTree.leaf := by
          apply (BGW.RandomMaps.planeTree_size_eq_one_iff _).mp
          have hp := size_pos t
          omega
        subst t
        refine ⟨none, Sigma.ext (by rfl) (heq_of_eq ?_)⟩
        funext b
        exact (blackLeaf_isEmpty.false b).elim)

private def diskDecorationEquiv : OptionalBoundaryMap ≃ DecoratedDisk :=
  (Equiv.optionCongr scoopEquiv).trans optionDecorationEquiv

private theorem diskDecorationEquiv_some (M : Σ m, BoundaryMap m) :
    diskDecorationEquiv (some M) = ⟨(scoopEquiv M).1.1, (scoopEquiv M).2⟩ := by
  rfl

/-- Boundary length in darts, including length zero for the vertex disk. -/
@[expose] def fullPerimeter : OptionalBoundaryMap → ℕ
  | none => 0
  | some M => M.2.perimeter

/-- Weight excluding the external face, including weight one for the vertex disk. -/
@[expose] def optionalFillingWeight (q : ℕ → ℝ≥0) : OptionalBoundaryMap → ℝ≥0
  | none => 1
  | some M => fillingWeight q M

theorem mem_perimeterEvent_iff (M : OptionalBoundaryMap) (n : ℕ) :
    M ∈ perimeterEvent n ↔ fullPerimeter M = 2 * n := by
  cases M <;> simp [fullPerimeter, eq_comm]

private theorem diskDecoration_size (M : OptionalBoundaryMap) :
    (diskDecorationEquiv M).1.size = fullPerimeter M + 1 := by
  cases M with
  | none => exact size_leaf
  | some M =>
    rw [diskDecorationEquiv_some]
    change (scoopEquiv M).1.1.size = M.2.perimeter + 1
    rw [scoopEquiv_apply, BoundaryMap.scoopSplit_fst_fst]
    exact M.2.perimeter_add_one.symm

private theorem diskDecoration_edges (M : OptionalBoundaryMap) :
    (∑ᶠ b, ((diskDecorationEquiv M).2 b).val.1) = mapEdges M := by
  cases M with
  | none =>
    let _ := blackLeaf_isEmpty
    change (∑ᶠ _ : BlackVertex PlaneTree.leaf, _) = 0
    exact finsum_of_isEmpty _
  | some M =>
    rw [diskDecorationEquiv_some]
    change (scoopEquiv M).glueEdges = M.1
    rw [← ScoopData.glue_fst, ← scoopEquiv_symm_apply, scoopEquiv.symm_apply_apply]

private theorem diskDecoration_weight (q : ℕ → ℝ≥0) (M : OptionalBoundaryMap) :
    (∏ᶠ b, fillingWeight q ((diskDecorationEquiv M).2 b).val) = optionalFillingWeight q M := by
  cases M with
  | none =>
    let _ := blackLeaf_isEmpty
    change (∏ᶠ _ : BlackVertex PlaneTree.leaf, _) = 1
    exact finprod_of_isEmpty _
  | some M =>
    rw [diskDecorationEquiv_some]
    exact (ScoopLaw.fillingWeight_eq_scoopEquiv_weight q M).symm

/-- The two disks on the two sides of the root bridge, in boundary order. -/
def bridgeMapEquiv :
    OptionalBoundaryMap × OptionalBoundaryMap ≃ {M : (Σ m, BoundaryMap m) // BridgeRoot M} :=
  (Equiv.prodCongr diskDecorationEquiv diskDecorationEquiv).trans
    (bridgeDecorationEquiv.trans (scoopEquiv.symm.subtypeEquiv
      (fun D => by
        rw [scoopEquiv_symm_apply]
        exact (bridgeRoot_glue_iff D).symm)))

private theorem bridgeMapEquiv_apply (L R : OptionalBoundaryMap) :
    (bridgeMapEquiv (L, R)).val =
      (joinBridge (diskDecorationEquiv L) (diskDecorationEquiv R)).val.glue := by
  change scoopEquiv.symm (bridgeDecorationEquiv (diskDecorationEquiv L, diskDecorationEquiv R)).val = _
  rw [bridgeDecorationEquiv_apply, scoopEquiv_symm_apply]

theorem bridgeMap_perimeter (L R : OptionalBoundaryMap) :
    (bridgeMapEquiv (L, R)).val.2.perimeter = fullPerimeter L + fullPerimeter R + 2 := by
  rw [bridgeMapEquiv_apply]
  have hp := (joinBridge (diskDecorationEquiv L) (diskDecorationEquiv R)).val.perimeter_glue
  rw [joinBridge_tree, bridgeTree_size, diskDecoration_size, diskDecoration_size] at hp
  omega

theorem bridgeMap_edges (L R : OptionalBoundaryMap) :
    (bridgeMapEquiv (L, R)).val.1 = mapEdges L + mapEdges R + 1 := by
  rw [bridgeMapEquiv_apply, ScoopData.glue_fst, joinBridge_edges, diskDecoration_edges,
    diskDecoration_edges]

theorem bridgeMap_weight (q : ℕ → ℝ≥0) (L R : OptionalBoundaryMap) :
    fillingWeight q (bridgeMapEquiv (L, R)).val =
      optionalFillingWeight q L * optionalFillingWeight q R := by
  rw [bridgeMapEquiv_apply, ScoopLaw.fillingWeight_eq_scoopEquiv_weight,
    ← scoopEquiv_symm_apply, scoopEquiv.apply_symm_apply, joinBridge_weight,
    diskDecoration_weight, diskDecoration_weight]

end CriticalCauchyCondensation.RichierPartition

module

public import CriticalCauchyCondensation.Public.Defs
public import CriticalCauchyCondensation.Defs
public import CriticalCauchyCondensation.Proofs.Bridge.Trees

/-! # Transport proofs for the public map interface -/

public section

noncomputable section

open Filter GromovHausdorff MeasureTheory
open scoped ENNReal NNReal Topology
open scoped CriticalCauchyCondensation.Public

attribute [local instance] _root_.planeTreeMeasurableSpace
local instance cccBridgeMapsMapMeas : MeasurableSpace BGW.RandomMaps.OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation.Public.BridgeProofs

open BGW.StableTrees.IndexOne
open Classical

open BGW.RandomMaps

/-- Decode a public rooted rotation system without changing its darts. -/
private def decodeRawMap {m : ℕ} (R : Public.RootedMap m) : RawBoundaryMap m where
  rotation :=
    { edge := R.edge
      vertex := R.vertex
      edge_involutive := R.edge_involutive
      edge_fixedPointFree := R.edge_fixedPointFree
      connected := R.connected
      genus_zero := R.genus_zero }
  rootDart := R.root

private theorem encodeRawMap_decodeRawMap {m : ℕ} (R : Public.RootedMap m) :
    encodeRawMap (decodeRawMap R) = R := rfl

private theorem rawBoundaryMapIso_of_public {m : ℕ} {R S : Public.RootedMap m}
    (h : Public.RootedMap.Isomorphic R S) :
    RawBoundaryMapIso (decodeRawMap R) (decodeRawMap S) := by
  obtain ⟨e, hr, he, hv⟩ := h
  exact ⟨e, he, hv, hr⟩

private theorem public_isomorphic_encodeRawMap {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) :
    Public.RootedMap.Isomorphic (encodeRawMap R) (encodeRawMap S) := by
  obtain ⟨e, he, hv, hr⟩ := h
  exact ⟨e, hr, he, hv⟩

private theorem isExternal_encodeRawMap {m : ℕ} (R : RawBoundaryMap m)
    (d : Fin (2 * m)) :
    Public.cycleOf (encodeRawMap R).face d = (encodeRawMap R).externalFace ↔
      R.IsExternal d := by
  constructor
  · intro h
    exact (Quotient.exact h).symm
  · intro h
    exact Quotient.sound h.symm

private theorem perimeter_encodeRawMap {m : ℕ} (R : RawBoundaryMap m) :
    (encodeRawMap R).faceDegree (encodeRawMap R).externalFace = R.perimeter := by
  exact R.perimeter_eq_faceDegree.symm

private def exteriorVertexEquiv {m : ℕ} (R : RawBoundaryMap m) :
    Public.RootedMap.ExteriorVertex (encodeRawMap R) ≃ R.ExteriorVertex :=
  Equiv.subtypeEquivRight fun v => by
    constructor
    · rintro ⟨d, hd, hv⟩
      exact ⟨d, (isExternal_encodeRawMap R d).mp hd, hv⟩
    · rintro ⟨d, hd, hv⟩
      exact ⟨d, (isExternal_encodeRawMap R d).mpr hd, hv⟩

private theorem boundaryGraph_rel {m : ℕ} (R : RawBoundaryMap m)
    (x y : Public.RootedMap.ExteriorVertex (encodeRawMap R)) :
    (∃ d, Public.cycleOf (encodeRawMap R).face d = (encodeRawMap R).externalFace ∧
      Public.cycleOf (encodeRawMap R).vertex d = x.val ∧
      Public.cycleOf (encodeRawMap R).vertex ((encodeRawMap R).edge d) = y.val) ↔
    ∃ d : R.ExternalDart,
      orbit R.rotation.vertex d.1 = (exteriorVertexEquiv R x).val ∧
      orbit R.rotation.vertex (R.rotation.edge d.1) = (exteriorVertexEquiv R y).val := by
  constructor
  · rintro ⟨d, hd, hx, hy⟩
    exact ⟨⟨d, (isExternal_encodeRawMap R d).mp hd⟩, hx, hy⟩
  · rintro ⟨⟨d, hd⟩, hx, hy⟩
    exact ⟨d, (isExternal_encodeRawMap R d).mpr hd, hx, hy⟩

private def boundaryGraphIso {m : ℕ} (R : RawBoundaryMap m) :
    (encodeRawMap R).boundaryGraph ≃g R.scoopGraph where
  toEquiv := exteriorVertexEquiv R
  map_rel_iff' := by
    intro x y
    simp only [Public.RootedMap.boundaryGraph, RawBoundaryMap.scoopGraph,
      SimpleGraph.fromRel_adj, boundaryGraph_rel]
    constructor
    · rintro ⟨hne, h | h⟩
      · exact ⟨fun hxy => hne (congrArg (exteriorVertexEquiv R) hxy), Or.inl h⟩
      · exact ⟨fun hxy => hne (congrArg (exteriorVertexEquiv R) hxy), Or.inr h⟩
    · rintro ⟨hne, h | h⟩
      · exact ⟨fun hxy => hne ((exteriorVertexEquiv R).injective hxy), Or.inl h⟩
      · exact ⟨fun hxy => hne ((exteriorVertexEquiv R).injective hxy), Or.inr h⟩

private theorem boundaryGraph_dist {m : ℕ} (R : RawBoundaryMap m)
    (x y : Public.RootedMap.ExteriorVertex (encodeRawMap R)) :
    R.scoopGraph.dist (boundaryGraphIso R x) (boundaryGraphIso R y) =
      (encodeRawMap R).boundaryGraph.dist x y := by
  have hG := (encodeRawMap R).boundaryGraph_connected
  have hH : R.scoopGraph.Connected := (boundaryGraphIso R).connected_iff.mp hG
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
    calc
      R.scoopGraph.dist (boundaryGraphIso R x) (boundaryGraphIso R y) ≤
          (p.map (boundaryGraphIso R).toHom).length := SimpleGraph.dist_le _
      _ = (encodeRawMap R).boundaryGraph.dist x y := by
        rw [SimpleGraph.Walk.length_map, hp]
  · obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist (boundaryGraphIso R x) (boundaryGraphIso R y)
    calc
      (encodeRawMap R).boundaryGraph.dist x y =
          (encodeRawMap R).boundaryGraph.dist
            ((boundaryGraphIso R).symm (boundaryGraphIso R x))
            ((boundaryGraphIso R).symm (boundaryGraphIso R y)) := by simp
      _ ≤ (p.map (boundaryGraphIso R).symm.toHom).length := SimpleGraph.dist_le _
      _ = R.scoopGraph.dist (boundaryGraphIso R x) (boundaryGraphIso R y) := by
        rw [SimpleGraph.Walk.length_map, hp]

private theorem boundaryGH_encodeRawMap {m : ℕ} (R : RawBoundaryMap m) :
    (encodeRawMap R).boundaryGH = rawScoopGH R := by
  let _ : MetricSpace (Public.RootedMap.ExteriorVertex (encodeRawMap R)) :=
    Public.graphMetric (encodeRawMap R).boundaryGraph (encodeRawMap R).boundaryGraph_connected
  let _ : MetricSpace R.ExteriorVertex := R.exteriorMetricSpace
  let _ : Nonempty (Public.RootedMap.ExteriorVertex (encodeRawMap R)) :=
    (encodeRawMap R).boundaryGraph_connected.nonempty
  let _ : Nonempty R.ExteriorVertex := ⟨R.exteriorRoot⟩
  change toGHSpace (Public.RootedMap.ExteriorVertex (encodeRawMap R)) =
    toGHSpace R.ExteriorVertex
  apply toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
  refine ⟨{ toEquiv := boundaryGraphIso R, isometry_toFun := ?_ }⟩
  apply Isometry.of_dist_eq
  intro x y
  change (R.scoopGraph.dist (boundaryGraphIso R x) (boundaryGraphIso R y) : ℝ) =
    ((encodeRawMap R).boundaryGraph.dist x y : ℝ)
  exact congrArg (fun n : ℕ => (n : ℝ)) (boundaryGraph_dist R x y)

private theorem perimeter_eq_of_public_iso {m : ℕ} {R S : Public.RootedMap m}
    (h : Public.RootedMap.Isomorphic R S) :
    R.faceDegree R.externalFace = S.faceDegree S.externalFace := by
  have hi := rawBoundaryMapIso_of_public h
  have hp := (decodeRawMap R).perimeter_eq_of_iso hi
  rw [← perimeter_encodeRawMap (decodeRawMap R),
    ← perimeter_encodeRawMap (decodeRawMap S)] at hp
  simpa only [encodeRawMap_decodeRawMap] using hp

private theorem boundaryGH_eq_of_public_iso {m : ℕ} {R S : Public.RootedMap m}
    (h : Public.RootedMap.Isomorphic R S) : R.boundaryGH = S.boundaryGH := by
  have hi := rawBoundaryMapIso_of_public h
  have hb := rawScoopGH_eq_of_iso hi
  rw [← boundaryGH_encodeRawMap (decodeRawMap R),
    ← boundaryGH_encodeRawMap (decodeRawMap S)] at hb
  simpa only [encodeRawMap_decodeRawMap] using hb

/-- The same perimeter and the same metric boundary, invariant under relabeling the darts. -/
theorem map_observables_proof (M : BGW.RandomMaps.OptionalBoundaryMap) :
    Public.perimeter (encodeMap M) = (match M with | none => 0 | some R => R.2.perimeter) ∧
    Public.boundary (encodeMap M) = CriticalCauchyCondensation.boundary M := by
  cases M with
  | none => exact ⟨rfl, rfl⟩
  | some M =>
    obtain ⟨m, M⟩ := M
    have hpub : Public.RootedMap.Isomorphic
        (Quotient.mk (Public.RootedMap.isoSetoid m) (encodeRawMap M.out)).out
        (encodeRawMap M.out) := Quotient.exact (Quotient.out_eq
      (Quotient.mk (Public.RootedMap.isoSetoid m) (encodeRawMap M.out)))
    have hout : BoundaryMap.ofRaw M.out = M := Quotient.out_eq M
    constructor
    · change (Quotient.mk (Public.RootedMap.isoSetoid m)
          (encodeRawMap M.out)).out.faceDegree
        (Quotient.mk (Public.RootedMap.isoSetoid m)
          (encodeRawMap M.out)).out.externalFace = M.perimeter
      rw [perimeter_eq_of_public_iso hpub]
      calc
        (encodeRawMap M.out).faceDegree (encodeRawMap M.out).externalFace = M.out.perimeter :=
          perimeter_encodeRawMap M.out
        _ = BoundaryMap.perimeter (BoundaryMap.ofRaw M.out) :=
          (BoundaryMap.perimeter_ofRaw M.out).symm
        _ = M.perimeter := congrArg BoundaryMap.perimeter hout
    · change (Quotient.mk (Public.RootedMap.isoSetoid m)
          (encodeRawMap M.out)).out.boundaryGH = boundaryScoopGH M
      rw [boundaryGH_eq_of_public_iso hpub]
      calc
        (encodeRawMap M.out).boundaryGH = rawScoopGH M.out := boundaryGH_encodeRawMap M.out
        _ = boundaryScoopGH (BoundaryMap.ofRaw M.out) :=
          (boundaryScoopGH_ofRaw M.out).symm
        _ = boundaryScoopGH M := congrArg boundaryScoopGH hout

private def publicFillingWeight (q : ℕ → ℝ≥0) {m : ℕ} (R : Public.RootedMap m) :
    ℝ≥0∞ :=
  letI : Fintype (Public.Cycles R.face) := Fintype.ofFinite _
  ∏ f ∈ Finset.univ.erase R.externalFace,
    if Even (R.faceDegree f) then (q (R.faceDegree f / 2) : ℝ≥0∞) else 0

private theorem publicFillingWeight_encodeRawMap (q : ℕ → ℝ≥0) {m : ℕ}
    (R : RawBoundaryMap m) :
    publicFillingWeight q (encodeRawMap R) = (rawFillingWeight q R : ℝ≥0∞) := by
  classical
  simp only [publicFillingWeight, rawFillingWeight, ENNReal.ofNNReal_finsetProd,
    apply_ite (fun w : ℝ≥0 => (w : ℝ≥0∞))]
  let sP := (@Finset.univ (Public.Cycles (encodeRawMap R).face) (Fintype.ofFinite _)).erase
    (encodeRawMap R).externalFace
  let sB := (@Finset.univ (OrbitClass R.rotation.facePerm) (Quotient.fintype _)).erase
    R.externalFace
  have hs : sP = sB := by
    ext f
    constructor
    · intro hf
      have hne := (Finset.mem_erase.mp hf).1
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    · intro hf
      have hne := (Finset.mem_erase.mp hf).1
      exact Finset.mem_erase.mpr ⟨hne,
        @Finset.mem_univ (Public.Cycles (encodeRawMap R).face) (Fintype.ofFinite _) f⟩
  change (∏ f ∈ sP, if Even ((encodeRawMap R).faceDegree f) then
    (q ((encodeRawMap R).faceDegree f / 2) : ℝ≥0∞) else 0) = _
  rw [hs]
  apply Finset.prod_congr rfl
  intro f hf
  rw [show (encodeRawMap R).faceDegree f = R.rotation.faceDegree f from rfl]
  split_ifs <;> simp

private theorem publicFillingWeight_eq_raw (q : ℕ → ℝ≥0) {m : ℕ} (R : Public.RootedMap m) :
    publicFillingWeight q R = (rawFillingWeight q (decodeRawMap R) : ℝ≥0∞) := by
  simpa only [encodeRawMap_decodeRawMap] using publicFillingWeight_encodeRawMap q (decodeRawMap R)

private theorem publicFillingWeight_eq_of_public_iso (q : ℕ → ℝ≥0) {m : ℕ}
    {R S : Public.RootedMap m} (h : Public.RootedMap.Isomorphic R S) :
    publicFillingWeight q R = publicFillingWeight q S := by
  have hi := rawBoundaryMapIso_of_public h
  have hQ : BoundaryMap.ofRaw (decodeRawMap R) = BoundaryMap.ofRaw (decodeRawMap S) :=
    BoundaryMap.ofRaw_eq_iff.mpr hi
  have hf := congrArg (fun N : BGW.RandomMaps.BoundaryMap m => fillingWeight q ⟨m, N⟩) hQ
  simp only [fillingWeight_ofRaw] at hf
  rw [publicFillingWeight_eq_raw q R, publicFillingWeight_eq_raw q S]
  exact congrArg (fun w : ℝ≥0 => (w : ℝ≥0∞)) hf

private theorem freePerimeterWeight_encodeMap (q : ℕ → ℝ≥0) (r : ℝ≥0)
    (M : BGW.RandomMaps.OptionalBoundaryMap) :
    Public.freePerimeterWeight q r (encodeMap M) = ric17FreePerimeterWeight q r M := by
  cases M with
  | none => rfl
  | some M =>
    obtain ⟨m, M⟩ := M
    have hpub : Public.RootedMap.Isomorphic
        (Quotient.mk (Public.RootedMap.isoSetoid m) (encodeRawMap M.out)).out
        (encodeRawMap M.out) := Quotient.exact (Quotient.out_eq
      (Quotient.mk (Public.RootedMap.isoSetoid m) (encodeRawMap M.out)))
    have hout : BoundaryMap.ofRaw M.out = M := Quotient.out_eq M
    simp only [encodeMap, Public.freePerimeterWeight, ric17FreePerimeterWeight]
    change (r : ℝ≥0∞) ^
        ((Quotient.mk (Public.RootedMap.isoSetoid m) (encodeRawMap M.out)).out.faceDegree
          (Quotient.mk (Public.RootedMap.isoSetoid m) (encodeRawMap M.out)).out.externalFace / 2) *
      publicFillingWeight q (Quotient.mk (Public.RootedMap.isoSetoid m)
        (encodeRawMap M.out)).out =
      (r : ℝ≥0∞) ^ (M.perimeter / 2) * (fillingWeight q ⟨m, M⟩ : ℝ≥0∞)
    have hp : (encodeRawMap M.out).faceDegree (encodeRawMap M.out).externalFace =
        M.perimeter := by
      calc
        (encodeRawMap M.out).faceDegree (encodeRawMap M.out).externalFace = M.out.perimeter :=
          perimeter_encodeRawMap M.out
        _ = BoundaryMap.perimeter (BoundaryMap.ofRaw M.out) :=
          (BoundaryMap.perimeter_ofRaw M.out).symm
        _ = M.perimeter := congrArg BoundaryMap.perimeter hout
    have hf : publicFillingWeight q (encodeRawMap M.out) =
        (fillingWeight q ⟨m, M⟩ : ℝ≥0∞) := by
      calc
        publicFillingWeight q (encodeRawMap M.out) = (rawFillingWeight q M.out : ℝ≥0∞) :=
          publicFillingWeight_encodeRawMap q M.out
        _ = (fillingWeight q ⟨m, BoundaryMap.ofRaw M.out⟩ : ℝ≥0∞) := by
          rw [fillingWeight_ofRaw]
        _ = (fillingWeight q ⟨m, M⟩ : ℝ≥0∞) :=
          congrArg (fun N : BGW.RandomMaps.BoundaryMap m =>
            (fillingWeight q ⟨m, N⟩ : ℝ≥0∞)) hout
    rw [perimeter_eq_of_public_iso hpub, hp, publicFillingWeight_eq_of_public_iso q hpub, hf]

private def decodeMap : Public.BoundaryMap → BGW.RandomMaps.OptionalBoundaryMap
  | none => none
  | some ⟨m, M⟩ => some ⟨m, BoundaryMap.ofRaw (decodeRawMap M.out)⟩

private theorem decodeMap_encodeMap : Function.LeftInverse decodeMap encodeMap := by
  rintro (_ | ⟨m, M⟩)
  · rfl
  · change (some ⟨m, BoundaryMap.ofRaw (decodeRawMap
        (Quotient.mk (Public.RootedMap.isoSetoid m) (encodeRawMap M.out)).out)⟩ :
        BGW.RandomMaps.OptionalBoundaryMap) = some ⟨m, M⟩
    have hpub : Public.RootedMap.Isomorphic
        (Quotient.mk (Public.RootedMap.isoSetoid m) (encodeRawMap M.out)).out
        (encodeRawMap M.out) := Quotient.exact (Quotient.out_eq
      (Quotient.mk (Public.RootedMap.isoSetoid m) (encodeRawMap M.out)))
    have hi : RawBoundaryMapIso (decodeRawMap
        (Quotient.mk (Public.RootedMap.isoSetoid m) (encodeRawMap M.out)).out) M.out :=
      rawBoundaryMapIso_of_public hpub
    have heq : BoundaryMap.ofRaw (decodeRawMap
        (Quotient.mk (Public.RootedMap.isoSetoid m) (encodeRawMap M.out)).out) = M :=
      (BoundaryMap.ofRaw_eq_iff.mpr hi).trans (Quotient.out_eq M)
    rw [heq]

private theorem encodeMap_decodeMap : Function.RightInverse decodeMap encodeMap := by
  rintro (_ | ⟨m, M⟩)
  · rfl
  · change (some ⟨m, Quotient.mk (Public.RootedMap.isoSetoid m) (encodeRawMap
        (BoundaryMap.ofRaw (decodeRawMap M.out)).out)⟩ : Public.BoundaryMap) = some ⟨m, M⟩
    have hi : RawBoundaryMapIso (BoundaryMap.ofRaw (decodeRawMap M.out)).out
        (decodeRawMap M.out) := BoundaryMap.ofRaw_eq_iff.mp
      (Quotient.out_eq (BoundaryMap.ofRaw (decodeRawMap M.out)))
    have hp : Public.RootedMap.Isomorphic
        (encodeRawMap (BoundaryMap.ofRaw (decodeRawMap M.out)).out) M.out := by
      simpa only [encodeRawMap_decodeRawMap] using public_isomorphic_encodeRawMap hi
    have hQ : Quotient.mk (Public.RootedMap.isoSetoid m)
        (encodeRawMap (BoundaryMap.ofRaw (decodeRawMap M.out)).out) = M :=
      (Quotient.sound hp).trans (Quotient.out_eq M)
    rw [hQ]

private theorem encodeMap_bijective : Function.Bijective encodeMap :=
  Function.bijective_iff_has_inverse.mpr
    ⟨decodeMap, decodeMap_encodeMap, encodeMap_decodeMap⟩

/-- The free-perimeter measure is transported by the rooted-class encoding. -/
theorem freePerimeterMeasure_eq_proof (q : ℕ → ℝ≥0) (r : ℝ≥0) :
    (∀ M, Public.freePerimeterWeight q r (encodeMap M) =
      BGW.RandomMaps.ric17FreePerimeterWeight q r M) ∧
    (BGW.RandomMaps.ric17FreePerimeterMeasure q r).map encodeMap =
      Public.freePerimeterMeasure q r := by
  refine ⟨freePerimeterWeight_encodeMap q r, ?_⟩
  have hm : Measurable encodeMap := measurable_from_top
  let e : BGW.RandomMaps.OptionalBoundaryMap ≃ Public.BoundaryMap :=
    Equiv.ofBijective encodeMap encodeMap_bijective
  rw [ric17FreePerimeterMeasure, Public.freePerimeterMeasure, Measure.map_sum hm.aemeasurable]
  simp_rw [Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm]
  calc
    Measure.sum (fun M => ric17FreePerimeterWeight q r M • Measure.dirac (encodeMap M)) =
        Measure.sum (fun M => Public.freePerimeterWeight q r (encodeMap M) •
          Measure.dirac (encodeMap M)) := by
      apply congrArg Measure.sum
      funext M
      rw [freePerimeterWeight_encodeMap]
    _ = Measure.sum ((fun N : Public.BoundaryMap => Public.freePerimeterWeight q r N •
        Measure.dirac N) ∘ e) := rfl
    _ = Measure.sum (fun N : Public.BoundaryMap => Public.freePerimeterWeight q r N •
        Measure.dirac N) := Measure.sum_comp_equiv e _

private theorem map_cond_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (f : α → β) (s : Set β) (hf : Measurable f) (hs : MeasurableSet s) :
    (ProbabilityTheory.cond μ (f ⁻¹' s)).map f = ProbabilityTheory.cond (μ.map f) s := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul _ hf.aemeasurable,
    ← Measure.restrict_map hf hs, Measure.map_apply hf hs]

private theorem preimage_perimeter_tail (k : ℕ) :
    encodeMap ⁻¹' {M | 2 * k ≤ Public.perimeter M} = atLeastPerimeterEvent k := by
  ext M
  change (2 * k ≤ Public.perimeter (encodeMap M) ↔ M ∈ atLeastPerimeterEvent k)
  rw [(map_observables_proof M).1]
  cases M with
  | none =>
    rw [none_mem_atLeastPerimeterEvent]
    change (2 * k ≤ 0 ↔ k = 0)
    omega
  | some N =>
    change (2 * k ≤ N.2.perimeter ↔ some N ∈ atLeastPerimeterEvent k)
    exact (some_mem_atLeastPerimeterEvent k N).symm

/-- The q-star face weights and the perimeter-conditioned laws agree. -/
theorem mapAtLeast_eq_proof (k : ℕ) :
    Public.qStar = CriticalCauchyCondensation.qStar ∧
    (CriticalCauchyCondensation.mapAtLeast k).map encodeMap = Public.mapAtLeast k := by
  refine ⟨rfl, ?_⟩
  rw [CriticalCauchyCondensation.mapAtLeast, Public.mapAtLeast, ← preimage_perimeter_tail k]
  rw [map_cond_preimage _ _ _ measurable_from_top (by trivial),
    (freePerimeterMeasure_eq_proof CriticalCauchyCondensation.qStar (1 / 6)).2]
  rfl

end CriticalCauchyCondensation.Public.BridgeProofs

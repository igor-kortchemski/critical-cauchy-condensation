module

public import CriticalCauchyCondensation.Public.Defs
public import CriticalCauchyCondensation.Defs
import BGW.StableTrees.IndexOne.Existence
import BGW.Looptrees.ParameterOneAux
import BGW.StableTrees.OffspringMean

/-! # Tree and random-walk transport between the internal and public encodings -/

public section

noncomputable section

open Filter GromovHausdorff MeasureTheory
open scoped ENNReal NNReal Topology
open scoped CriticalCauchyCondensation.Public

attribute [local instance] _root_.planeTreeMeasurableSpace
local instance cccBridgeTreesMapMeas : MeasurableSpace BGW.RandomMaps.OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation.Public.BridgeProofs

open BGW.StableTrees.IndexOne BGW.Looptrees ProbabilityTheory Set Classical

/-- Forget the internal depth-first enumeration and keep its set of addresses. -/
@[expose]
def encodeTree (t : BGW.PlaneTree) : Public.PlaneTree where
  vertices := t.vertices.toFinset
  root_mem := List.mem_toFinset.mpr ((t.mem_vertices_iff []).mpr (t.isVertex_nil))
  parent_mem p i h :=
    List.mem_toFinset.mpr ((t.mem_vertices_iff p).mpr
      (((t.mem_vertices_iff (p ++ [i])).mp (List.mem_toFinset.mp h)).prefix))
  earlier_mem p i j h hj := by
    have hi := (t.mem_vertices_iff (p ++ [i])).mp (List.mem_toFinset.mp h)
    obtain ⟨s, hs⟩ := hi.prefix
    exact List.mem_toFinset.mpr ((t.mem_vertices_iff _).mpr
      ((BGW.PlaneTree.isVertex_append_singleton_iff hs j).mpr
        (hj.trans ((BGW.PlaneTree.isVertex_append_singleton_iff hs i).mp hi))))

/-- Encode the internal rooted rotation system on the same dart labels. -/
@[expose]
def encodeRawMap {m : ℕ} (R : BGW.RandomMaps.RawBoundaryMap m) : Public.RootedMap m where
  edge := R.rotation.edge
  vertex := R.rotation.vertex
  root := R.rootDart
  edge_involutive := R.rotation.edge_involutive
  edge_fixedPointFree := R.rotation.edge_fixedPointFree
  connected := R.rotation.connected
  genus_zero := R.rotation.genus_zero

/-- Pass from the internal isomorphism quotient to the public one. -/
@[expose]
def encodeMap : BGW.RandomMaps.OptionalBoundaryMap → Public.BoundaryMap
  | none => none
  | some ⟨m, M⟩ => some ⟨m, Quotient.mk _ (encodeRawMap M.out)⟩

theorem offspring_nondegenerate_proof {μ : PMF ℕ} {L : ℝ → ℝ}
    (h : Public.Hμ μ L ∨ Public.HμLoc μ L) : μ 1 ≠ 1 := by
  intro hOne
  have hs := (μ.apply_eq_one_iff 1).mp hOne
  have hZero {n : ℕ} (hn : 2 ≤ n) : μ n = 0 := by
    have hNot : n ∉ μ.support := by simp [hs, show n ≠ 1 by omega]
    simpa [PMF.mem_support_iff] using hNot
  have impossible {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 1))
      (hz : ∀ n ≥ 2, f n = 0) : False := by
    have he : f =ᶠ[atTop] fun _ => 0 :=
      (eventually_ge_atTop 2).mono fun n hn => hz n hn
    have hf' : Tendsto f atTop (𝓝 0) := tendsto_const_nhds.congr' he.symm
    exact one_ne_zero (tendsto_nhds_unique hf hf')
  rcases h with h | h
  · apply impossible h.tail
    intro n hn
    have hMass : μ.toMeasure (Ici n) = 0 := by
      apply (μ.toMeasure_apply_eq_zero_iff measurableSet_Ici).mpr
      rw [hs, Set.disjoint_singleton_left]
      exact fun h => by have : n ≤ 1 := h; omega
    simp [measureReal_def, hMass]
  · exact impossible h.localMass fun n hn => by simp [hZero hn]

theorem weakLadderTail_eq_proof (μ : PMF ℕ) :
    Public.weakLadderTail (Public.stepLaw μ) =
      BGW.Probability.RandomWalk.weakLadderTail (BGW.StableTrees.stepLaw μ) := by
  let ν := BGW.StableTrees.stepLaw μ
  have : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (BGW.StableTrees.stepLaw μ))
  funext n
  let restrictPrefix : (ℕ → ℤ) → Fin n → ℤ := fun ω i => ω i
  have hMap : (Measure.infinitePi fun _ : ℕ => ν).map restrictPrefix =
      Measure.pi (fun _ : Fin n => ν) :=
    (Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective).trans
      (Measure.infinitePi_eq_pi _)
  change Public.weakLadderTail ν n = BGW.Probability.RandomWalk.weakLadderTail ν n
  rw [Public.weakLadderTail, BGW.Probability.RandomWalk.weakLadderTail, ← hMap,
    measureReal_def, measureReal_def, Measure.map_apply (by fun_prop) MeasurableSet.of_discrete]
  congr 2
  ext ω
  have hSum (k : Fin n) : (∑ j : Fin n, if j ≤ k then restrictPrefix ω j else 0) =
      BGW.Probability.RandomWalk.walkPath ω (k + 1) := by
    rw [BGW.Probability.RandomWalk.walkPath]
    change (∑ j : Fin n, if (j : ℕ) ≤ (k : ℕ) then ω j else 0) = _
    rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ (k : ℕ) then ω j else 0), ← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  change (∀ k : Fin n, (∑ j : Fin n, if j ≤ k then restrictPrefix ω j else 0) < 0) ↔ _
  simp only [hSum, Set.mem_ofPred_eq]
  exact ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k k.isLt⟩

private theorem mem_encodeTree (t : BGW.PlaneTree) (p : List ℕ) :
    p ∈ (encodeTree t).vertices ↔ t.IsVertex p :=
  List.mem_toFinset.trans (t.mem_vertices_iff p)

private theorem child_addresses (s : Finset (List ℕ)) (p : List ℕ) (d : ℕ)
    (h : ∀ i, p ++ [i] ∈ s ↔ i < d) :
    s.filter (fun v => ∃ i : ℕ, v = p ++ [i]) =
      (Finset.range d).image (fun i => p ++ [i]) := by
  ext v
  constructor
  · simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    rintro ⟨hv, i, rfl⟩
    exact ⟨i, (h i).mp hv, rfl⟩
  · simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    rintro ⟨i, hi, rfl⟩
    exact ⟨(h i).mpr hi, i, rfl⟩

private theorem append_child_injective (p : List ℕ) :
    Function.Injective (fun i : ℕ => p ++ [i]) :=
  fun _ _ h => List.singleton_inj.mp (List.append_cancel_left h)

private theorem encode_size (t : BGW.PlaneTree) : Public.size (encodeTree t) = t.size := by
  change t.vertices.toFinset.card = t.size
  rw [List.toFinset_card_of_nodup t.nodup_vertices, t.length_vertices]

private theorem encode_degree (t : BGW.PlaneTree) (p : List ℕ) :
    Public.outDegree (encodeTree t) p = t.degreeAt p := by
  have hc (i : ℕ) : p ++ [i] ∈ (encodeTree t).vertices ↔ i < t.degreeAt p := by
    rw [mem_encodeTree]
    by_cases hp : t.IsVertex p
    · obtain ⟨s, hs⟩ := hp
      rw [BGW.PlaneTree.degreeAt_of_fringe hs]
      exact BGW.PlaneTree.isVertex_append_singleton_iff hs i
    · have hp' : t.fringe? p = none := by
        cases hh : t.fringe? p with
        | none => rfl
        | some s => exact (hp ⟨s, hh⟩).elim
      exact iff_of_false (fun h => hp h.prefix) (by simp [BGW.PlaneTree.degreeAt, hp'])
  rw [Public.outDegree, child_addresses _ _ _ hc,
    Finset.card_image_of_injective _ (append_child_injective p), Finset.card_range]

theorem tree_observables_proof (t : BGW.PlaneTree) :
    Public.size (encodeTree t) = t.size ∧
    (∀ v, Public.outDegree (encodeTree t) v = t.degreeAt v) ∧
    Public.maxDegree (encodeTree t) = t.maxDegree ∧
    Public.firstMaxVertex (encodeTree t) = t.maxDegreeVertex ∧
    Public.maxDegreeDepth (encodeTree t) = t.maxDegreeDepth ∧
    ∀ i, Public.rankedDegree (encodeTree t) i = CriticalCauchyCondensation.rankedDegree t i := by
  have hMax : Public.maxDegree (encodeTree t) = t.maxDegree := by
    rw [Public.maxDegree]
    have hDegree : Public.outDegree (encodeTree t) = t.degreeAt := funext (encode_degree t)
    rw [hDegree]
    apply le_antisymm
    · exact Finset.sup_le fun v hv => BGW.PlaneTree.degreeAt_le_maxDegree ((mem_encodeTree t v).mp hv)
    · rw [← t.degreeAt_maxDegreeVertex]
      exact Finset.le_sup (f := t.degreeAt)
        ((mem_encodeTree t _).mpr t.maxDegreeVertex_isVertex)
  have hLe (u v : List ℕ) : (u = v ∨ List.Lex (· < ·) u v) ↔ u ≤ v := by
    rw [le_iff_eq_or_lt]
    rfl
  have hFirst : Public.firstMaxVertex (encodeTree t) = t.maxDegreeVertex := by
    let s := t.maximalVertices
    have hFilter : ((encodeTree t).vertices.filter
        (fun v => Public.outDegree (encodeTree t) v = Public.maxDegree (encodeTree t))) = s := by
      rw [funext (encode_degree t), hMax]
      rfl
    rw [Public.firstMaxVertex, hFilter]
    have hCmp : (fun u v : List ℕ => decide (u = v ∨ List.Lex (· < ·) u v)) =
        (fun u v : List ℕ => decide (u ≤ v)) := by
      funext u v
      exact decide_eq_decide.mpr (hLe u v)
    rw [hCmp]
    generalize hSort : s.toList.mergeSort (fun u v => decide (u ≤ v)) = l
    have hPerm : l.Perm s.toList := hSort ▸ List.mergeSort_perm _ _
    have hSorted : l.Pairwise (· ≤ ·) := hSort ▸ List.pairwise_mergeSort' _ _
    have hMem (v : List ℕ) : v ∈ l ↔ v ∈ s := hPerm.mem_iff.trans Finset.mem_toList
    cases l with
    | nil => simpa using (hMem _).mpr t.maxDegreeVertex_mem
    | cons v vs =>
      change v = t.maxDegreeVertex
      have hv := (hMem v).mp (List.mem_cons_self)
      apply le_antisymm
      · have hm := (hMem _).mpr t.maxDegreeVertex_mem
        rcases List.mem_cons.mp hm with he | hm
        · exact he.ge
        · exact (List.pairwise_cons.mp hSorted).1 _ hm
      · exact Finset.min'_le s v hv
  refine ⟨encode_size t, encode_degree t, hMax, hFirst, congrArg List.length hFirst, fun i => ?_⟩
  unfold Public.rankedDegree CriticalCauchyCondensation.rankedDegree
  rw [funext (encode_degree t)]
  have hPerm : ((encodeTree t).vertices.toList.map t.degreeAt).Perm t.degrees := by
    rw [← t.map_degreeAt_vertices]
    exact (List.toFinset_toList t.nodup_vertices).map _
  have hSort := ((List.mergeSort_perm _ _).trans
    (hPerm.trans (List.mergeSort_perm _ _).symm)).eq_of_pairwise' (r := (· ≥ ·))
      (List.pairwise_mergeSort' _ _) (List.pairwise_mergeSort' _ _)
  rw [hSort]

private theorem toGHSpace_eq_of_dist {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y] (e : X ≃ Y)
    (h : ∀ x y, dist (e x) (e y) = dist x y) : toGHSpace X = toGHSpace Y :=
  toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ⟨⟨e, Isometry.of_dist_eq h⟩⟩

theorem gh_classes_proof :
    Public.scaleGH = CriticalCauchyCondensation.scaleGH ∧
    Public.circleGH = BGW.Looptrees.circleGH := by
  constructor
  · funext c g
    by_cases hc : 0 < c
    · simp only [Public.scaleGH, CriticalCauchyCondensation.scaleGH, dite_eq_left hc]
      let d : Set.Ioi (0 : ℝ) := ⟨c, hc⟩
      exact @toGHSpace_eq_of_dist g.Rep (BGW.MetricMeasure.ScaledMetric d g.Rep)
        (Public.scaledMetric c hc) _ _ _ _ _
        (BGW.MetricMeasure.ScaledMetric.equiv d g.Rep) (fun _ _ => rfl)
    · simp [Public.scaleGH, CriticalCauchyCondensation.scaleGH, hc]
  · funext r
    by_cases hr : 0 < r
    · rw [Public.circleGH, dite_eq_left hr]
      let : Fact (0 < r) := ⟨hr⟩
      exact ParameterOneAux.toGHSpace_addCircle_eq_circleGH r
    · simp [Public.circleGH, BGW.Looptrees.circleGH, hr]

theorem scaledLoop_eq_proof (c : ℝ) (t : BGW.PlaneTree) :
    Public.scaledLoop c (encodeTree t) = CriticalCauchyCondensation.scaledLoop c t := by
  rw [Public.scaledLoop, gh_classes_proof.1, CriticalCauchyCondensation.scaledLoop]
  congr 1
  let e : {v // v ∈ (encodeTree t).vertices} ≃ LoopPrimePoint t :=
    (Equiv.subtypeEquivRight (mem_encodeTree t)).trans (LoopPrimePoint.equivVertex t).symm
  let E : Public.loopGraph (encodeTree t) ≃g loopPrimeGraph t :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        simp only [Public.loopGraph, loopPrimeGraph, SimpleGraph.fromRel_adj, e.injective.ne_iff]
        simp only [encode_degree, childCount_eq_degreeAt]
        rfl }
  let : MetricSpace {v // v ∈ (encodeTree t).vertices} :=
    Public.graphMetric _ (Public.loopGraph_connected (encodeTree t))
  let : Nonempty {v // v ∈ (encodeTree t).vertices} :=
    (Public.loopGraph_connected (encodeTree t)).nonempty
  refine toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ⟨⟨e, Isometry.of_dist_eq ?_⟩⟩
  intro x y
  rw [dist_loopPrime_eq]
  change ((loopPrimeGraph t).dist (E x) (E y) : ℝ) =
    ((Public.loopGraph (encodeTree t)).dist x y : ℝ)
  congr 1
  obtain ⟨p, hp⟩ := (Public.loopGraph_connected (encodeTree t)).exists_path_of_dist x y
  obtain ⟨q, hq⟩ := (loopPrimeGraph_connected t).exists_path_of_dist (E x) (E y)
  apply le_antisymm
  · simpa [hp] using (SimpleGraph.dist_le (p.map E.toHom))
  · simpa [hq] using (SimpleGraph.dist_le (q.map E.symm.toHom))

open BGW.LocallyFinite

private theorem public_mem_child (t : Public.PlaneTree) (p : List ℕ) (i : ℕ) :
    p ++ [i] ∈ t.vertices ↔ i < Public.outDegree t p := by
  let bound := t.vertices.sup (fun v => v.getLastD 0 + 1)
  let children := (Finset.range bound).filter (fun j => p ++ [j] ∈ t.vertices)
  have hChildren (j : ℕ) : j ∈ children ↔ p ++ [j] ∈ t.vertices := by
    simp only [children, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hj
    have h := Finset.le_sup (f := fun v : List ℕ => v.getLastD 0 + 1) hj
    simpa [bound, Nat.lt_iff_add_one_le] using h
  have hRange : ∃ d, children = Finset.range d := by
    by_cases h : children.Nonempty
    · let m := children.max' h
      refine ⟨m + 1, ?_⟩
      ext j
      rw [Finset.mem_range]
      constructor
      · intro hj
        exact Nat.lt_succ_of_le (Finset.le_max' _ _ hj)
      · intro hj
        have hm := (hChildren m).mp (Finset.max'_mem children h)
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
        · exact (hChildren j).mpr (t.earlier_mem p m j hm hj')
        · exact (hChildren m).mpr hm
    · exact ⟨0, by simpa using Finset.not_nonempty_iff_eq_empty.mp h⟩
  obtain ⟨d, hd⟩ := hRange
  have hMem (j : ℕ) : p ++ [j] ∈ t.vertices ↔ j < d := by
    rw [← hChildren, hd, Finset.mem_range]
  rw [Public.outDegree, child_addresses _ _ _ hMem,
    Finset.card_image_of_injective _ (append_child_injective p), Finset.card_range]
  exact hMem i

/-- Presence of a child in the one-based locally finite encoding. The induction
is the one used in `BGW.Spine.PointedShapeQuotientAux`. -/
private theorem present_snoc (T : Tree) (v : Address) (j : ℕ) :
    Present T (v ++ [j]) ↔ Present T v ∧ 1 ≤ j ∧ j ≤ T.val v := by
  induction v generalizing T with
  | nil => simp [degree]
  | cons i v ih =>
    simp only [List.cons_append, present_cons, ih (child T i), child_offspring]
    tauto

private theorem public_tree_ext {s t : Public.PlaneTree} (h : s.vertices = t.vertices) :
    s = t := by
  cases s
  cases t
  cases h
  rfl

/-- Prune the public offspring field on one-based addresses, then decode the finite tree. -/
private theorem encodeTree_surjective : Function.Surjective encodeTree := by
  intro t
  let f : Offspring := fun u => Public.outDegree t (u.map Nat.pred)
  let T := prune f
  have hPresent (p : List ℕ) : Present T (BGW.PlaneTree.positiveAddress p) ↔ p ∈ t.vertices := by
    induction p using List.reverseRecOn with
    | nil => exact iff_of_true (present_nil T) t.root_mem
    | append_singleton p i ih =>
      rw [BGW.PlaneTree.positiveAddress, List.map_append]
      change Present T (BGW.PlaneTree.positiveAddress p ++ [i + 1]) ↔ _
      rw [present_snoc]
      constructor
      · rintro ⟨hp, -, hi⟩
        rw [prune_val_of_present hp] at hi
        have hIndex : i < Public.outDegree t p := by
          simpa [f, BGW.PlaneTree.positiveAddress, List.map_map, Function.comp_def] using hi
        exact (public_mem_child t p i).mpr hIndex
      · intro hi
        have hp := ih.mpr (t.parent_mem p i hi)
        refine ⟨hp, Nat.succ_pos _, ?_⟩
        rw [prune_val_of_present hp]
        simpa [f, BGW.PlaneTree.positiveAddress, List.map_map, Function.comp_def] using
          Nat.succ_le_of_lt ((public_mem_child t p i).mp hi)
  have hFinite : FiniteVertices T := by
    apply (t.vertices.finite_toSet.image BGW.PlaneTree.positiveAddress).subset
    intro u hu
    obtain ⟨p, rfl⟩ := BGW.PlaneTree.exists_positiveAddress_of_present hu
    exact ⟨p, (hPresent p).mp hu, rfl⟩
  obtain ⟨s, hs⟩ := (exists_toLocallyFinite_iff T).mpr hFinite
  refine ⟨s, public_tree_ext ?_⟩
  ext p
  rw [mem_encodeTree, ← s.present_toLocallyFinite, hs, hPresent]

private theorem encodeTree_injective : Function.Injective encodeTree := by
  intro s t h
  apply BGW.PlaneTree.toLocallyFinite_injective
  apply Subtype.ext
  funext u
  by_cases hs : Present s.toLocallyFinite u
  · obtain ⟨p, rfl⟩ := BGW.PlaneTree.exists_positiveAddress_of_present hs
    change s.offspringAt _ = t.offspringAt _
    rw [s.offspringAt_positiveAddress, t.offspringAt_positiveAddress]
    change s.degreeAt p = t.degreeAt p
    rw [← encode_degree, ← encode_degree, h]
  · have ht : ¬ Present t.toLocallyFinite u := by
      intro ht
      obtain ⟨p, rfl⟩ := BGW.PlaneTree.exists_positiveAddress_of_present ht
      apply hs
      rw [s.present_toLocallyFinite, ← mem_encodeTree, h, mem_encodeTree,
        ← t.present_toLocallyFinite]
      exact ht
    rw [not_present_offspring_zero _ _ hs, not_present_offspring_zero _ _ ht]

private theorem measurable_encodeDecode :
    Measurable (encodeTree ∘ finiteTreeOrLeaf) :=
  (measurable_from_top (f := encodeTree)).comp measurable_finiteTreeOrLeaf

/-- Restrict to finite trees before decoding, so this identity also applies to supercritical laws. -/
private theorem finiteLaw_map (μ : PMF ℕ) :
    ((bienaymeLaw μ.toMeasure).restrict {T | FiniteVertices T}).map
        (encodeTree ∘ finiteTreeOrLeaf) = Public.treeLaw μ := by
  rw [bienaymeLaw_restrict_finiteVertices, Public.treeLaw]
  ext A hA
  rw [Measure.map_apply measurable_encodeDecode hA,
    Measure.sum_apply _ (measurable_encodeDecode hA), Measure.sum_apply _ hA]
  let e := Equiv.ofBijective encodeTree ⟨encodeTree_injective, encodeTree_surjective⟩
  rw [← e.tsum_eq]
  refine tsum_congr fun t => ?_
  simp only [Measure.smul_apply, Measure.dirac_apply' _ (measurable_encodeDecode hA),
    Measure.dirac_apply' _ hA, Set.indicator, Set.mem_preimage, Function.comp_apply,
    finiteTreeOrLeaf_toLocallyFinite, Pi.one_apply, smul_eq_mul]
  change _ * (if encodeTree t ∈ A then 1 else 0) = _ * (if encodeTree t ∈ A then 1 else 0)
  rw [BGW.PlaneTree.weight, ← t.map_degreeAt_vertices, List.map_map]
  simp only [Function.comp_def, PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton _)]
  rw [← List.prod_toFinset _ t.nodup_vertices]
  change _ = (∏ v ∈ t.vertices.toFinset, μ (Public.outDegree (encodeTree t) v)) * _
  simp only [encode_degree]

private theorem ae_finite (μ : PMF ℕ) (hc : BGW.StableTrees.IsCritical μ) (hμ1 : μ 1 ≠ 1) :
    ∀ᵐ T ∂bienaymeLaw μ.toMeasure, FiniteVertices T :=
  ae_finiteVertices_bienaymeLaw μ.toMeasure
    (BGW.StableTrees.isCritical_iff_offspringMean_eq_one μ |>.mp hc).le
    (by rwa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 1)])

theorem treeLaw_eq_proof (μ : PMF ℕ) (hc : BGW.StableTrees.IsCritical μ) (hμ1 : μ 1 ≠ 1) :
    (CriticalCauchyCondensation.treeLaw μ).map encodeTree = Public.treeLaw μ := by
  rw [CriticalCauchyCondensation.treeLaw,
    Measure.map_map measurable_from_top measurable_finiteTreeOrLeaf,
    ← finiteLaw_map μ, Measure.restrict_eq_self_of_ae_mem (s := {T | FiniteVertices T}) (ae_finite μ hc hμ1)]

private theorem cond_map_of_ae_preimage (M : Measure Tree) (E : Set Tree)
    (A : Set Public.PlaneTree) (hE : MeasurableSet E)
    (h : E =ᵐ[M] (encodeTree ∘ finiteTreeOrLeaf) ⁻¹' A) :
    (M[|E]).map (encodeTree ∘ finiteTreeOrLeaf) =
      (M.map (encodeTree ∘ finiteTreeOrLeaf))[|A] := by
  have hA : MeasurableSet A := trivial
  ext B hB
  rw [Measure.map_apply measurable_encodeDecode hB, cond_apply hE, cond_apply hA,
    Measure.map_apply measurable_encodeDecode hA,
    Measure.map_apply measurable_encodeDecode (hA.inter hB)]
  rw [measure_congr h]
  congr 1
  apply measure_congr
  filter_upwards [h] with T hT
  simp only [Set.mem_inter_iff, Set.mem_preimage] at hT ⊢
  rw [hT]

theorem conditioned_tree_laws_proof (μ : PMF ℕ) (n : ℕ) :
    (CriticalCauchyCondensation.treeExact μ n).map encodeTree = Public.treeExact μ n ∧
    (BGW.StableTrees.IsCritical μ → μ 1 ≠ 1 →
      (CriticalCauchyCondensation.treeAtLeast μ n).map encodeTree = Public.treeAtLeast μ n) := by
  let M := bienaymeLaw μ.toMeasure
  let F : Set Tree := {T | FiniteVertices T}
  change (sizeConditionedPlaneTreeLaw μ.toMeasure n).map encodeTree = _ ∧ _
  constructor
  · have hSubset : sizeEvent n ⊆ F := fun _ h => h.1
    have hCond : M[|sizeEvent n] = (M.restrict F)[|sizeEvent n] := by
      unfold ProbabilityTheory.cond
      rw [Measure.restrict_eq_self M hSubset, Measure.restrict_restrict_of_subset hSubset]
    rw [sizeConditionedPlaneTreeLaw_eq_map, Measure.map_map measurable_from_top
      measurable_finiteTreeOrLeaf, hCond, Public.treeExact, ← finiteLaw_map μ]
    refine cond_map_of_ae_preimage _ _ _ (measurableSet_sizeEvent n) ?_
    filter_upwards [ae_restrict_mem measurableSet_finiteVertices (μ := M)] with T hT
    obtain ⟨s, rfl⟩ := (exists_toLocallyFinite_iff T).mpr hT
    simp only [Set.mem_preimage, Function.comp_apply, finiteTreeOrLeaf_toLocallyFinite,
      Set.mem_ofPred_eq, encode_size, toLocallyFinite_mem_sizeEvent_iff]
  · intro hc hμ1
    open BGW.StableTrees.DiscreteForest in
    have hEvent : BGW.StableTrees.Attraction.sizeGeEvent n =ᵐ[M]
        (encodeTree ∘ finiteTreeOrLeaf) ⁻¹' {t | n ≤ Public.size t} := by
      filter_upwards [ae_finite μ hc hμ1] with T hT
      obtain ⟨s, rfl⟩ := (exists_toLocallyFinite_iff T).mpr hT
      simp only [Set.mem_preimage, Function.comp_apply, finiteTreeOrLeaf_toLocallyFinite,
        Set.mem_ofPred_eq, encode_size, toLocallyFinite_mem_sizeGe]
    have hMap : M.map (encodeTree ∘ finiteTreeOrLeaf) = Public.treeLaw μ := by
      rw [← Measure.map_map measurable_from_top measurable_finiteTreeOrLeaf]
      exact treeLaw_eq_proof μ hc hμ1
    have hMass : M (BGW.StableTrees.Attraction.sizeGeEvent n) =
        Public.treeLaw μ {t | n ≤ Public.size t} := by
      rw [← hMap, Measure.map_apply measurable_encodeDecode (by trivial)]
      exact measure_congr hEvent
    open BGW.StableTrees.DiscreteForest in
    change ((tailTreeLaw μ n).map finiteTreeOrLeaf).toMeasure.map encodeTree = _
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_from_top
      measurable_finiteTreeOrLeaf, Public.treeAtLeast, ← hMass]
    by_cases h : M (BGW.StableTrees.Attraction.sizeGeEvent n) = 0
    · rw [ite_eq_left h]
      have hLeaf : (BGW.StableTrees.DiscreteForest.tailTreeLaw μ n).toMeasure =
          Measure.dirac BGW.LocallyFinite.leaf := by
        simp [BGW.StableTrees.DiscreteForest.tailTreeLaw, ← show
          M = bienaymeLaw μ.toMeasure from rfl, h]
      rw [hLeaf, Measure.map_dirac' measurable_encodeDecode]
      change Measure.dirac (encodeTree (finiteTreeOrLeaf BGW.LocallyFinite.leaf)) = _
      rw [← BGW.PlaneTree.toLocallyFinite_leaf, finiteTreeOrLeaf_toLocallyFinite]
      rfl
    · rw [ite_eq_right h, BGW.StableTrees.DiscreteForest.tailTreeLaw_toMeasure μ n h, ← hMap]
      exact cond_map_of_ae_preimage _ _ _
        (BGW.StableTrees.DiscreteForest.measurableSet_sizeGeEvent n) hEvent

end CriticalCauchyCondensation.Public.BridgeProofs

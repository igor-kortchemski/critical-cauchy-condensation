module

public import CriticalCauchyCondensation.Proofs.Proposition8
public import CriticalCauchyCondensation.Proofs.Proposition16
public import CriticalCauchyCondensation.Proofs.Theorem21
public import CriticalCauchyCondensation.Proofs.Corollary22
public import CriticalCauchyCondensation.Proofs.CauchyFunctionalLimit
public import CriticalCauchyCondensation.Proofs.Measurability
public import BGW.Probability.TotalVariation.Bounds
public import BGW.Probability.TotalVariation.Discrete
public import BGW.MetricMeasure.WeakPerturbation
public import BGW.LocallyFinite.NongenericHeightAuxFDDWindows
import all BGW.Looptrees.TailTreeMaximum

/-!
# Proof of Theorem 2

The height of the first maximum-degree vertex is transferred from the exact tree
to the reversed walk using the finite-path change of law and the unique forced jump.
-/

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccTheorem2ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTheorem2GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTheorem2MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

open BGW.LocallyFinite.NongenericHeight (recordCount weakRecord)
open BGW.Probability.WordStatistics (listMaxDegree le_listMaxDegree_of_mem listMaxDegree_mem)

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

local instance theorem2WalkProbability (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (walkLaw ν) := by
  unfold walkLaw
  infer_instance

namespace Theorem2

abbrev Path (n : ℕ) := Fin (n + 1) → ℤ

@[expose] def treePath (n : ℕ) (t : PlaneTree) : Path n := fun i => t.lukasiewicz i
@[expose] def walkPathFin (n : ℕ) (ω : Increments) : Path n := fun i => W ω i

noncomputable def firstMaxJump_aux (n : ℕ) (u : Increments) : ℕ :=
  sInf {j | j < n ∧ ∀ i < n, u i ≤ u j}

private noncomputable def pathU (n : ℕ) (p : Path n) : ℕ :=
  firstMaxJump_aux n fun i => if h : i < n then
    p ⟨i + 1, Nat.succ_lt_succ h⟩ - p ⟨i, Nat.lt_succ_of_lt h⟩ else 0

private def pathPos {n : ℕ} (p : Path n) (i : ℕ) : ℤ :=
  if h : i < n + 1 then p ⟨i, h⟩ else 0

noncomputable def pathHeight (n : ℕ) (p : Path n) : ℕ := by
  classical
  exact ((Finset.range (pathU n p)).filter fun j => ∀ k, j ≤ k → k ≤ pathU n p →
    pathPos p j ≤ pathPos p k).card

private theorem pathHeight_zero (p : Path 0) : pathHeight 0 p = 0 := by
  classical
  unfold pathHeight
  rw [show pathU 0 p = 0 by unfold pathU firstMaxJump_aux; simp]
  simp

theorem firstMaxJump_aux_eq {n v : ℕ} {u : Increments} (hv : v < n)
    (hmax : ∀ i < n, u i ≤ u v) (hbefore : ∀ i < v, u i < u v) :
    firstMaxJump_aux n u = v := by
  have hmem : v ∈ {j | j < n ∧ ∀ i < n, u i ≤ u j} := ⟨hv, hmax⟩
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_of_not_gt
  intro hlt
  have hs := Nat.sInf_mem ⟨v, hmem⟩
  exact (not_lt_of_ge (hs.2 v hv)) (hbefore _ hlt)

private theorem pathU_walk (n : ℕ) (ω : Increments) :
    pathU n (walkPathFin n ω) = firstMaxJump_aux n ω := by
  unfold pathU firstMaxJump_aux walkPathFin
  congr 1
  ext j
  simp only [Set.mem_ofPred_eq]
  apply and_congr_right
  intro hj
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro hi
  simp only [hi, hj, dite_true]
  change (walkPath ω (i + 1) - walkPath ω i ≤ walkPath ω (j + 1) - walkPath ω j) ↔ _
  rw [walkPath_succ, walkPath_succ]
  omega

private theorem pathStep_tree_getElem (t : PlaneTree) {i : ℕ} (hi : i < t.size) :
    (if h : i < t.size then treePath t.size t ⟨i + 1, Nat.succ_lt_succ h⟩ -
      treePath t.size t ⟨i, Nat.lt_succ_of_lt h⟩ else 0) =
      t.increments[i]'(by simpa only [PlaneTree.length_increments] using hi) := by
  have hinc : i < t.increments.length := by simpa only [PlaneTree.length_increments] using hi
  simp only [hi, dite_true, treePath, PlaneTree.lukasiewicz]
  rw [List.take_succ_eq_append_getElem hinc, List.sum_append]
  simp

private theorem ustar_eq_firstMaxIndex (t : PlaneTree) :
    Ustar t = t.degrees.idxOf t.maxDegree := by
  have hget := t.maxDegreeVertex_eq_getElem?_idxOf
  obtain ⟨hk, heq⟩ := List.getElem?_eq_some_iff.mp hget
  unfold Ustar
  rw [← heq]
  exact t.nodup_vertices.idxOf_getElem _ hk

private theorem pathU_tree (t : PlaneTree) :
    pathU t.size (treePath t.size t) = Ustar t := by
  let v := t.degrees.idxOf t.maxDegree
  have hmem : t.maxDegree ∈ t.degrees := listMaxDegree_mem (by
    cases t with | node ts => simp [PlaneTree.degrees_node])
  have hv : v < t.size := by
    simpa only [PlaneTree.length_degrees] using List.idxOf_lt_length_of_mem hmem
  have hstep (i : ℕ) (hi : i < t.size) :
      (if h : i < t.size then treePath t.size t ⟨i + 1, Nat.succ_lt_succ h⟩ -
        treePath t.size t ⟨i, Nat.lt_succ_of_lt h⟩ else 0) =
        ((t.degrees[i]'(by simpa only [PlaneTree.length_degrees] using hi) : ℤ) - 1) := by
    rw [pathStep_tree_getElem t hi]
    simp only [PlaneTree.increments, List.getElem_map]
  have hvstep :
      (if h : v < t.size then treePath t.size t ⟨v + 1, Nat.succ_lt_succ h⟩ -
        treePath t.size t ⟨v, Nat.lt_succ_of_lt h⟩ else 0) = (t.maxDegree : ℤ) - 1 := by
    rw [hstep v hv]
    congr 1
    simp [v, List.getElem_idxOf]
  rw [ustar_eq_firstMaxIndex]
  apply firstMaxJump_aux_eq hv
  · intro i hi
    rw [hstep i hi, hvstep]
    have hle := le_listMaxDegree_of_mem (d := t.degrees[i]'
      (by simpa only [PlaneTree.length_degrees] using hi)) (List.getElem_mem _)
    have hle' : t.degrees[i]'(by simpa only [PlaneTree.length_degrees] using hi) ≤
        t.maxDegree := hle
    omega
  · intro i hiv
    have hi : i < t.size := hiv.trans hv
    rw [hstep i hi, hvstep]
    have hlt : t.degrees[i]'(by simpa only [PlaneTree.length_degrees] using hi) < t.maxDegree := by
      apply lt_of_le_of_ne (le_listMaxDegree_of_mem (List.getElem_mem _))
      intro heq
      have hilen : (t.degrees.take (i + 1)).length = i + 1 := by
        rw [List.length_take, PlaneTree.length_degrees, Nat.min_eq_left (by omega)]
      have hgetraw := List.getElem_mem (l := t.degrees.take (i + 1)) (n := i) (by omega)
      have hget : t.degrees[i]'(by simpa only [PlaneTree.length_degrees] using hi) ∈
          t.degrees.take (i + 1) := by simpa only [List.getElem_take] using hgetraw
      have hget' : t.maxDegree ∈ t.degrees.take (i + 1) := by
        change listMaxDegree t.degrees ∈ t.degrees.take (i + 1)
        rw [← heq]
        exact hget
      have hfirst := (List.take_prefix (i + 1) t.degrees).idxOf_eq_of_mem hget'
      have hsmall := List.idxOf_lt_length_of_mem hget'
      rw [hfirst, hilen] at hsmall
      change v < i + 1 at hsmall
      omega
    omega


private theorem step_atom (μ : PMF ℕ) (k : ℕ) :
    stepLaw μ {(k : ℤ) - 1} = μ k := by
  rw [stepLaw, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    ← PMF.toMeasure_apply_singleton μ k (measurableSet_singleton _)]
  congr 1
  ext j
  simp

set_option maxHeartbeats 1000000 in
private theorem hxLoc_of_offspring (hμ : HμLoc μ L) : HXLoc (stepLaw μ) L := by
  open BGW.StableTrees.Attraction in
  refine ⟨stepLaw_lt_neg_one μ, integrable_stepLaw hμ.critical, mean_stepLaw hμ.critical,
    hμ.slow, ?_⟩
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    refine ((tendsto_inv_atTop_zero.comp hn).const_add 1).congr' ?_ |>.trans_eq (by norm_num)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    dsimp only [Function.comp_apply]
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
  have hL := BGW.StableTrees.Attraction.TailTransfer.slow_ratio_tendsto hμ.slow.measurable
    (fun x hx => (hμ.slow.pos x hx).le) hμ.slow.variation one_pos hn hr
  have hs : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_add_atTop_nat 1
  have H := (((hμ.localMass.comp hs).mul hL).div (hr.pow 2) (by norm_num))
  simp only [one_mul, one_pow, div_one] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn'
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn'
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hatom := step_atom μ (n + 1)
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hatom
  change _ = (stepLaw μ).real {(n : ℤ)} / (L n / (n : ℝ)^2)
  rw [Measure.real, hatom]
  simp only [Function.comp_apply, Pi.div_apply]
  rw [div_mul_cancel₀ _ hn0.ne', Nat.cast_add, Nat.cast_one]
  field_simp [hn0.ne', h1.ne', (hμ.slow.pos _ hn0).ne', (hμ.slow.pos _ h1).ne']

private theorem tail_asymptotic (hν : HXLoc ν L) :
    Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1) := by
  have hlocal : Tendsto (fun k : ℕ => ν.real {z : ℤ | z = (k : ℤ)} /
      (L k / (k : ℝ) ^ 2)) atTop (𝓝 1) := by
    simpa only [Asymptotic, Set.ofPred_eq_eq_singleton] using hν.localMass
  exact BGW.StableTrees.IndexOne.nonstrictTail_div_local_tendsto_one
    ν hν.slow.pos hν.slow.measurable hν.slow.variation hlocal

private theorem hx_of_offspringLoc (hμ : HμLoc μ L) : HX (stepLaw μ) L :=
  let h := hxLoc_of_offspring hμ
  ⟨h.skipFree, h.integrable, h.centered, h.slow, tail_asymptotic h⟩

-- Adapted from BGW.StableTrees.IndexOne.DeletedResidual.
private theorem atom_neg_one_pos_of_mean_zero {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) (hmean : (∫ z, (z : ℝ) ∂ν) = 0) :
    0 < ν.real {-1} := by
  by_contra hnot
  have hzeroReal : ν.real {-1} = 0 :=
    le_antisymm (le_of_not_gt hnot) measureReal_nonneg
  have hzero : ν {-1} = 0 := (measureReal_eq_zero_iff (measure_ne_top ν _)).1 hzeroReal
  have hnonneg : ∀ᵐ z : ℤ ∂ν, (0 : ℝ) ≤ (z : ℝ) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hν.skipFree,
      measure_eq_zero_iff_ae_notMem.mp hzero] with z hz hzneg
    have hz1 : -1 ≤ z := by exact_mod_cast le_of_not_gt hz
    have hzne : z ≠ -1 := by simpa using hzneg
    have hz0 : 0 ≤ z := by omega
    exact_mod_cast hz0
  have haezero : (fun z : ℤ => (z : ℝ)) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hν.integrable).1 hmean
  have hnull : ν {z : ℤ | 0 < (z : ℝ)} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [haezero] with z hz hpos
    simp only [Pi.zero_apply] at hz
    linarith
  have hrealzero : ν.real {z : ℤ | 0 < (z : ℝ)} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top ν _)).2 hnull
  have hpos : 0 < ν.real {z : ℤ | (0 : ℝ) < (z : ℝ)} := hν.tail_pos 0
  linarith

private theorem branching_of_local (hμ : HμLoc μ L) : 0 < μ 0 ∧ μ 0 + μ 1 < 1 := by
  have h := hx_of_offspringLoc hμ
  have hzero := atom_neg_one_pos_of_mean_zero
    (CauchyFunctionalLimit.indexOneStepLaw h) h.centered
  have h0 := step_atom μ 0
  norm_num at h0
  rw [Measure.real, h0, ENNReal.toReal_pos_iff] at hzero
  obtain ⟨k, hk, hp⟩ := ((eventually_ge_atTop (2 : ℕ)).and
    (hμ.localMass.eventually (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num)) |>.and
     (hμ.localMass.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))))).exists
  have hkpos : 0 < μ k := by
    by_contra! hz
    simpa [nonpos_iff_eq_zero.mp hz] using hp.2
  have hsum : ∑ j ∈ ({0, 1, k} : Finset ℕ), μ j ≤ 1 := by
    simpa only [PMF.tsum_coe] using
      ENNReal.sum_le_tsum (s := ({0, 1, k} : Finset ℕ)) (f := μ)
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_singleton, ← add_assoc] at hsum
  refine ⟨hzero.1, ?_⟩
  exact lt_of_lt_of_le (ENNReal.lt_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top
    (le_trans le_self_add hsum)) hkpos.ne') hsum

private theorem eventually_sizeEvent_ne_zero (hμ : HμLoc μ L) :
    ∀ᶠ n : ℕ in atTop, BGW.LocallyFinite.bienaymeLaw μ.toMeasure
      (BGW.LocallyFinite.sizeEvent n) ≠ 0 := by
  have hμ0 : μ 0 ≠ 0 := (branching_of_local hμ).1.ne'
  have hn : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) := eventually_gt_atTop 0 |>.mono fun _ hn => by
    exact_mod_cast hn
  have hp := hμ.localMass.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hprevHp := (tendsto_sub_atTop_nat 1).eventually hp
  have hprevHn := (tendsto_sub_atTop_nat 1).eventually hn
  filter_upwards [hprevHp, hprevHn, eventually_gt_atTop 1] with n hk hkR hn1
  have hden : 0 < L ((n - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) ^ 2 :=
    div_pos (hμ.slow.pos _ hkR) (sq_pos_of_pos hkR)
  have hreal : 0 < (μ (n - 1)).toReal :=
    (div_pos_iff_of_pos_right hden).mp hk
  have hμk : μ (n - 1) ≠ 0 := by
    intro hz
    simp [hz] at hreal
  have hμkm : μ.toMeasure {n - 1} ≠ 0 := by
    rwa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hμ0m : μ.toMeasure {0} ≠ 0 := by
    rwa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [BGW.LocallyFinite.bienaymeLaw_sizeEvent_ne_zero_iff]
  let t : PlaneTree := .node (List.replicate (n - 1) .leaf)
  refine ⟨t, ?_, ?_⟩
  · simp only [t, PlaneTree.size_node, List.map_replicate, List.sum_replicate,
      PlaneTree.leaf, List.map_nil, List.sum_nil, add_zero, nsmul_eq_mul, mul_one]
    exact Nat.add_sub_cancel' (by omega)
  · simp only [t, PlaneTree.weight_node, List.length_replicate, List.map_replicate,
      List.prod_replicate, PlaneTree.weight_leaf]
    exact mul_ne_zero hμkm (pow_ne_zero _ hμ0m)

private def listPath (n : ℕ) (x : List ℤ) : Path n := fun i => x[i.val]?.getD 0

open BGW.LocallyFinite in
private theorem exact_path_law_data (hμ : HμLoc μ L) (n : ℕ) :
    (treeExact μ n).map (treePath n) = (excursionLaw (stepLaw μ) n).map (walkPathFin n) ∧
      (bienaymeLaw μ.toMeasure) (sizeEvent n) = (walkLaw (stepLaw μ)) {ω | ζ ω = n} := by
  let S : Set (List ℤ) := {w | w.length = n + 1}
  let F : List ℤ → Path n := listPath n
  let T := treeWord ∘ BGW.Looptrees.finiteTreeOrLeaf
  let E : Set Increments := {ω | ζ ω = n}
  let P := bienaymeLaw μ.toMeasure
  let Q := walkLaw (stepLaw μ)
  have hS : MeasurableSet S := (Set.to_countable _).measurableSet
  have hF : Measurable F := measurable_of_countable _
  have hT : Measurable T := (measurable_of_countable _).comp
    BGW.Looptrees.measurable_finiteTreeOrLeaf
  have hE : MeasurableSet E := measurable_walkHitting (measurableSet_singleton _)
  have hW : Measurable (walkPathFin n) :=
    Measurable.of_eval fun i => measurable_walkPath i
  have hTree (t : PlaneTree) (ht : t.size = n) : F (treeWord t) = treePath n t := by
    funext i
    have hi : i.val < (treeWord t).length := by simpa [treeWord, ht] using i.isLt
    change (treeWord t)[i.val]?.getD 0 = _
    rw [List.getElem?_eq_getElem hi]
    simp only [treeWord, List.getElem_ofFn, Option.getD_some, treePath]
  have hWalk (ω : Increments) (hω : ζ ω = n) :
      F (stoppedWord ω) = walkPathFin n ω := by
    funext i
    have hi : i.val < (stoppedWord ω).length := by simpa [stoppedWord, hω] using i.isLt
    change (stoppedWord ω)[i.val]?.getD 0 = _
    rw [List.getElem?_eq_getElem hi]
    simp only [stoppedWord, List.getElem_ofFn, Option.getD_some, walkPathFin]
  obtain ⟨h0, hb⟩ := branching_of_local hμ
  have hprop := proposition8_stopped_walk_proof hμ.critical h0 hb
  rw [treeLaw, Measure.map_map (measurable_of_countable _)
    BGW.Looptrees.measurable_finiteTreeOrLeaf] at hprop
  change P.map T = Q.map stoppedWord at hprop
  have hm : offspringMean μ.toMeasure ≤ 1 := by
    rw [offspringMean_toMeasure, hμ.critical]
  have hne : μ 1 ≠ 1 := by
    intro h
    rw [h] at hb
    exact (not_lt_of_ge le_add_self) hb
  have hfin : ∀ᵐ t ∂P, FiniteVertices t :=
    ae_finiteVertices_bienaymeLaw μ.toMeasure hm (by
      rwa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)])
  have hw : T ⁻¹' S =ᵐ[P] sizeEvent n := by
    filter_upwards [hfin] with t ht
    obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff t).mpr ht
    simp [T, S, treeWord, BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite,
      toLocallyFinite_mem_sizeEvent_iff]
  have he : stoppedWord ⁻¹' S =ᵐ[Q] E := by
    filter_upwards [ae_walkHitting_lt_top_iid_stepLaw μ hm hne] with ω hω
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hω.ne
    simp [S, E, stoppedWord, ← hk]
  have hbase := congrArg (fun m : Measure (List ℤ) => m S) hprop
  rw [Measure.map_apply hT hS, Measure.map_apply measurable_stoppedWord_proof hS,
    measure_congr hw, measure_congr he] at hbase
  refine ⟨?_, hbase⟩
  ext A hA
  change ((sizeConditionedPlaneTreeLaw μ.toMeasure n).map (treePath n)) A = _
  rw [sizeConditionedPlaneTreeLaw_eq_map, Measure.map_map (measurable_of_countable _)
    BGW.Looptrees.measurable_finiteTreeOrLeaf, Measure.map_apply ((measurable_of_countable _).comp
      BGW.Looptrees.measurable_finiteTreeOrLeaf) hA, excursionLaw, Measure.map_apply hW hA]
  change P[|(sizeEvent n)] ((treePath n ∘ BGW.Looptrees.finiteTreeOrLeaf) ⁻¹' A) =
    Q[|E] (walkPathFin n ⁻¹' A)
  rw [cond_apply (measurableSet_sizeEvent n), cond_apply hE, hbase]
  congr 1
  have hsub := congrArg (fun m : Measure (List ℤ) => m (F ⁻¹' A ∩ S)) hprop
  rw [Measure.map_apply hT ((hA.preimage hF).inter hS),
    Measure.map_apply measurable_stoppedWord_proof ((hA.preimage hF).inter hS)] at hsub
  convert hsub using 1
  · apply measure_congr
    filter_upwards [hw] with t ht
    simp only [mem_inter_iff, mem_preimage] at ht ⊢
    rw [← ht]
    by_cases h : T t ∈ S
    · have hsize := Eq.mp ht h
      obtain ⟨s, rfl⟩ := (exists_toLocallyFinite_iff t).mpr hsize.1
      simp [T, Function.comp_apply, BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite,
        hTree s ((toLocallyFinite_mem_sizeEvent_iff s n).mp hsize), and_comm]
    · simp [h]
  · apply measure_congr
    filter_upwards [he] with ω hω
    simp only [mem_inter_iff, mem_preimage] at hω ⊢
    rw [← hω]
    by_cases h : stoppedWord ω ∈ S
    · simp [h, hWalk ω (Eq.mp hω h)]
    · simp [h]

private theorem exact_path_law (hμ : HμLoc μ L) (n : ℕ) :
    (treeExact μ n).map (treePath n) =
      (excursionLaw (stepLaw μ) n).map (walkPathFin n) :=
  (exact_path_law_data hμ n).1

private theorem walkHitting_size_mass (hμ : HμLoc μ L) (n : ℕ) :
    (BGW.LocallyFinite.bienaymeLaw μ.toMeasure) (BGW.LocallyFinite.sizeEvent n) =
      (walkLaw (stepLaw μ)) {ω | ζ ω = n} :=
  (exact_path_law_data hμ n).2

private noncomputable def forcedPathLaw (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) :
    ProbabilityMeasure (Path n) :=
  ⟨(walkLaw ν).map (fun ω => walkPathFin n (zIncrements n ω)), inferInstance⟩

private theorem forcedPathLaw_coe (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) :
    (forcedPathLaw ν n).toMeasure =
      (walkLaw ν).map (fun ω => walkPathFin n (zIncrements n ω)) := rfl

private noncomputable def excursionPathLaw (_hμ : HμLoc μ L) (n : ℕ) :
    ProbabilityMeasure (Path n) :=
  if h : (walkLaw (stepLaw μ)) {ω | ζ ω = n} = 0 then forcedPathLaw (stepLaw μ) n
  else ⟨(excursionLaw (stepLaw μ) n).map (walkPathFin n), by
    let _ : IsProbabilityMeasure (excursionLaw (stepLaw μ) n) := cond_isProbabilityMeasure h
    infer_instance⟩

private theorem excursionPathLaw_coe (hμ : HμLoc μ L) {n : ℕ}
    (hn : (walkLaw (stepLaw μ)) {ω | ζ ω = n} ≠ 0) :
    (excursionPathLaw hμ n).toMeasure = (excursionLaw (stepLaw μ) n).map (walkPathFin n) := by
  simp [excursionPathLaw, hn]

private theorem excursion_tv (hμ : HμLoc μ L) :
    Tendsto (fun n => tvDist (excursionPathLaw hμ n).toMeasure
      (forcedPathLaw (stepLaw μ) n).toMeasure) atTop (𝓝 0) := by
  apply (theorem21_excursion_tv_proof (hxLoc_of_offspring hμ)).congr'
  filter_upwards [eventually_sizeEvent_ne_zero hμ] with n hn
  have hn' : (walkLaw (stepLaw μ)) {ω | ζ ω = n} ≠ 0 := by
    rw [← walkHitting_size_mass hμ n]
    exact hn
  rw [excursionPathLaw_coe hμ hn', forcedPathLaw_coe]
  rfl

private theorem weakly_transfer_tv {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    [TopologicalSpace.SeparableSpace E] (P Q : ∀ n, ProbabilityMeasure (Ω n))
    (F : ∀ n, Ω n → E) (hF : ∀ n, Measurable (F n)) (R : ProbabilityMeasure E)
    (hTV : Tendsto (fun n => tvDist (P n).toMeasure (Q n).toMeasure) atTop (𝓝 0))
    (hQ : Weakly (fun n => (Q n).toMeasure.map (F n)) R.toMeasure) :
    Weakly (fun n => (P n).toMeasure.map (F n)) R.toMeasure := by
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := E)
  let p n := (P n).map (F n)
  let q n := (Q n).map (F n)
  have hq : Tendsto q atTop (𝓝 R) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hQ
  have heq : Tendsto (fun n => e (q n)) atTop (𝓝 (e R)) :=
    e.continuous.continuousAt.tendsto.comp hq
  have hdist : Tendsto (fun n => dist (e (p n)) (e (q n))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hTV
    exact levyProkhorovDist_map_le_tvDist _ _ (hF n)
  have he : Tendsto (fun n => e (p n)) atTop (𝓝 (e R)) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ => dist_nonneg)
      (fun n => dist_triangle (e (p n)) (e (q n)) (e R))
      (by simpa only [add_zero] using hdist.add (tendsto_iff_dist_tendsto_zero.mp heq))
  have hp : Tendsto p atTop (𝓝 R) := by
    simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
      e.symm.continuous.continuousAt.tendsto.comp he
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hp

-- Scalar Slutsky multiplication for deterministic factors tending to one.
private theorem tendsto_map_mul_of_tendsto {μ : ℕ → ProbabilityMeasure ℝ}
    {P : ProbabilityMeasure ℝ} {c : ℕ → ℝ} {a : ℝ}
    (hμ : Tendsto μ atTop (𝓝 P)) (hc : Tendsto c atTop (𝓝 a)) :
    Tendsto (fun n => (μ n).map (fun y => y * c n)) atTop
      (𝓝 (P.map (fun y => y * a))) := by
  have hμid : Tendsto (fun n => (μ n).map (fun y : ℝ => y)) atTop (𝓝 P) := by
    apply hμ.congr'
    exact Filter.Eventually.of_forall fun n => by
      symm
      apply Subtype.ext
      change Measure.map (fun y : ℝ => y) (μ n : Measure ℝ) = (μ n : Measure ℝ)
      rw [Measure.map_id']
  have hpair := BGW.Probability.tendsto_map_prodMk_of_tendsto_of_error μ
    (X := fun _ y => y) (Y := fun n _ => c n)
    (fun _ => measurable_id) (fun _ => measurable_const) hμid (by
      intro ε hε
      have hevent : ∀ᶠ n in atTop, dist (c n) a < ε := (Metric.tendsto_nhds.1 hc) ε hε
      have hzero : ∀ᶠ n in atTop,
          (μ n : Measure ℝ).real {y | ε < dist (c n) a} = 0 := by
        filter_upwards [hevent] with n hn
        have hset : {y : ℝ | ε < dist (c n) a} = ∅ := by
          ext y
          simp [not_lt_of_ge hn.le]
        simp [hset]
      exact tendsto_const_nhds.congr' (hzero.mono fun _ hn => hn.symm))
  have hmul : Continuous (fun p : ℝ × ℝ => p.1 * p.2) := by fun_prop
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun n => (μ n).map (fun y => (y, c n))) (P.map (fun y => (y, a))) hpair hmul
  have hseq (n : ℕ) :
      ((μ n).map (fun y => (y, c n))).map (fun p : ℝ × ℝ => p.1 * p.2) =
        (μ n).map (fun y => y * c n) := by
    apply Subtype.ext
    change Measure.map (fun p : ℝ × ℝ => p.1 * p.2)
        (Measure.map (fun y : ℝ => (y, c n)) (μ n : Measure ℝ)) =
      Measure.map (fun y : ℝ => y * c n) (μ n : Measure ℝ)
    rw [Measure.map_map hmul.measurable (by fun_prop)]
    rfl
  have hlim : (P.map (fun y => (y, a))).map (fun p : ℝ × ℝ => p.1 * p.2) =
      P.map (fun y => y * a) := by
    apply Subtype.ext
    change Measure.map (fun p : ℝ × ℝ => p.1 * p.2)
        (Measure.map (fun y : ℝ => (y, a)) (P : Measure ℝ)) =
      Measure.map (fun y : ℝ => y * a) (P : Measure ℝ)
    rw [Measure.map_map hmul.measurable (by fun_prop)]
    rfl
  simpa only [hseq, hlim] using hmap

theorem weakly_mul_one {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → ProbabilityMeasure Ω) (X : ℕ → Ω → ℝ) (c : ℕ → ℝ)
    (Q : ProbabilityMeasure ℝ) (hX : ∀ n, Measurable (X n))
    (h : Weakly (fun n => (P n).toMeasure.map (X n)) Q.toMeasure)
    (hc : Tendsto c atTop (𝓝 1)) :
    Weakly (fun n => (P n).toMeasure.map (fun ω => X n ω * c n)) Q.toMeasure := by
  have hlim : Tendsto (fun n => (P n).map (X n)) atTop (𝓝 Q) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr h
  have hm := tendsto_map_mul_of_tendsto hlim hc
  have hQid : (Q.map (fun y : ℝ => y * (1 : ℝ))) = Q := by
    apply Subtype.ext
    change Measure.map (fun y : ℝ => y * (1 : ℝ)) (Q : Measure ℝ) = (Q : Measure ℝ)
    rw [show (fun y : ℝ => y * (1 : ℝ)) = (fun y => y) by funext y; simp, Measure.map_id']
  rw [hQid] at hm
  have hw : Weakly
      (fun n => (((P n).map (X n)).map (fun y => y * c n)).toMeasure) Q.toMeasure :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hm
  intro f
  apply (hw f).congr'
  filter_upwards with n
  congr 1
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (by fun_prop) (hX n)]
  rfl

-- Adapted from the finite record-count measurability proof in NongenericHeightAuxRenewal.
theorem measurable_H (n : ℕ) : Measurable (H n) := by
  classical
  let E (k : ℕ) : Set Increments := {ω | weakRecord ω (k + 1)}
  have hE (k : ℕ) : MeasurableSet (E k) := by
    have he : E k = ⋂ (i : ℕ) (_ : i ≤ k + 1), {ω | W ω i ≤ W ω (k + 1)} := by
      ext ω
      simp [E, weakRecord]
    rw [he]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_walkPath _) (measurable_walkPath _)
  have he (ω : Increments) : recordCount ω n = ∑ i ∈ Finset.range n,
      (E i).indicator (fun _ => (1 : ℕ)) ω := by
    simp only [recordCount, Finset.card_filter, Set.indicator_apply, E, Set.mem_ofPred_eq]
  unfold H
  simp_rw [he]
  exact (Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (hE i)).add_const 1

private theorem cauchyLambda_slow (hν : HX ν L) : Slow (cauchyLambda ν) := by
  let a := canonicalA ν
  have hs := CauchyFunctionalLimit.indexOneStepLaw hν
  have ha : IsNorming ν a := tendsto_mul_tail_tailQuantile ν hs
  exact ⟨fun x _ => cauchyLambda_pos ν x, (monotone_cauchyLambda ν).measurable,
    slowlyVarying_cauchyLambda hs hν.centered hν.slow.pos hν.slow.measurable
      hν.slow.variation hν.tail ha⟩

theorem cauchyLambda_top (hν : HX ν L) :
    Tendsto (cauchyLambda ν) atTop atTop :=
  tendsto_cauchyLambda_atTop (CauchyFunctionalLimit.indexOneStepLaw hν) hν.centered

theorem cauchyLambda_tail (hν : HX ν L) :
    Tendsto (fun n : ℕ => weakLadderTail ν n * cauchyLambda ν n) atTop (𝓝 1) := by
  let a := canonicalA ν
  have hs := CauchyFunctionalLimit.indexOneStepLaw hν
  have ha : IsNorming ν a := tendsto_mul_tail_tailQuantile ν hs
  exact cauchy_firstLadder_tail_asymp hs hν.centered hν.slow.pos hν.slow.measurable
    hν.slow.variation hν.tail ha

private theorem cauchyLambda_pred_ratio (hν : HX ν L) :
    Tendsto (fun n : ℕ => cauchyLambda ν ((n - 1 : ℕ) : ℝ) / cauchyLambda ν n) atTop (𝓝 1) := by
  let htop := tendsto_natCast_atTop_atTop (R := ℝ)
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp htop
  have hr : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    rw [sub_zero] at hlim
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
  have hsv := (cauchyLambda_slow hν).variation
  have h := BGW.StableTrees.Attraction.TailTransfer.slow_ratio_tendsto
    (cauchyLambda_slow hν).measurable (fun x hx => (cauchyLambda_slow hν).pos x hx |>.le)
    hsv one_pos htop hr
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  congr 2
  rw [Nat.cast_sub (by omega : 1 ≤ n)]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

@[expose] noncomputable def walkPMF (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    ProbabilityMeasure Increments :=
  ⟨walkLaw ν, inferInstance⟩

private theorem weakly_pred_records (hμ : HμLoc μ L) :
    Weakly (fun n => (walkLaw (stepLaw μ)).map
      (fun ω => (H (n - 1) ω : ℝ) / cauchyLambda (stepLaw μ) (n - 1))) expOne := by
  let P : ℕ → ProbabilityMeasure Increments := fun _ => walkPMF (stepLaw μ)
  let Q : ProbabilityMeasure ℝ := ⟨expOne, isProbabilityMeasure_expMeasure one_pos⟩
  let Λ := cauchyLambda (stepLaw μ)
  let p := weakLadderTail (stepLaw μ)
  let X (n : ℕ) (ω : Increments) := p (n - 1) * (H (n - 1) ω : ℝ)
  let c (n : ℕ) := (p (n - 1) * Λ (n - 1))⁻¹
  have hX (n : ℕ) : Measurable (X n) := measurable_const.mul
    ((measurable_of_countable fun k : ℕ => (k : ℝ)).comp (measurable_H (n - 1)))
  have hbase : Weakly (fun n => (P n).toMeasure.map (X n)) Q.toMeasure := by
    intro f
    exact (proposition16_ladder_count_proof (hx_of_offspringLoc hμ) f).comp
      (tendsto_sub_atTop_nat 1)
  have ht := (cauchyLambda_tail (hx_of_offspringLoc hμ)).comp (tendsto_sub_atTop_nat 1)
  have ht' : Tendsto (fun n : ℕ => p (n - 1) * Λ (n - 1)) atTop (𝓝 1) := by
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    dsimp [Λ, p, Function.comp_def]
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  have hc : Tendsto c atTop (𝓝 1) := by
    dsimp [c]
    simpa only [inv_one] using ht'.inv₀ one_ne_zero
  have hout := weakly_mul_one P X c Q hX hbase hc
  change Weakly (fun n => (walkLaw (stepLaw μ)).map
    (fun ω => X n ω * c n)) Q.toMeasure at hout
  intro f
  apply (hout f).congr'
  have hp : ∀ᶠ n : ℕ in atTop, 0 < p (n - 1) := by
    filter_upwards [ht'.eventually_const_lt (show (0 : ℝ) < 1 by norm_num)] with n hn
    exact pos_of_mul_pos_left hn (cauchyLambda_pos (stepLaw μ) _).le
  filter_upwards [hp] with n hn
  congr 1
  apply Measure.map_congr
  filter_upwards with ω
  dsimp [X, c, Λ, p]
  field_simp [hn.ne', (cauchyLambda_pos (stepLaw μ) _).ne']
  exact mul_div_cancel_left₀ _ hn.ne'

private def reversePrefix (m : ℕ) (ω : Increments) : Increments :=
  fun i => if i < m then ω (m - 1 - i) else ω i

private theorem measurable_reversePrefix (m : ℕ) : Measurable (reversePrefix m) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i < m
  · simpa [reversePrefix, hi] using measurable_pi_apply (m - 1 - i)
  · simpa [reversePrefix, hi] using measurable_pi_apply i

private theorem map_reversePrefix (ν : Measure ℤ) [IsProbabilityMeasure ν] (m : ℕ) :
    (walkLaw ν).map (reversePrefix m) = walkLaw ν := by
  have hrev : Function.Injective (fun i : ℕ => if i < m then m - 1 - i else i) := by
    intro i k hik
    dsimp at hik
    split_ifs at hik <;> omega
  have hm := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ν)
    (f := fun i : ℕ => if i < m then m - 1 - i else i) hrev
  change (Measure.infinitePi fun _ : ℕ => ν).map
    (fun ω i => if i < m then ω (m - 1 - i) else ω i) =
      Measure.infinitePi fun _ : ℕ => ν
  rw [show (fun (ω : Increments) (i : ℕ) => if i < m then ω (m - 1 - i) else ω i) =
    (fun ω i => ω (if i < m then m - 1 - i else i)) by
      funext ω i
      split_ifs <;> rfl]
  exact hm

private theorem reversePrefix_apply_of_lt {m i : ℕ} (ω : Increments) (hi : i < m) :
    reversePrefix m ω i = reverseIncrements m ω i := by
  simp [reversePrefix, reverseIncrements, hi]

private theorem weakly_reversed_pred_records (hμ : HμLoc μ L) :
    Weakly (fun n => (walkLaw (stepLaw μ)).map (fun ω =>
      (H (n - 1) (reverseIncrements (n - 1) ω) : ℝ) /
        cauchyLambda (stepLaw μ) (n - 1))) expOne := by
  have hnorm := weakly_pred_records hμ
  have hpoint (n : ℕ) :
      (walkLaw (stepLaw μ)).map (fun ω => (H (n - 1) ω : ℝ) /
        cauchyLambda (stepLaw μ) (n - 1)) =
      (walkLaw (stepLaw μ)).map (fun ω => (H (n - 1) (reverseIncrements (n - 1) ω) : ℝ) /
        cauchyLambda (stepLaw μ) (n - 1)) := by
    let m := n - 1
    let Λn := cauchyLambda (stepLaw μ) (n - 1)
    let f : Increments → ℝ := fun ω => (H m ω : ℝ) / Λn
    have hf : Measurable f :=
      ((measurable_of_countable fun k : ℕ => (k : ℝ)).comp (measurable_H m)).div_const _
    have hrec (ω : Increments) : H m (reversePrefix m ω) = H m (reverseIncrements m ω) := by
      unfold H
      rw [BGW.LocallyFinite.NongenericHeight.recordCount_congr_prefix (N := m) (fun i hi =>
        (reversePrefix_apply_of_lt ω hi).symm)]
    calc
      _ = ((walkLaw (stepLaw μ)).map (reversePrefix m)).map f := by
        rw [map_reversePrefix]
      _ = (walkLaw (stepLaw μ)).map (f ∘ reversePrefix m) :=
        Measure.map_map hf (measurable_reversePrefix m)
      _ = _ := by
        apply Measure.map_congr
        filter_upwards with ω
        dsimp [f, m, Λn]
        rw [hrec]
  intro f
  apply (hnorm f).congr'
  filter_upwards with n
  rw [hpoint n]

private theorem measurable_reverseIncrements (m : ℕ) :
    Measurable (reverseIncrements m) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i < m
  · simpa [reverseIncrements, hi] using measurable_pi_apply (m - 1 - i)
  · simp [reverseIncrements, hi]

private theorem measurableSet_uniqueForcedJump (n : ℕ) :
    MeasurableSet (uniqueForcedJump n) := by
  have he : uniqueForcedJump n =
      ⋂ i : Fin (n - 1), {ω | ω i < -1 - W ω (n - 1)} := by
    ext ω
    simp [uniqueForcedJump, Fin.forall_iff]
  rw [he]
  exact MeasurableSet.iInter fun i =>
    measurableSet_lt (measurable_pi_apply i.val) (measurable_const.sub (measurable_walkPath _))

private theorem weakly_of_event_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (F G : ℕ → Ω → ℝ) (E : ℕ → Set Ω)
    (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n))
    (hE : ∀ n, MeasurableSet (E n)) (R : ProbabilityMeasure ℝ)
    (hEq : ∀ n, ∀ ω ∈ E n, F n ω = G n ω)
    (hprob : Tendsto (fun n => (P : Measure Ω).real (E n)) atTop (𝓝 1))
    (hGlim : Weakly (fun n => (P : Measure Ω).map (G n)) R.toMeasure) :
    Weakly (fun n => (P : Measure Ω).map (F n)) R.toMeasure := by
  have hbad : Tendsto (fun n => (P : Measure Ω).real (E n)ᶜ) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hprob
    rw [sub_self] at h
    apply h.congr'
    exact Eventually.of_forall fun n => by
      change 1 - (P : Measure Ω).real (E n) = (P : Measure Ω).real (E n)ᶜ
      rw [measureReal_compl (hE n), probReal_univ]
  have hset (n : ℕ) (A : Set ℝ) (hA : MeasurableSet A) :
      |((P : Measure Ω).map (F n)).real A - ((P : Measure Ω).map (G n)).real A| ≤
        (P : Measure Ω).real (E n)ᶜ := by
    let A' := F n ⁻¹' A
    let B' := G n ⁻¹' A
    have hgood : (P : Measure Ω).real (A' ∩ E n) = (P : Measure Ω).real (B' ∩ E n) := by
      congr 1
      ext ω
      by_cases hω : ω ∈ E n
      · simp [A', B', hω, hEq n ω hω]
      · simp [hω]
    have hbadA : (P : Measure Ω).real (A' \ E n) ≤ (P : Measure Ω).real (E n)ᶜ :=
      measureReal_mono (fun _ h => h.2) (measure_ne_top _ _)
    have hbadB : (P : Measure Ω).real (B' \ E n) ≤ (P : Measure Ω).real (E n)ᶜ :=
      measureReal_mono (fun _ h => h.2) (measure_ne_top _ _)
    have hsA := measureReal_inter_add_sdiff (μ := (P : Measure Ω)) (s := A') (hE n)
    have hsB := measureReal_inter_add_sdiff (μ := (P : Measure Ω)) (s := B') (hE n)
    rw [map_measureReal_apply (hF n) hA, map_measureReal_apply (hG n) hA,
      ← hsA, ← hsB, hgood, abs_le]
    constructor <;> linarith [show 0 ≤ (P : Measure Ω).real (A' \ E n) from measureReal_nonneg,
      show 0 ≤ (P : Measure Ω).real (B' \ E n) from measureReal_nonneg]
  have hTVmap : Tendsto (fun n => tvDist ((P : Measure Ω).map (F n))
      ((P : Measure Ω).map (G n))) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => tvDist_nonneg) (fun n => ?_) (by simpa using hbad.const_mul 2)
    exact BGW.Probability.TotalVariation.tvDist_le_of_forall_set_prob _ _ _ (hset n)
  let PF : ℕ → ProbabilityMeasure ℝ := fun n => P.map (F n)
  let PG : ℕ → ProbabilityMeasure ℝ := fun n => P.map (G n)
  have hG' : Weakly (fun n => (PG n).toMeasure.map (fun x : ℝ => x)) R.toMeasure := by
    intro f
    simpa only [PG, ProbabilityMeasure.toMeasure_map, Measure.map_id'] using hGlim f
  have hres := weakly_transfer_tv PF PG (fun (_ : ℕ) (x : ℝ) => x) (fun _ => measurable_id)
    R hTVmap hG'
  intro f
  apply (hres f).congr'
  filter_upwards with n
  simp only [PF, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_id']


@[expose] noncomputable def expOnePMF : ProbabilityMeasure ℝ :=
  ⟨expOne, isProbabilityMeasure_expMeasure one_pos⟩

private theorem pathPos_walk {n i : ℕ} (ω : Increments) (hi : i ≤ n) :
    pathPos (walkPathFin n ω) i = W ω i := by
  simp [pathPos, walkPathFin, show i < n + 1 by omega]

private theorem pathPos_tree {t : PlaneTree} {i : ℕ} (hi : i ≤ t.size) :
    pathPos (treePath t.size t) i = t.lukasiewicz i := by
  simp [pathPos, treePath, show i < t.size + 1 by omega]

private theorem ustar_lt_size (t : PlaneTree) : Ustar t < t.size := by
  rw [ustar_eq_firstMaxIndex]
  have hmem : t.maxDegree ∈ t.degrees := listMaxDegree_mem (by
    cases t with | node ts => simp [PlaneTree.degrees_node])
  simpa only [PlaneTree.length_degrees] using List.idxOf_lt_length_of_mem hmem

theorem pathHeight_tree (t : PlaneTree) :
    pathHeight t.size (treePath t.size t) = Hstar t := by
  have hlookup : t.vertices[Ustar t]? = some t.maxDegreeVertex := by
    rw [ustar_eq_firstMaxIndex]
    exact t.maxDegreeVertex_eq_getElem?_idxOf
  have hdepth := PlaneTree.length_eq_card_recordMin_of_getElem?_vertices hlookup
  unfold pathHeight
  rw [pathU_tree]
  change ((Finset.range (Ustar t)).filter fun j => ∀ k, j ≤ k → k ≤ Ustar t →
    pathPos (treePath t.size t) j ≤ pathPos (treePath t.size t) k).card = _
  change _ = t.maxDegreeVertex.length
  rw [hdepth]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  apply and_congr_right
  intro hj
  apply forall_congr'
  intro k
  apply imp_congr_right
  intro hjk
  apply imp_congr_right
  intro hk
  rw [pathPos_tree (hj.le.trans (ustar_lt_size t).le),
    pathPos_tree (hk.trans (ustar_lt_size t).le)]

private theorem pathU_le (n : ℕ) (ω : Increments) : pathU n (walkPathFin n ω) ≤ n := by
  rw [pathU_walk]
  unfold firstMaxJump_aux
  by_cases h : {j | j < n ∧ ∀ i < n, ω i ≤ ω j}.Nonempty
  · obtain ⟨j, hj⟩ := h
    exact (Nat.sInf_le hj).trans hj.1.le
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    simp

theorem pathHeight_walk (n : ℕ) (ω : Increments) :
    pathHeight n (walkPathFin n ω) = ((Finset.range (firstMaxJump_aux n ω)).filter
      fun j => ∀ k, j ≤ k → k ≤ firstMaxJump_aux n ω → W ω j ≤ W ω k).card := by
  unfold pathHeight
  rw [pathU_walk]
  have hu : firstMaxJump_aux n ω ≤ n := by
    rw [← pathU_walk n ω]
    exact pathU_le n ω
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  apply and_congr_right
  intro hj
  apply forall_congr'
  intro k
  apply imp_congr_right
  intro hjk
  apply imp_congr_right
  intro hk
  have hk' : k ≤ n := hk.trans hu
  have hj' : j ≤ n := hjk.trans hk'
  rw [pathPos_walk ω hj', pathPos_walk ω hk']

private theorem pathU_z (n : ℕ) (ω : Increments) :
    pathU n (walkPathFin n (zIncrements n ω)) = Vz n ω := by
  rw [pathU_walk]
  rfl

private theorem pathHeight_z_eq_recordCount (hν : HXLoc ν L) {n : ℕ} (hn : 0 < n)
    {ω : Increments} (hE : ω ∈ uniqueForcedJump n) :
    pathHeight n (walkPathFin n (zIncrements n ω)) =
      recordCount (reverseIncrements (n - 1) ω) (n - 1) := by
  classical
  obtain ⟨hV, hrev⟩ := corollary22_reversed_prefix_proof
    hν hn hE
  let v := Vz n ω
  let rev := reverseIncrements (n - 1) ω
  have hv : v ≤ n - 1 := by
    change Vz n ω ≤ n - 1
    rw [hV]
    exact (lastWeakLadder_mem (n - 1) rev).1
  have hrev' (i : ℕ) (hi : i ≤ v) :
      Z n ω v - Z n ω (v - i) = walkPath rev i := hrev i hi
  have hlast : isWeakLadderTime (n - 1) v rev := by
    exact lastWeakLadder_eq_iff.mp hV.symm
  rw [pathHeight_walk]
  change ((Finset.range v).filter fun j => ∀ k, j ≤ k → k ≤ v →
    W (zIncrements n ω) j ≤ W (zIncrements n ω) k).card = _
  let S := (Finset.range v).filter fun j => ∀ k, j ≤ k → k ≤ v →
    W (zIncrements n ω) j ≤ W (zIncrements n ω) k
  let R := (Finset.range v).filter fun i => weakRecord rev (i + 1)
  have hR : R.card = recordCount rev (n - 1) := by
    congr 1
    unfold R
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, hr⟩
      exact ⟨hi.trans_le hv, hr⟩
    · rintro ⟨hi, hr⟩
      refine ⟨lt_of_not_ge fun hvi => ?_, hr⟩
      have hlt := hlast.2.2 (i + 1) (by omega) (by omega)
      have hle := hr v (by omega)
      change W rev v ≤ W rev (i + 1) at hle
      change W rev (i + 1) < W rev v at hlt
      omega
  change S.card = recordCount rev (n - 1)
  rw [← hR]
  apply Finset.card_bij (fun j _ => v - j - 1)
  · intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨hjv, hmin⟩ := hj
    simp only [R, Finset.mem_filter, Finset.mem_range]
    have hfj : v - (v - j - 1 + 1) = j := by omega
    have hfj' : v - j - 1 + 1 = v - j := by omega
    refine ⟨by omega, ?_⟩
    intro k hk
    rw [← hrev' k (by omega), ← hrev' (v - j - 1 + 1) (by omega), hfj]
    have hh := hmin (v - k) (by omega) (by omega)
    change Z n ω j ≤ Z n ω (v - k) at hh
    change Z n ω v - Z n ω (v - k) ≤ Z n ω v - Z n ω j
    omega
  · intro j hj k hk heq
    simp only [S, Finset.mem_filter, Finset.mem_range] at hj hk
    omega
  · intro i hi
    simp only [R, Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hiv, hrecord⟩ := hi
    let j := v - i - 1
    have hjv : j < v := by dsimp [j]; omega
    have hji : v - j = i + 1 := by dsimp [j]; omega
    refine ⟨j, ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨hjv, ?_⟩
      intro k hjk hkv
      have hq : v - k ≤ i + 1 := by omega
      have hh := hrecord (v - k) hq
      rw [← hrev' (v - k) (by omega), ← hrev' (i + 1) (by omega)] at hh
      have hvij : v - (i + 1) = j := by omega
      rw [Nat.sub_sub_self hkv, hvij] at hh
      change Z n ω v - Z n ω k ≤ Z n ω v - Z n ω j at hh
      change Z n ω j ≤ Z n ω k
      omega
    · dsimp [j]
      omega

private theorem weakly_forced_pred (hμ : HμLoc μ L) :
    Weakly (fun n => (walkLaw (stepLaw μ)).map (fun ω =>
      ((pathHeight n (walkPathFin n (zIncrements n ω)) : ℝ) + 1) /
        cauchyLambda (stepLaw μ) (n - 1))) expOne := by
  let P := walkPMF (stepLaw μ)
  let F : ∀ n, Increments → ℝ := fun n ω =>
    ((pathHeight n (walkPathFin n (zIncrements n ω)) : ℝ) + 1) /
      cauchyLambda (stepLaw μ) (n - 1)
  let G : ∀ n, Increments → ℝ := fun n ω =>
    (H (n - 1) (reverseIncrements (n - 1) ω) : ℝ) /
      cauchyLambda (stepLaw μ) (n - 1)
  have hF (n : ℕ) : Measurable (F n) := by
    have hz : Measurable (fun ω => walkPathFin n (zIncrements n ω)) :=
      Measurable.of_eval fun i => (measurable_walkPath i).comp (Measurability.measurable_zIncrements n)
    exact ((measurable_of_countable fun p : Path n =>
      (pathHeight n p : ℝ) + 1).comp hz).div_const _
  have hG (n : ℕ) : Measurable (G n) :=
    (((measurable_of_countable fun k : ℕ => (k : ℝ)).comp
      (measurable_H (n - 1))).comp (measurable_reverseIncrements (n - 1))).div_const _
  have hEq (n : ℕ) (ω : Increments) (hω : ω ∈ uniqueForcedJump n) : F n ω = G n ω := by
    by_cases hn : n = 0
    · subst n
      dsimp [F, G]
      rw [pathHeight_zero]
      simp [H, recordCount, div_eq_mul_inv]
    · dsimp [F, G]
      rw [pathHeight_z_eq_recordCount (hxLoc_of_offspring hμ) (Nat.pos_of_ne_zero hn) hω]
      simp only [H, Nat.cast_add, Nat.cast_one]
  exact weakly_of_event_eq P F G uniqueForcedJump hF hG measurableSet_uniqueForcedJump
    expOnePMF hEq (corollary22_forced_jump_proof (hxLoc_of_offspring hμ))
    (weakly_reversed_pred_records hμ)

open BGW.LocallyFinite in
private theorem treeExact_ae_size (μ : PMF ℕ) (n : ℕ) :
    ∀ᵐ t ∂treeExact μ n, t.size = n := by
  change ∀ᵐ t ∂sizeConditionedPlaneTreeLaw μ.toMeasure n, t.size = n
  rw [sizeConditionedPlaneTreeLaw_eq_map, ae_map_iff
    BGW.Looptrees.measurable_finiteTreeOrLeaf.aemeasurable (Set.to_countable _).measurableSet]
  have h : ∀ᵐ t ∂(bienaymeLaw μ.toMeasure)[|sizeEvent n], t ∈ sizeEvent n := by
    rw [ae_iff, cond_apply (measurableSet_sizeEvent n)]
    change (bienaymeLaw μ.toMeasure (sizeEvent n))⁻¹ *
      bienaymeLaw μ.toMeasure (sizeEvent n ∩ (sizeEvent n)ᶜ) = 0
    simp
  filter_upwards [h] with t ht
  obtain ⟨s, rfl⟩ := (exists_toLocallyFinite_iff t).mpr ht.1
  simpa [BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite] using
    (toLocallyFinite_mem_sizeEvent_iff s n).mp ht

private theorem weakly_forced_current (hμ : HμLoc μ L) :
    Weakly (fun n => (walkLaw (stepLaw μ)).map (fun ω =>
      ((pathHeight n (walkPathFin n (zIncrements n ω)) : ℝ) + 1) /
        cauchyLambda (stepLaw μ) n)) expOne := by
  let P : ℕ → ProbabilityMeasure Increments := fun _ => walkPMF (stepLaw μ)
  let Q := expOnePMF
  let Λ := cauchyLambda (stepLaw μ)
  let X : ∀ n, Increments → ℝ := fun n ω =>
    ((pathHeight n (walkPathFin n (zIncrements n ω)) : ℝ) + 1) / Λ (n - 1)
  let c : ℕ → ℝ := fun n => Λ (n - 1) / Λ n
  have hX (n : ℕ) : Measurable (X n) := by
    have hz : Measurable (fun ω => walkPathFin n (zIncrements n ω)) :=
      Measurable.of_eval fun i => (measurable_walkPath i).comp (Measurability.measurable_zIncrements n)
    exact ((measurable_of_countable fun p : Path n =>
      (pathHeight n p : ℝ) + 1).comp hz).div_const _
  have hbase : Weakly (fun n => (P n).toMeasure.map (X n)) Q.toMeasure :=
    weakly_forced_pred hμ
  have hc : Tendsto c atTop (𝓝 1) := by
    have hr := cauchyLambda_pred_ratio (hx_of_offspringLoc hμ)
    apply hr.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    dsimp [c, Λ]
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  have hout := weakly_mul_one P X c Q hX hbase hc
  intro f
  apply (hout f).congr'
  filter_upwards with n
  congr 1
  apply Measure.map_congr
  filter_upwards with ω
  dsimp [X, c, Λ]
  field_simp [(cauchyLambda_pos (stepLaw μ) _).ne']

private theorem weakly_forced_height (hμ : HμLoc μ L) :
    Weakly (fun n => (walkLaw (stepLaw μ)).map (fun ω =>
      (pathHeight n (walkPathFin n (zIncrements n ω)) : ℝ) /
        cauchyLambda (stepLaw μ) n)) expOne := by
  let Λ := cauchyLambda (stepLaw μ)
  let F : ∀ n, Increments → ℝ := fun n ω =>
    (pathHeight n (walkPathFin n (zIncrements n ω)) : ℝ) / Λ n
  let G : ∀ n, Increments → ℝ := fun n ω =>
    ((pathHeight n (walkPathFin n (zIncrements n ω)) : ℝ) + 1) / Λ n
  have hz (n : ℕ) : Measurable (fun ω => walkPathFin n (zIncrements n ω)) :=
    Measurable.of_eval fun i => (measurable_walkPath i).comp (Measurability.measurable_zIncrements n)
  have hF (n : ℕ) : Measurable (F n) :=
    ((measurable_of_countable fun p : Path n => (pathHeight n p : ℝ)).comp
      (hz n)).div_const _
  have hG (n : ℕ) : Measurable (G n) :=
    ((measurable_of_countable fun p : Path n => (pathHeight n p : ℝ) + 1).comp
      (hz n)).div_const _
  have hdist (n : ℕ) (ω : Increments) : dist (F n ω) (G n ω) = (Λ n)⁻¹ := by
    have heq : F n ω - G n ω = -(Λ n)⁻¹ := by
      dsimp [F, G]
      field_simp [(cauchyLambda_pos (stepLaw μ) _).ne']
      ring
    rw [Real.dist_eq, heq, abs_neg, abs_of_pos (inv_pos.mpr (cauchyLambda_pos _ _))]
  have hΛtop : Tendsto (fun n : ℕ => Λ n) atTop atTop :=
    (cauchyLambda_top (hx_of_offspringLoc hμ)).comp tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun n : ℕ => (Λ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hΛtop
  let μP : ℕ → ProbabilityMeasure Increments := fun _ => walkPMF (stepLaw μ)
  have herr : ∀ ε > 0, Tendsto (fun n =>
      (μP n : Measure Increments).real {ω | ε < dist (F n ω) (G n ω)}) atTop (𝓝 0) := by
    intro ε hε
    have hevent := hInv.eventually (Iio_mem_nhds hε)
    have hzero : ∀ᶠ n in atTop,
        (μP n : Measure Increments).real {ω | ε < dist (F n ω) (G n ω)} = 0 := by
      filter_upwards [hevent] with n hn
      have hset : {ω | ε < dist (F n ω) (G n ω)} = ∅ := by
        ext ω
        simp [hdist, not_lt_of_ge hn.le]
      simp [hset]
    exact tendsto_const_nhds.congr' (hzero.mono fun _ hn => hn.symm)
  have hcurrent : Weakly (fun n => (μP n : Measure Increments).map (G n)) expOnePMF.toMeasure :=
    weakly_forced_current hμ
  have hlim : Tendsto (fun n => (μP n).map (G n)) atTop (𝓝 expOnePMF) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hcurrent
  have hprob := BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability μP hF hG herr hlim
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hprob

private theorem weakly_tree_height (hμ : HμLoc μ L) :
    Weakly (fun n => (treeExact μ n).map (fun t =>
      (Hstar t : ℝ) / cauchyLambda (stepLaw μ) n)) expOne := by
  let F : ∀ n, Path n → ℝ := fun n p =>
    (pathHeight n p : ℝ) / cauchyLambda (stepLaw μ) n
  have hF (n : ℕ) : Measurable (F n) := measurable_of_countable (F n)
  have hwalk := weakly_forced_height hμ
  have hforced : Weakly (fun n => (forcedPathLaw (stepLaw μ) n).toMeasure.map (F n))
      expOnePMF.toMeasure := by
    intro f
    apply (hwalk f).congr'
    filter_upwards with n
    congr 1
    rw [forcedPathLaw_coe, Measure.map_map (hF n) (by
      apply Measurable.of_eval
      intro i
      exact (measurable_walkPath i).comp (Measurability.measurable_zIncrements n))]
    rfl
  have htrans := weakly_transfer_tv (excursionPathLaw hμ) (forcedPathLaw (stepLaw μ))
    F hF expOnePMF (excursion_tv hμ) hforced
  intro f
  apply (htrans f).congr'
  filter_upwards [eventually_sizeEvent_ne_zero hμ] with n hn
  have hn' : (walkLaw (stepLaw μ)) {ω | ζ ω = n} ≠ 0 := by
    rw [← walkHitting_size_mass hμ n]
    exact hn
  have hlaw : (excursionPathLaw hμ n).toMeasure.map (F n) =
      (treeExact μ n).map (fun t => (Hstar t : ℝ) / cauchyLambda (stepLaw μ) n) := by
    rw [excursionPathLaw_coe hμ hn', ← exact_path_law hμ n,
      Measure.map_map (hF n) (measurable_of_countable (treePath n))]
    apply Measure.map_congr
    filter_upwards [treeExact_ae_size μ n] with t ht
    dsimp [F]
    rw [← ht, pathHeight_tree]
  rw [hlaw]

/-- Theorem 2 (`thm:height-local`). -/
private theorem theorem2_height_proof (hμ : HμLoc μ L) :
    ∃ Λ : ℝ → ℝ, Slow Λ ∧ Tendsto Λ atTop atTop ∧
      Weakly (fun n => (treeExact μ n).map (fun t => (Hstar t : ℝ) / Λ n)) expOne := by
  have hX := hx_of_offspringLoc hμ
  exact ⟨cauchyLambda (stepLaw μ), cauchyLambda_slow hX, cauchyLambda_top hX,
    weakly_tree_height hμ⟩

end Theorem2

open Theorem2

/-- Theorem 2 (`thm:height-local`). -/
theorem theorem2_height_proof (hμ : HμLoc μ L) :
    ∃ Λ : ℝ → ℝ, Slow Λ ∧ Tendsto Λ atTop atTop ∧
      Weakly (fun n => (treeExact μ n).map (fun t => (Hstar t : ℝ) / Λ n)) expOne :=
  Theorem2.theorem2_height_proof hμ

end CriticalCauchyCondensation

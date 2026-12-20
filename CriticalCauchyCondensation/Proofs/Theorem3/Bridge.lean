module

public import CriticalCauchyCondensation.Proofs.Theorem3.Walk
import BGW.StableTrees.IndexOne.ConcentrationAux
import all BGW.Probability.RandomWalk.NegativeDriftPathLimit
import BGW.LocallyFinite.MaximumDeletionTV
import BGW.LocallyFinite.NongenericAttachedIndependenceAuxCyclic
import BGW.StableTrees.Attraction.TailTransfer
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccBridgeListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccBridgeGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccBridgeMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Theorem3

open BGW.LocallyFinite BGW.LocallyFinite.NongenericAttachedIndependence
open BGW.Probability.WordStatistics

private theorem local_increment_mass (μ : PMF ℕ) (n : ℕ) :
    (stepLaw μ).real {(n : ℤ)} = (μ (n + 1)).toReal := by
  rw [Measure.real, stepLaw, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _), ← PMF.toMeasure_apply_singleton μ (n + 1) (measurableSet_singleton _)]
  congr 2
  ext j
  simp only [mem_preimage, mem_singleton_iff]
  omega

private theorem local_increment (hμ : HμLoc μ L) : HXLoc (stepLaw μ) L := by
  refine ⟨Attraction.stepLaw_lt_neg_one μ, Attraction.integrable_stepLaw hμ.critical,
    Attraction.mean_stepLaw hμ.critical, hμ.slow, ?_⟩
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    have h := (tendsto_inv_atTop_zero.comp hn).const_add (1 : ℝ)
    simp only [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp only [Function.comp_apply]
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
  have hL := Attraction.TailTransfer.slow_ratio_tendsto hμ.slow.measurable
    (fun x hx => (hμ.slow.pos x hx).le) hμ.slow.variation one_pos hn hr
  have h := ((hμ.localMass.comp (tendsto_add_atTop_nat 1)).mul hL).div
    (hr.pow 2) (by norm_num)
  simp only [one_mul, one_pow, div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  change _ = (stepLaw μ).real {(n : ℤ)} / (L n / (n : ℝ)^2)
  rw [local_increment_mass]
  dsimp only [Function.comp_apply, Pi.div_apply]
  rw [div_mul_cancel₀ _ hn0.ne']
  push_cast
  field_simp [(hμ.slow.pos _ hn0).ne', (hμ.slow.pos _ hn1).ne']

private theorem tail_increment (h : HXLoc ν L) : HX ν L :=
  ⟨h.skipFree, h.integrable, h.centered, h.slow,
    nonstrictTail_div_local_tendsto_one ν h.slow.pos h.slow.measurable h.slow.variation
      (by simpa only [Asymptotic, Set.ofPred_eq_eq_singleton] using h.localMass)⟩

private def vectorOfDegrees (a : ℕ → ℝ) (ν : Measure ℤ) (n k : ℕ) (ds : List ℕ) :
    ℝ × (Fin k → ℝ) :=
  ((listMaxDegree ds : ℝ) / |b ν a n|,
    fun i => (((ds.mergeSort (· ≥ ·))[i.val + 1]?.getD 0 : ℕ) : ℝ) / a n)

private theorem sort_perm {ds es : List ℕ} (h : ds.Perm es) :
    ds.mergeSort (· ≥ ·) = es.mergeSort (· ≥ ·) := by
  apply List.Perm.eq_of_pairwise (le := (· ≥ ·)) (fun _ _ _ _ h₁ h₂ => le_antisymm h₂ h₁)
  · exact List.pairwise_mergeSort' _ _
  · exact List.pairwise_mergeSort' _ _
  · exact (List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm)

private theorem map_tree_bridge (μ : PMF ℕ) (a : ℕ → ℝ) (n k : ℕ) :
    (treeExact μ n).map (degreeVector a (stepLaw μ) n k) =
      (bridgeCountsLaw μ.toMeasure n).map
        (fun ω => vectorOfDegrees a (stepLaw μ) n k (List.ofFn ω)) := by
  classical
  let F := vectorOfDegrees a (stepLaw μ) n k
  ext A hA
  rw [Measure.map_apply (measurable_of_countable _) hA,
    Measure.map_apply (measurable_of_countable _) hA]
  let Q : List ℕ → Prop := fun ds => F ds ∈ A
  have h := bridge_degree_permutation_event μ.toMeasure (n := n) Q
    (fun ds es hp => by
      have hF : F ds = F es := by simp only [F, vectorOfDegrees, listMaxDegree_perm hp, sort_perm hp]
      exact Iff.of_eq (congrArg (fun z => z ∈ A) hF))
  change (sizeConditionedPlaneTreeLaw μ.toMeasure n) (degreeVector a (stepLaw μ) n k ⁻¹' A) =
    (bridgeCountsLaw μ.toMeasure n) {ω | Q (List.ofFn ω)}
  rw [bridgeCountsLaw, h, sizeConditionedPlaneTreeLaw_eq_map,
    Measure.map_apply measurable_finiteTreeOrLeaf ((measurable_of_countable _) hA)]
  apply measure_congr
  have ha : ∀ᵐ T ∂((bienaymeLaw μ.toMeasure)[|sizeEvent n]), T ∈ sizeEvent n := by
    rw [ae_iff, cond_apply (measurableSet_sizeEvent n)]
    change _ * (bienaymeLaw μ.toMeasure) (sizeEvent n ∩ (sizeEvent n)ᶜ) = 0
    rw [inter_compl_self, measure_empty, mul_zero]
  filter_upwards [ha] with T ht
  obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr ht.1
  simp only [mem_preimage, finiteTreeOrLeaf_toLocallyFinite,
    toLocallyFinite_mem_finiteDegreeEvent_iff, Q]
  rfl

private def residualDegrees (ν : Measure ℤ) (a : ℕ → ℝ) (n k : ℕ)
    (x : Fin (n - 1) → ℤ) : ℝ × (Fin k → ℝ) :=
  ((residualVector ν a n k x).1, fun i => positiveRank (fun j => ((x j : ℝ) + 1) / a n) i)

private theorem sorted_cons_delete {ds : List ℕ} (hds : ds ≠ []) :
    ds.mergeSort (· ≥ ·) = listMaxDegree ds :: (deleteMaxCounts ds).mergeSort (· ≥ ·) := by
  have hp : (listMaxDegree ds :: deleteMaxCounts ds).Perm ds :=
    (List.perm_cons_erase (listMaxDegree_mem hds)).symm
  have hsort := List.mergeSort_perm (deleteMaxCounts ds) (· ≥ ·)
  apply List.Perm.eq_of_pairwise (le := (· ≥ ·)) (fun _ _ _ _ h₁ h₂ => le_antisymm h₂ h₁)
  · exact List.pairwise_mergeSort' _ _
  · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_mergeSort' _ _⟩
    intro x hx
    apply le_listMaxDegree_of_mem
    exact hp.mem_iff.mp (List.mem_cons_of_mem _ (hsort.mem_iff.mp hx))
  · exact (List.mergeSort_perm _ _).trans (hp.symm.trans (hsort.cons _).symm)

private theorem rank_fin_list {m : ℕ} (x : Fin m → ℤ) (ds : List ℕ)
    (hx : List.ofFn x = ds.map (fun d : ℕ => (d : ℤ) - 1)) {A : ℝ} (hA : 0 < A)
    (i : ℕ) :
    positiveRank (fun j => ((x j : ℝ) + 1) / A) i =
      (((ds.mergeSort (· ≥ ·))[i]?.getD 0 : ℕ) : ℝ) / A := by
  let sorted := ds.mergeSort (· ≥ ·)
  have hp : sorted.Perm ds := List.mergeSort_perm _ _
  have hm : m = ds.length := by simpa using congrArg List.length hx
  let e : Fin sorted.length ≃ Fin m :=
    (Equiv.ofBijective hp.idxBij ⟨hp.idxBij_injective,
      hp.idxBij_surjective⟩).trans (finCongr hm.symm)
  have he (j : Fin sorted.length) : ((x (e j) : ℝ) + 1) / A = (sorted[j] : ℝ) / A := by
    have hj : x (e j) = (ds[(hp.idxBij j).val] : ℤ) - 1 := by
      have hlen : (hp.idxBij j).val < (List.ofFn x).length := by
        rw [List.length_ofFn, hm]
        exact (hp.idxBij j).isLt
      have hh := List.getElem_of_eq hx hlen
      change x ⟨(hp.idxBij j).val, by simpa [hm] using (hp.idxBij j).isLt⟩ = _
      simpa only [List.getElem_ofFn, List.getElem_map] using hh
    have helem : ds[(hp.idxBij j).val] = sorted[j] := hp.getElem_idxBij_eq_getElem j
    rw [hj, helem]
    push_cast
    ring
  have hs : sorted.SortedGE := List.sortedGE_iff_pairwise.mpr (List.pairwise_mergeSort' (· ≥ ·) _)
  have hb : BddAbove (range (fun j => ((x j : ℝ) + 1) / A)) := (finite_range _).bddAbove
  by_cases hi : i < sorted.length
  · rw [List.getElem?_eq_getElem hi, Option.getD_some]
    apply le_antisymm
    · apply positiveRank_le (div_nonneg (Nat.cast_nonneg _) hA.le)
      rintro u hu ⟨g, hg⟩
      by_contra! h
      have hj (j : Fin (i + 1)) : (e.symm (g j)).val < i := by
        by_contra! hj
        have hle := hs.getElem_ge_getElem_of_le (hi := (e.symm (g j)).isLt) (hj := hi) hj
        have hval := he (e.symm (g j))
        rw [e.apply_symm_apply] at hval
        have hc : (sorted[(e.symm (g j)).val] : ℝ) ≤ (sorted[i] : ℝ) := by exact_mod_cast hle
        exact (not_lt_of_ge ((hg j).trans (hval.le.trans (div_le_div_of_nonneg_right hc hA.le)))) h
      let g' : Fin (i + 1) ↪ Fin i :=
        ⟨fun j => ⟨e.symm (g j), hj j⟩,
          fun j l h => g.injective (e.symm.injective (Fin.ext (congrArg (fun z : Fin i => z.val) h)))⟩
      have hcard := Fintype.card_le_of_embedding g'
      simp at hcard
    · by_cases hz : 0 < (sorted[i] : ℝ) / A
      · let g : Fin (i + 1) ↪ Fin sorted.length := Fin.castLEEmb (by omega)
        apply le_positiveRank hb hz (g.trans e.toEmbedding)
        intro j
        change (sorted[i] : ℝ) / A ≤ ((x (e (g j)) : ℝ) + 1) / A
        rw [he]
        apply div_le_div_of_nonneg_right _ hA.le
        exact_mod_cast hs.getElem_ge_getElem_of_le (hi := hi) (hj := (g j).isLt)
          (show (g j).val ≤ i from Nat.le_of_lt_succ j.isLt)
      · exact le_trans (le_of_not_gt hz) (positiveRank_nonneg _ _)
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt hi), Option.getD_none]
    simp only [Nat.cast_zero, zero_div]
    refine le_antisymm (positiveRank_le le_rfl ?_) (positiveRank_nonneg _ _)
    rintro u _ ⟨g, _⟩
    have hcard := Fintype.card_le_of_embedding (g.trans e.symm.toEmbedding)
    simp only [Fintype.card_fin] at hcard
    omega

private theorem map_bridge_residual (μ : PMF ℕ) (a : ℕ → ℝ) (n k : ℕ)
    (hn : 0 < n) (ha : 0 < a n) :
    (bridgeCountsLaw μ.toMeasure n).map
        (fun ω => vectorOfDegrees a (stepLaw μ) n k (List.ofFn ω)) =
      ((bridgeCountsLaw μ.toMeasure n).map (deletedIncrements n)).map
        (residualDegrees (stepLaw μ) a n k) := by
  classical
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  apply Measure.map_congr
  have h : ∀ᵐ ω ∂(bridgeCountsLaw μ.toMeasure n), ω ∈ countBridges n := by
    rw [ae_iff, bridgeCountsLaw, cond_apply MeasurableSet.of_discrete]
    change _ * (Measure.pi (fun _ : Fin n => μ.toMeasure))
      (countBridges n ∩ (countBridges n)ᶜ) = 0
    rw [inter_compl_self, measure_empty, mul_zero]
  filter_upwards [h] with ω hω
  have hsum : (List.ofFn ω).sum + 1 = (List.ofFn ω).length := by
    simpa [countBridges, List.sum_ofFn] using hω
  have hne : List.ofFn ω ≠ [] := by
    intro he
    have := congrArg List.length he
    simp at this
    omega
  have hx := ofFn_deletedIncrements ω
  apply Prod.ext
  · change (listMaxDegree (List.ofFn ω) : ℝ) / |b (stepLaw μ) a n| =
      -(∑ j, ((deletedIncrements n ω) j : ℝ)) / |b (stepLaw μ) a n|
    congr 1
    have h := maxDegree_eq_neg_deleted_sum hsum
    rw [← hx, List.sum_ofFn] at h
    exact_mod_cast h
  · funext i
    change ((((List.ofFn ω).mergeSort (· ≥ ·))[i.val + 1]?.getD 0 : ℕ) : ℝ) / a n =
      positiveRank (fun j => (((deletedIncrements n ω) j : ℝ) + 1) / a n) i
    rw [sorted_cons_delete hne]
    exact (rank_fin_list _ _ hx ha i).symm

private theorem residualDegrees_dist (ν : Measure ℤ) (a : ℕ → ℝ) (n k : ℕ)
    (hA : 0 < a n) (x : Fin (n - 1) → ℤ) :
    dist (residualDegrees ν a n k x) (residualVector ν a n k x) ≤ 1 / a n := by
  let z : Fin (n - 1) → ℝ := fun j => (x j : ℝ) / a n
  let y : Fin (n - 1) → ℝ := fun j => ((x j : ℝ) + 1) / a n
  have hδ : 0 ≤ 1 / a n := by positivity
  have he (j) : y j = z j + 1 / a n := add_div _ _ _
  rw [Prod.dist_eq]
  refine max_le (by simpa only [residualDegrees, dist_self] using hδ) ?_
  apply (dist_pi_le_iff hδ).mpr
  intro i
  change dist (positiveRank y i) (positiveRank z i) ≤ 1 / a n
  rw [Real.dist_eq, abs_le]
  have h₁ := positiveRank_le_add (finite_range z).bddAbove (i : ℕ) hδ
    (x := y) (fun u _ e h => ⟨e, fun j => by linarith [h j, he (e j)]⟩)
  have h₂ := positiveRank_le_add (finite_range y).bddAbove (i : ℕ) hδ
    (x := z) (fun u _ e h => ⟨e, fun j => by linarith [h j, he (e j)]⟩)
  exact ⟨by linarith, by linarith⟩

private def degreeLimitProb (k : ℕ) : ProbabilityMeasure (ℝ × (Fin k → ℝ)) :=
  ⟨localDegreeLimit k, by
    let : IsProbabilityMeasure expOne := isProbabilityMeasure_expMeasure one_pos
    unfold localDegreeLimit
    apply (Measure.isProbabilityMeasure_map_iff ?_).mpr inferInstance
    exact (measurable_const.prodMk (measurable_pi_iff.mpr fun i => measurable_const.div
      (Finset.measurable_fun_sum _ fun j _ => by split_ifs <;> fun_prop))).aemeasurable⟩

private theorem iid_residual_degrees (hν : HX ν L) (ha : IsNorming ν a) (k : ℕ) :
    Weakly (fun n => (Measure.pi (fun _ : Fin (n - 1) => ν)).map
      (residualDegrees ν a n k)) (localDegreeLimit k) := by
  let Q (n : ℕ) : ProbabilityMeasure (Fin (n - 1) → ℤ) := ⟨Measure.pi (fun _ => ν), inferInstance⟩
  let R := degreeLimitProb k
  have hQ (n : ℕ) : (walkLaw ν).map (fun (ω : Increments) (j : Fin (n - 1)) => ω j) =
      (Q n).toMeasure :=
    (Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective).trans (Measure.infinitePi_eq_pi _)
  have hmap (n : ℕ) : (walkLaw ν).map (fun ω =>
      residualVector ν a n k (fun j => ω j)) = ((Q n).map (residualVector ν a n k)).toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map, ← hQ]
    exact (Measure.map_map (measurable_of_countable (residualVector ν a n k))
      (show Measurable (fun (ω : Increments) (j : Fin (n - 1)) => ω j) from
        Measurable.of_eval fun j => measurable_pi_apply (j : ℕ))).symm
  have hlim : Tendsto (fun n => (Q n).map (residualVector ν a n k)) atTop (𝓝 R) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr (by
      intro f
      simpa only [hmap, R, degreeLimitProb, ProbabilityMeasure.coe_mk] using weakly_walk_residual hν ha k f)
  have h := BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability Q
    (F := fun n => residualDegrees ν a n k) (G := fun n => residualVector ν a n k)
    (fun _ => measurable_of_countable _) (fun _ => measurable_of_countable _)
    (ν := R) (fun ε hε => ?_) hlim
  · exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
  · apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
    have htop := (CauchyFunctionalLimit.indexOneStepLaw hν).tendsto_scale_atTop ha
    filter_upwards [htop.eventually_gt_atTop 0,
      (tendsto_inv_atTop_zero.comp htop).eventually (Iio_mem_nhds hε)] with n hn hsmall
    have he : {x | ε < dist (residualDegrees ν a n k x) (residualVector ν a n k x)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (not_lt_of_ge ((residualDegrees_dist ν a n k hn x).trans
        (by simpa only [one_div, Function.comp_apply] using hsmall.le))) hx
    rw [he, measureReal_empty]

theorem weakly_tree_residual (hμ : HμLoc μ L) (ha : IsNorming (stepLaw μ) a) (k : ℕ) :
    Weakly (fun n => (treeExact μ n).map (degreeVector a (stepLaw μ) n k))
      (localDegreeLimit k) := by
  let ν := stepLaw μ
  have hloc := local_increment hμ
  have hν := tail_increment hloc
  have hs := CauchyFunctionalLimit.indexOneStepLaw hν
  let B (n : ℕ) := (bridgeCountsLaw μ.toMeasure n).map (deletedIncrements n)
  let Q (n : ℕ) : ProbabilityMeasure (Fin (n - 1) → ℤ) := ⟨Measure.pi (fun _ => ν), inferInstance⟩
  have hTV : Tendsto (fun n => tvDist (B n) (Q n).toMeasure) atTop (𝓝 0) := by
    have hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
        (L n / (n : ℝ)^2)) atTop (𝓝 1) := by
      simpa only [Asymptotic, Set.ofPred_eq_eq_singleton] using hloc.localMass
    have h := cauchyBridge_deletedMaximum_tv (μ := μ.toMeasure) hs hν.slow.pos
      hν.slow.measurable hν.slow.variation hlocal ha hν.centered
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h (ε / 2) (half_pos hε), eventually_gt_atTop (0 : ℕ)] with n h hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg]
    exact (h hn.ne').trans_lt (half_lt_self hε)
  let bp (n : ℕ) : ProbabilityMeasure (Fin (n - 1) → ℤ) :=
    if h : (Measure.pi (fun _ : Fin n => μ.toMeasure)) (countBridges n) = 0 then Q n
    else ⟨B n, by
      let : IsProbabilityMeasure (bridgeCountsLaw μ.toMeasure n) := cond_isProbabilityMeasure h
      exact (Measure.isProbabilityMeasure_map_iff
        (measurable_of_countable (deletedIncrements n)).aemeasurable).mpr inferInstance⟩
  have hbp : ∀ᶠ n in atTop, (bp n).toMeasure = B n := by
    filter_upwards [hTV.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    by_cases h : (Measure.pi (fun _ : Fin n => μ.toMeasure)) (countBridges n) = 0
    · have hB : B n = 0 := by
        dsimp only [B]
        rw [bridgeCountsLaw, cond_eq_zero_of_meas_eq_zero h, Measure.map_zero]
      rw [hB, tvDist_zero_left, probReal_univ] at hn
      exact (lt_irrefl _ hn).elim
    · simp [bp, h]
  let R := degreeLimitProb k
  let p n := (bp n).map (residualDegrees ν a n k)
  let q n := (Q n).map (residualDegrees ν a n k)
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ × (Fin k → ℝ))
  have hq : Tendsto q atTop (𝓝 R) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr (iid_residual_degrees hν ha k)
  have heq : Tendsto (fun n => e (q n)) atTop (𝓝 (e R)) :=
    e.continuous.continuousAt.tendsto.comp hq
  have hd : Tendsto (fun n => dist (e (p n)) (e (q n))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hTV
    filter_upwards [hbp] with n hn
    have h := levyProkhorovDist_map_le_tvDist (bp n).toMeasure (Q n).toMeasure
      (measurable_of_countable (residualDegrees ν a n k))
    change levyProkhorovDist (p n).toMeasure (q n).toMeasure ≤ _
    simpa only [p, q, ProbabilityMeasure.toMeasure_map, hn] using h
  have hep : Tendsto (fun n => e (p n)) atTop (𝓝 (e R)) := by
    refine tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ => dist_nonneg)
      (fun n => dist_triangle (e (p n)) (e (q n)) (e R)) ?_
    simpa only [add_zero] using hd.add (tendsto_iff_dist_tendsto_zero.mp heq)
  have hp : Tendsto p atTop (𝓝 R) := by
    simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
      e.symm.continuous.continuousAt.tendsto.comp hep
  intro f
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hp f).congr'
  filter_upwards [hbp, eventually_gt_atTop (0 : ℕ),
      (hs.tendsto_scale_atTop ha).eventually_gt_atTop 0] with n h hn han
  rw [map_tree_bridge, map_bridge_residual μ a n k hn han]
  simp only [p, ProbabilityMeasure.toMeasure_map, h, B, ν]

end Theorem3
end CriticalCauchyCondensation

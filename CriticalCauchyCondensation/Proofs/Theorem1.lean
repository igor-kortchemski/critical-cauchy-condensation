module

public import CriticalCauchyCondensation.Defs
import CriticalCauchyCondensation.Proofs.Theorem1.Degree
import CriticalCauchyCondensation.Proofs.Theorem1.Geometry
import CriticalCauchyCondensation.Proofs.Theorem1.Height
import CriticalCauchyCondensation.Proofs.Theorem1.Walk
import CriticalCauchyCondensation.Proofs.BergerTheorem24
import CriticalCauchyCondensation.Proofs.Corollary22
import CriticalCauchyCondensation.Proofs.Proposition8
import CriticalCauchyCondensation.Proofs.Measurability
import all BGW.Probability.RandomWalk.NegativeDriftPathLimit
import CriticalCauchyCondensation.Proofs.Theorem21
import all BGW.Looptrees.TailTreeMaximum
import all BGW.Tree.DFS
import all BGW.StableTrees.IndexOne.LadderTimesAuxCenter
import BGW.MetricMeasure.WeakPerturbation

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccTheorem1ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTheorem1GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTheorem1MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

open BGW.StableTrees.Attraction (integrable_stepLaw mean_stepLaw stepLaw_lt_neg_one)
open BGW.StableTrees.Attraction.TailTransfer (slow_ratio_tendsto)
open BGW.Probability.WordStatistics
open BGW.MetricMeasure (tendsto_probabilityMap_of_error_probability)

private theorem step_atom (μ : PMF ℕ) (k : ℕ) :
    stepLaw μ {(k : ℤ) - 1} = μ k := by
  rw [stepLaw, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    ← PMF.toMeasure_apply_singleton μ k (measurableSet_singleton _)]
  congr 1
  ext j
  simp

set_option maxHeartbeats 600000 in
private theorem hxLoc_of_offspring (hμ : HμLoc μ L) : HXLoc (stepLaw μ) L := by
  refine ⟨stepLaw_lt_neg_one μ, integrable_stepLaw hμ.critical, mean_stepLaw hμ.critical,
    hμ.slow, ?_⟩
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    refine ((tendsto_inv_atTop_zero.comp hn).const_add 1).congr' ?_ |>.trans_eq (by norm_num)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp only [Function.comp_apply]
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
  have hL := slow_ratio_tendsto hμ.slow.measurable (fun x hx => (hμ.slow.pos x hx).le)
    hμ.slow.variation one_pos hn hr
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
  simp only [Pi.div_apply, Function.comp_apply]
  rw [div_mul_cancel₀ _ hn0.ne', Nat.cast_add, Nat.cast_one]
  field_simp [hn0.ne', h1.ne', (hμ.slow.pos _ hn0).ne', (hμ.slow.pos _ h1).ne']

private theorem hx_of_offspringLoc (hμ : HμLoc μ L) : HX (stepLaw μ) L :=
  let h := hxLoc_of_offspring hμ
  ⟨h.skipFree, h.integrable, h.centered, h.slow, Corollary22.tail_asymptotic h⟩

private theorem branching_of_local (hμ : HμLoc μ L) : 0 < μ 0 ∧ μ 0 + μ 1 < 1 := by
  have h := hx_of_offspringLoc hμ
  have hzero := BergerTheorem24.atom_neg_one_pos_of_mean_zero (CauchyFunctionalLimit.indexOneStepLaw h) h.centered
  have h0 := step_atom μ 0
  norm_num at h0
  rw [Measure.real, h0, ENNReal.toReal_pos_iff] at hzero
  have hm := hμ.localMass
  change Tendsto _ atTop (𝓝 (1 : ℝ)) at hm
  obtain ⟨k, hk, hp⟩ := ((eventually_ge_atTop (2 : ℕ)).and
    (hm.eventually (Ioi_mem_nhds zero_lt_one))).exists
  have hkpos : 0 < μ k := by
    by_contra! hz
    simp [nonpos_iff_eq_zero.mp hz] at hp
  have hsum : ∑ j ∈ ({0, 1, k} : Finset ℕ), μ j ≤ 1 := by
    simpa only [PMF.tsum_coe] using
      ENNReal.sum_le_tsum (s := ({0, 1, k} : Finset ℕ)) (f := μ)
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_singleton, ← add_assoc] at hsum
  exact ⟨hzero.1, lt_of_lt_of_le (ENNReal.lt_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top
    (le_trans le_self_add hsum)) hkpos.ne') hsum⟩

private def treePrefix (n : ℕ) (t : PlaneTree) : Fin (n + 1) → ℤ :=
  fun i => t.lukasiewicz i

open BGW.LocallyFinite in
private theorem treeExact_path_data (hμ : HμLoc μ L) (n : ℕ) :
    (treeExact μ n).map (treePrefix n) =
      (excursionLaw (stepLaw μ) n).map (fun ω (i : Fin (n + 1)) => W ω i) ∧
      (bienaymeLaw μ.toMeasure) (sizeEvent n) = (walkLaw (stepLaw μ)) {ω | ζ ω = n} := by
  let S : Set (List ℤ) := {w | w.length = n + 1}
  let F : List ℤ → Fin (n + 1) → ℤ := fun w i => w[i.val]?.getD 0
  let T := treeWord ∘ finiteTreeOrLeaf
  let E : Set Increments := {ω | ζ ω = n}
  let P := bienaymeLaw μ.toMeasure
  let Q := walkLaw (stepLaw μ)
  have hS : MeasurableSet S := (Set.to_countable _).measurableSet
  have hF : Measurable F := measurable_of_countable _
  have hT : Measurable T := (measurable_of_countable _).comp measurable_finiteTreeOrLeaf
  have hE : MeasurableSet E := measurable_walkHitting (measurableSet_singleton _)
  have hW : Measurable (fun ω (i : Fin (n + 1)) => W ω i) :=
    Measurable.of_eval fun i => measurable_walkPath i
  have hTree (t : PlaneTree) (ht : t.size = n) : F (treeWord t) = treePrefix n t := by
    funext i
    have hi : i.val < (treeWord t).length := by simpa [treeWord, ht] using i.isLt
    change (treeWord t)[i.val]?.getD 0 = _
    rw [List.getElem?_eq_getElem hi]
    simp only [treeWord, List.getElem_ofFn, Option.getD_some, treePrefix]
  have hWalk (ω : Increments) (hω : ζ ω = n) :
      F (stoppedWord ω) = (fun i : Fin (n + 1) => W ω i) := by
    funext i
    have hi : i.val < (stoppedWord ω).length := by simpa [stoppedWord, hω] using i.isLt
    change (stoppedWord ω)[i.val]?.getD 0 = _
    rw [List.getElem?_eq_getElem hi]
    simp only [stoppedWord, List.getElem_ofFn, Option.getD_some]
  obtain ⟨h0, hb⟩ := branching_of_local hμ
  have hprop := proposition8_stopped_walk_proof hμ.critical h0 hb
  rw [treeLaw, Measure.map_map (measurable_of_countable _) measurable_finiteTreeOrLeaf] at hprop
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
    simp [T, S, treeWord, finiteTreeOrLeaf_toLocallyFinite, toLocallyFinite_mem_sizeEvent_iff]
  have he : stoppedWord ⁻¹' S =ᵐ[Q] E := by
    filter_upwards [ae_walkHitting_lt_top_iid_stepLaw μ hm hne] with ω hω
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hω.ne
    simp [S, E, stoppedWord, ← hk]
  have hbase := congrArg (fun m : Measure (List ℤ) => m S) hprop
  rw [Measure.map_apply hT hS, Measure.map_apply measurable_stoppedWord_proof hS,
    measure_congr hw, measure_congr he] at hbase
  refine ⟨?_, hbase⟩
  ext A hA
  change ((sizeConditionedPlaneTreeLaw μ.toMeasure n).map (treePrefix n)) A = _
  rw [sizeConditionedPlaneTreeLaw_eq_map, Measure.map_map (measurable_of_countable _)
    measurable_finiteTreeOrLeaf, Measure.map_apply ((measurable_of_countable _).comp
      measurable_finiteTreeOrLeaf) hA, excursionLaw, Measure.map_apply hW hA]
  change P[|(sizeEvent n)] ((treePrefix n ∘ finiteTreeOrLeaf) ⁻¹' A) =
    Q[|E] ((fun ω (i : Fin (n + 1)) => W ω i) ⁻¹' A)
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
      simp [T, Function.comp_apply, finiteTreeOrLeaf_toLocallyFinite,
        hTree s ((toLocallyFinite_mem_sizeEvent_iff s n).mp hsize), and_comm]
    · simp [h]
  · apply measure_congr
    filter_upwards [he] with ω hω
    simp only [mem_inter_iff, mem_preimage] at hω ⊢
    rw [← hω]
    by_cases h : stoppedWord ω ∈ S
    · simp [h, hWalk ω (Eq.mp hω h)]
    · simp [h]

private theorem treeExact_path (hμ : HμLoc μ L) (n : ℕ) :
    (treeExact μ n).map (treePrefix n) =
      (excursionLaw (stepLaw μ) n).map (fun ω (i : Fin (n + 1)) => W ω i) :=
  (treeExact_path_data hμ n).1

open BGW.LocallyFinite in
private theorem treeExact_ae_size (μ : PMF ℕ) (n : ℕ) :
    ∀ᵐ t ∂treeExact μ n, t.size = n := by
  change ∀ᵐ t ∂sizeConditionedPlaneTreeLaw μ.toMeasure n, t.size = n
  rw [sizeConditionedPlaneTreeLaw_eq_map, ae_map_iff measurable_finiteTreeOrLeaf.aemeasurable
    (Set.to_countable _).measurableSet]
  have h : ∀ᵐ t ∂(bienaymeLaw μ.toMeasure)[|sizeEvent n], t ∈ sizeEvent n := by
    rw [ae_iff]
    rw [cond_apply (measurableSet_sizeEvent n)]
    change (bienaymeLaw μ.toMeasure (sizeEvent n))⁻¹ *
      bienaymeLaw μ.toMeasure (sizeEvent n ∩ (sizeEvent n)ᶜ) = 0
    simp
  filter_upwards [h] with t ht
  obtain ⟨s, rfl⟩ := (exists_toLocallyFinite_iff t).mpr ht.1
  simpa [finiteTreeOrLeaf_toLocallyFinite] using (toLocallyFinite_mem_sizeEvent_iff s n).mp ht

private def forcedPrefix (n : ℕ) (ω : Increments) : Fin (n + 1) → ℤ := fun i => Z n ω i

private theorem path_tv (hμ : HμLoc μ L) :
    Tendsto (fun n => tvDist ((treeExact μ n).map (treePrefix n))
      ((walkLaw (stepLaw μ)).map (forcedPrefix n))) atTop (𝓝 0) := by
  have h := theorem21_excursion_tv_proof (hxLoc_of_offspring hμ)
  rw [show (fun n => tvDist ((treeExact μ n).map (treePrefix n))
    ((walkLaw (stepLaw μ)).map (forcedPrefix n))) = _ from
    funext fun n => congrArg (fun m => tvDist m _) (treeExact_path hμ n)]
  exact h

private theorem weakly_transfer_path {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [TopologicalSpace.SeparableSpace E]
    (hμ : HμLoc μ L) (F : (n : ℕ) → (Fin (n + 1) → ℤ) → E)
    (R : ProbabilityMeasure E)
    (hQ : Weakly (fun n => (walkLaw (stepLaw μ)).map (F n ∘ forcedPrefix n)) R.toMeasure) :
    Weakly (fun n => ((treeExact μ n).map (treePrefix n)).map (F n)) R.toMeasure := by
  let : IsProbabilityMeasure (walkLaw (stepLaw μ)) := isProbabilityMeasure_walkLaw_proof
  let P n := (excursionLaw (stepLaw μ) n).map (fun ω (i : Fin (n + 1)) => W ω i)
  let Q n := (walkLaw (stepLaw μ)).map (forcedPrefix n)
  have hQprob (n : ℕ) : IsProbabilityMeasure (Q n) := by
    exact (Measure.isProbabilityMeasure_map_iff (measurable_Z_proof n).aemeasurable).2 inferInstance
  have ht := path_tv hμ
  simp only [treeExact_path hμ] at ht ⊢
  let A n := (walkLaw (stepLaw μ)) {ω | ζ ω = n}
  let P' (n : ℕ) : ProbabilityMeasure (Fin (n + 1) → ℤ) :=
    if hn : A n = 0 then ⟨Q n, hQprob n⟩ else
      ⟨P n, by
        let : IsProbabilityMeasure (excursionLaw (stepLaw μ) n) := cond_isProbabilityMeasure hn
        exact (Measure.isProbabilityMeasure_map_iff
          (Measurable.of_eval fun (i : Fin (n + 1)) => measurable_walkPath i).aemeasurable).2
          inferInstance⟩
  have he : ∀ᶠ n in atTop, (P' n : Measure _) = P n := by
    filter_upwards [ht.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    by_cases h : A n = 0
    · have hz : P n = 0 := by
        dsimp [P, excursionLaw]
        rw [cond_eq_zero_of_meas_eq_zero h, Measure.map_zero]
      change tvDist (P n) (Q n) < 1 at hn
      let : IsProbabilityMeasure (Q n) := hQprob n
      rw [hz, tvDist_zero_left, probReal_univ] at hn
      exact (lt_irrefl _ hn).elim
    · simp [P', h]
  let q (n : ℕ) : ProbabilityMeasure E := ProbabilityMeasure.map (⟨Q n, hQprob n⟩ : ProbabilityMeasure _) (F n)
  let p (n : ℕ) : ProbabilityMeasure E := (P' n).map (F n)
  have hqmap (n : ℕ) : (q n).toMeasure = (walkLaw (stepLaw μ)).map
      (F n ∘ forcedPrefix n) := by
    change (Q n).map (F n) = _
    exact Measure.map_map (measurable_of_countable _) (measurable_Z_proof n)
  have hq : Tendsto q atTop (𝓝 R) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr (by
      intro f
      simp only [hqmap]
      exact hQ f)
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := E)
  have heq : Tendsto (fun n => e (q n)) atTop (𝓝 (e R)) :=
    e.continuous.continuousAt.tendsto.comp hq
  have hdist : Tendsto (fun n => dist (e (p n)) (e (q n))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
    filter_upwards [he] with n hn
    let : IsProbabilityMeasure (P' n).toMeasure := (P' n).2
    let : IsProbabilityMeasure (Q n) := hQprob n
    have h := levyProkhorovDist_map_le_tvDist (P' n).toMeasure (Q n)
      (measurable_of_countable (F n))
    change levyProkhorovDist ((P' n).toMeasure.map (F n)) ((Q n).map (F n)) ≤ _
    simpa only [hn] using h
  have hep : Tendsto (fun n => e (p n)) atTop (𝓝 (e R)) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ => dist_nonneg)
      (fun n => dist_triangle (e (p n)) (e (q n)) (e R))
      (by simpa only [add_zero] using hdist.add (tendsto_iff_dist_tendsto_zero.mp heq))
  have hp : Tendsto p atTop (𝓝 R) := by
    simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
      e.symm.continuous.continuousAt.tendsto.comp hep
  intro f
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hp f).congr'
  filter_upwards [he] with n hn
  change (∫ x, f x ∂(p n : Measure E)) = _
  rw [ProbabilityMeasure.toMeasure_map, hn]

/-- Theorem 1 (`thm:loop-local`). -/
theorem theorem1_max_degree_proof (hμ : HμLoc μ L) (ha : IsNorming (stepLaw μ) a) :
    Weakly
      (fun n => (treeExact μ n).map (fun t => ((Δ t : ℝ) - |b (stepLaw μ) a n|) / a n))
      maxFluctuationLaw := by
  let F (n : ℕ) (w : Fin (n + 1) → ℤ) := ((Theorem1.pathDegree w : ℝ) -
    |b (stepLaw μ) a n|) / a n
  let R : ProbabilityMeasure ℝ := ⟨maxFluctuationLaw, by
    unfold maxFluctuationLaw
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable
      (fun x : ℝ => -x - (1 - Real.eulerMascheroniConstant))).aemeasurable).2 inferInstance⟩
  have h := weakly_transfer_path hμ F R
    (Theorem1.weakly_forced_degree (hxLoc_of_offspring hμ) (hx_of_offspringLoc hμ) ha
      (ae_all_neg_one_le_iid_stepLaw μ))
  intro f
  apply (h f).congr
  intro n
  change (∫ x, f x ∂((treeExact μ n).map (treePrefix n)).map (F n)) = _
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1
  apply Measure.map_congr
  filter_upwards [treeExact_ae_size μ n] with t ht
  have hdeg : Theorem1.pathDegree (treePrefix n t) = Δ t := Theorem1.pathDegree_tree t ht
  simp only [Function.comp_apply, F, hdeg]

private theorem treeExact_finite (μ : PMF ℕ) (n : ℕ) : IsFiniteMeasure (treeExact μ n) := by
  change IsFiniteMeasure (LocallyFinite.sizeConditionedPlaneTreeLaw μ.toMeasure n)
  rw [LocallyFinite.sizeConditionedPlaneTreeLaw_eq_map]
  infer_instance

private theorem treeExact_probability (hμ : HμLoc μ L) :
    ∀ᶠ n in atTop, IsProbabilityMeasure (treeExact μ n) := by
  let : IsProbabilityMeasure (walkLaw (stepLaw μ)) := isProbabilityMeasure_walkLaw_proof
  filter_upwards [(path_tv hμ).eventually (Iio_mem_nhds zero_lt_one)] with n hn
  let P := LocallyFinite.bienaymeLaw μ.toMeasure
  let E := LocallyFinite.sizeEvent n
  by_cases h : P E = 0
  · have hz : treeExact μ n = 0 := by
      change LocallyFinite.sizeConditionedPlaneTreeLaw μ.toMeasure n = 0
      rw [LocallyFinite.sizeConditionedPlaneTreeLaw_eq_map, cond_eq_zero_of_meas_eq_zero h,
        Measure.map_zero]
    let : IsProbabilityMeasure ((walkLaw (stepLaw μ)).map (forcedPrefix n)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_Z_proof n).aemeasurable).2 inferInstance
    rw [hz, Measure.map_zero, tvDist_zero_left, probReal_univ] at hn
    exact (lt_irrefl _ hn).elim
  · change IsProbabilityMeasure (LocallyFinite.sizeConditionedPlaneTreeLaw μ.toMeasure n)
    rw [LocallyFinite.sizeConditionedPlaneTreeLaw_eq_map]
    let : IsProbabilityMeasure (P[|E]) := cond_isProbabilityMeasure h
    exact (Measure.isProbabilityMeasure_map_iff measurable_finiteTreeOrLeaf.aemeasurable).2
      inferInstance

private theorem tree_bad_path (hμ : HμLoc μ L) (ha : IsNorming (stepLaw μ) a)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => (treeExact μ n).real ((treePrefix n) ⁻¹'
      (Theorem1.pathGood |b (stepLaw μ) a n| δ)ᶜ)) atTop (𝓝 0) := by
  let : IsProbabilityMeasure (walkLaw (stepLaw μ)) := isProbabilityMeasure_walkLaw_proof
  have H := (Theorem1.tendsto_bad_forced_path (hx_of_offspringLoc hμ) ha hδ).add (path_tv hμ)
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) (by simpa only [add_zero] using H)
  let A := (Theorem1.pathGood |b (stepLaw μ) a n| δ : Set (Fin (n + 1) → ℤ))ᶜ
  have hA : MeasurableSet A := (to_countable _).measurableSet
  let : IsFiniteMeasure (treeExact μ n) := treeExact_finite μ n
  have h := CriticalCauchyCondensation.Theorem21.measureReal_le_add_tvDist
    ((treeExact μ n).map (treePrefix n)) ((walkLaw (stepLaw μ)).map (forcedPrefix n)) A hA
  have hF : Measurable (forcedPrefix n) := measurable_Z_proof n
  change (treeExact μ n).real (treePrefix n ⁻¹' A) ≤
    (walkLaw (stepLaw μ)).real (forcedPrefix n ⁻¹' A) + _
  simpa only [Measure.real, Measure.map_apply (measurable_of_countable (treePrefix n)) hA,
    Measure.map_apply hF hA] using h

theorem Theorem1.childCount_eq_jump (t : PlaneTree) (i : Fin t.size) :
    (childCount t (t.dfsEquiv i).1 : ℤ) + 1 = t.lukasiewicz (i.val + 1) - t.lukasiewicz i + 2 := by
  have hi : i.val < t.increments.length := by simp
  simp only [PlaneTree.lukasiewicz, List.take_add_one, List.sum_append, List.sum_cons,
    List.sum_nil, add_zero, List.getElem?_eq_getElem hi, Option.toList_some]
  rw [show t.increments[i.val] = (childCount t (t.dfsEquiv i).1 : ℤ) - 1 by
    simp [PlaneTree.increments, childCount_dfsEquiv]]
  ring

private theorem dist_circle_of_good_path {n : ℕ} (t : PlaneTree) (ht : t.size = n)
    {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hg : treePrefix n t ∈ Theorem1.pathGood B δ)
    (hH : (t.treeHeight : ℝ) ≤ δ * B) (hmesh : 1 / B ≤ δ) :
    dist (scaledLoop (1 / B) t) S₁ ≤ 7 * δ := by
  subst n
  simp only [Theorem1.pathGood, Set.mem_ofPred_eq] at hg
  obtain ⟨i, hi, hL, hR⟩ := hg
  let c : Set.Ioi (0 : ℝ) := ⟨1 / B, one_div_pos.mpr hB⟩
  have hd := Theorem1.dist_scaledLoop_circle_le t i c (D := ⌊δ * B⌋)
    (Int.floor_nonneg.mpr (mul_nonneg hδ.le hB.le))
    (fun p q hp hq => hL ⟨p, by have := i.isLt; omega⟩ ⟨q, by have := i.isLt; omega⟩ hp hq)
    (fun p q hi hp hq => hR ⟨p, by omega⟩ ⟨q, by omega⟩ hi hp hq)
  let d : ℝ := childCount t (t.dfsEquiv i).1 + 1
  have hh : |d / B - 1| ≤ δ := by
    have hc := congrArg (fun z : ℤ => (z : ℝ)) (Theorem1.childCount_eq_jump t i)
    push_cast at hc
    change |((t.lukasiewicz (i.val + 1) - t.lukasiewicz i : ℤ) + 2 : ℝ) / B - 1| ≤ δ at hi
    push_cast at hi
    simpa only [d, hc] using hi
  have hcirc := lipschitzWith_circleGH.dist_le_mul (d / B) 1
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at hcirc
  have ht := (dist_triangle (scaledLoop (1 / B) t) (circleGH (d / B)) S₁)
  rw [show (c : ℝ) * ((childCount t (t.dfsEquiv i).1 : ℝ) + 1) = d / B by
    dsimp [c, d]; ring] at hd
  change dist (scaledLoop (1 / B) t) (circleGH (d / B)) ≤ _ at hd
  have hfloor := Int.floor_le (δ * B)
  have hc0 : 0 ≤ (1 : ℝ) / B := (one_div_pos.mpr hB).le
  have h1 := mul_le_mul_of_nonneg_left hH hc0
  have h2 := mul_le_mul_of_nonneg_left hfloor hc0
  have hcancel : (1 / B) * (δ * B) = δ := by field_simp
  rw [hcancel] at h1 h2
  change dist (scaledLoop (1 / B) t) (circleGH (d / B)) ≤ (1 / B) * _ at hd
  nlinarith [hcirc.trans hh]

/-- Theorem 1 (`thm:loop-local`). -/
theorem theorem1_looptree_proof (hμ : HμLoc μ L) (ha : IsNorming (stepLaw μ) a) :
    Weakly (fun n => (treeExact μ n).map (scaledLoop (1 / |b (stepLaw μ) a n|)))
      (Measure.dirac S₁) := by
  classical
  let : BorelSpace GHSpace := ⟨rfl⟩
  let B (n : ℕ) := |b (stepLaw μ) a n|
  let F (n : ℕ) := scaledLoop (1 / B n)
  let P (n : ℕ) : ProbabilityMeasure PlaneTree :=
    if h : IsProbabilityMeasure (treeExact μ n) then ⟨treeExact μ n, h⟩
    else ⟨Measure.dirac PlaneTree.leaf, inferInstance⟩
  let R : ProbabilityMeasure GHSpace := ⟨Measure.dirac S₁, inferInstance⟩
  have hP : ∀ᶠ n in atTop, (P n).toMeasure = treeExact μ n := by
    filter_upwards [treeExact_probability hμ] with n hn
    simp [P, hn]
  have hG : Tendsto (fun n => (P n).map (fun _ => S₁)) atTop (𝓝 R) := by
    have he (n : ℕ) : (P n).map (fun _ => S₁) = R := by
      apply ProbabilityMeasure.toMeasure_injective
      change (P n).toMeasure.map (fun _ => S₁) = Measure.dirac S₁
      rw [Measure.map_const, measure_univ, one_smul]
    simpa only [he] using tendsto_const_nhds
  have hconv := tendsto_probabilityMap_of_error_probability P
    (F := F) (G := fun _ _ => S₁) (fun _ => measurable_of_countable _) (fun _ => measurable_const)
    ?_ hG
  · intro f
    apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv f).congr'
    filter_upwards [hP] with n hn
    change (∫ x, f x ∂(P n).toMeasure.map (F n)) = _
    rw [hn]
  · intro ε hε
    let δ := ε / 8
    have hδ : 0 < δ := by positivity
    have hx := hx_of_offspringLoc hμ
    obtain ⟨_, hbranch⟩ := branching_of_local hμ
    have hne : μ 1 ≠ 1 := fun h => (not_lt_of_ge le_add_self) (h ▸ hbranch)
    have hheight := Theorem1.height_small hμ hne (hxLoc_of_offspring hμ) hx ha
      (fun n => (treeExact_path_data hμ n).2) hδ
    have hbad := tree_bad_path hμ ha hδ
    have hB : Tendsto B atTop atTop :=
      LadderTimesAux.absCenter_atTop (CauchyFunctionalLimit.indexOneStepLaw hx) hx.centered ha
    have hmesh := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hB
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
      (by simpa only [add_zero] using hheight.add hbad)
    filter_upwards [hP, hB.eventually_gt_atTop 0, hmesh.eventually (Iio_mem_nhds hδ)]
      with n hPn hb hm
    rw [hPn]
    let : IsFiniteMeasure (treeExact μ n) := treeExact_finite μ n
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans
      (measureReal_union_le _ _)
    filter_upwards [treeExact_ae_size μ n] with t ht hdist
    by_contra! h
    have hH : (t.treeHeight : ℝ) ≤ δ * B n := le_of_not_gt fun hH => h (Or.inl hH)
    have hg : treePrefix n t ∈ Theorem1.pathGood (B n) δ := by
      by_contra h'
      exact h (Or.inr h')
    have H := dist_circle_of_good_path t ht hb hδ hg hH hm.le
    change ε < dist (scaledLoop (1 / B n) t) S₁ at hdist
    dsimp [δ] at H
    linarith

end CriticalCauchyCondensation

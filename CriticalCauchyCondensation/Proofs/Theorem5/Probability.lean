module

public import CriticalCauchyCondensation.Proofs.Theorem6.Transfer
import CriticalCauchyCondensation.Proofs.Theorem30
import BGW.Probability.RandomWalk.NegativeDriftPathAux
import BGW.Analysis.RegularVariation.SlowVariation
import all BGW.Looptrees.TailTreeMaximum
import BGW.MetricMeasure.WeakPerturbation

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccTheorem5ProbabilityListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTheorem5ProbabilityGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTheorem5ProbabilityMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation.Theorem5

open Function Theorem30

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

private theorem weakly_map_Ioi {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → ProbabilityMeasure Ω) (X : ℕ → Ω → ℝ)
    (R : ProbabilityMeasure ℝ) [NullSingletonClass (R : Measure ℝ)]
    (hX : Weakly (fun n => (P n).toMeasure.map (X n)) R.toMeasure) (x : ℝ) :
    Tendsto (fun n => ((P n).map (X n) : Measure ℝ).real (Ioi x)) atTop
      (𝓝 ((R : Measure ℝ).real (Ioi x))) := by
  have hlim : Tendsto (fun n => (P n).map (X n)) atTop (𝓝 R) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hX
  have hfront : (R : Measure ℝ) (frontier (Ioi x)) = 0 := by
    rw [frontier_Ioi]
    exact measure_singleton x
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim hfront
  have h' := (ENNReal.tendsto_toReal (measure_ne_top (R : Measure ℝ) (Ioi x))).comp h
  simpa only [Measure.real, Function.comp_def] using h'

private theorem measureReal_Ioi_atTop (R : ProbabilityMeasure ℝ) :
    Tendsto (fun K : ℕ => (R : Measure ℝ).real (Ioi (K : ℝ))) atTop (𝓝 0) := by
  let E : ℕ → Set ℝ := fun K => Ioi (K : ℝ)
  have hset (K : ℕ) : MeasurableSet (E K) := measurableSet_Ioi
  have hanti : ∀ i j : ℕ, i ≤ j → E j ⊆ E i := by
    intro i j hij x hx
    have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    exact lt_of_le_of_lt hij' hx
  have hinter : ⋂ K : ℕ, E K = ∅ := by
    ext x
    simp only [E, mem_iInter, mem_Ioi, Set.mem_empty_iff_false, iff_false]
    intro h
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact (not_lt_of_ge hn.le) (h n)
  have hlim := tendsto_measure_iInter_atTop (μ := (R : Measure ℝ)) (s := E)
    (fun K => (hset K).nullMeasurableSet) (fun _ _ hle => hanti _ _ hle)
    ⟨0, measure_ne_top _ _⟩
  rw [hinter] at hlim
  have hlim' : Tendsto (fun K : ℕ => (R : Measure ℝ) (Ioi (K : ℝ))) atTop (𝓝 0) := by
    simpa only [E, Function.comp_def, measure_empty] using hlim
  simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim' 

open BGW.LocallyFinite (sizeEvent measurableSet_sizeEvent bienaymeLaw)
open BGW.StableTrees.Attraction (sizeGeEvent)
open BGW.StableTrees.DiscreteForest (tailTreeLaw tailTreeLaw_toMeasure measurableSet_sizeGeEvent)

private theorem sizeEvent_subset_tail {m n : ℕ} (hm : n ≤ m) :
    sizeEvent m ⊆ sizeGeEvent n := fun _ h => Or.inr (h.2 ▸ hm)

private theorem finite_ae (hμ : Hμ μ L) :
    ∀ᵐ T ∂bienaymeLaw μ.toMeasure, LocallyFinite.FiniteVertices T := by
  apply LocallyFinite.ae_finiteVertices_bienaymeLaw
  · change LocallyFinite.offspringMean μ.toMeasure ≤ 1
    rw [LocallyFinite.offspringMean_toMeasure, hμ.critical]
  · simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 1)] using
      Theorem6.hμ_pmf_one_ne_one hμ

private theorem eventually_sizeGe_ne_zero {Λ : ℝ → ℝ}
    (hlocal : Weakly (fun n => (treeExact μ n).map (fun t => (Hstar t : ℝ) / Λ n)) expOne) :
    ∀ᶠ n in atTop, bienaymeLaw μ.toMeasure (sizeGeEvent n) ≠ 0 := by
  let : IsProbabilityMeasure expOne := isProbabilityMeasure_expMeasure one_pos
  let f : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.const ℝ 1
  have ht := hlocal f
  change Tendsto (fun n => ∫ _ : ℝ, (1 : ℝ) ∂(treeExact μ n).map
    (fun t => (Hstar t : ℝ) / Λ n)) atTop (𝓝 (∫ _ : ℝ, (1 : ℝ) ∂expOne)) at ht
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at ht
  filter_upwards [ht.eventually_const_lt (show (0 : ℝ) < 1 by norm_num)] with n hn hzero
  have hsize := measure_mono_null (sizeEvent_subset_tail (le_refl n)) hzero
  have hz : treeExact μ n = 0 := by
    change LocallyFinite.sizeConditionedPlaneTreeLaw μ.toMeasure n = 0
    rw [LocallyFinite.sizeConditionedPlaneTreeLaw_eq_map,
      cond_eq_zero_of_meas_eq_zero hsize, Measure.map_zero]
  simp [hz, Measure.real] at hn

private theorem cond_restrict_eq_smul_cond {Ω : Type*} [MeasurableSpace Ω]
    (M : Measure Ω) [IsFiniteMeasure M] {A B : Set Ω} (hAB : A ⊆ B) :
    (M[|B]).restrict A = ((M B)⁻¹ * M A) • M[|A] := by
  simp only [ProbabilityTheory.cond, Measure.restrict_smul,
    Measure.restrict_restrict_of_subset hAB, smul_smul]
  by_cases h : M A = 0
  · rw [Measure.restrict_eq_zero.mpr h, smul_zero, smul_zero]
  · rw [mul_assoc, ENNReal.mul_inv_cancel h (measure_ne_top _ _), mul_one]

private theorem integral_le_of_partition {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {M : Measure Ω} {E : ι → Set Ω} {f g : Ω → ℝ}
    (hm : ∀ i, MeasurableSet (E i)) (hd : Pairwise (Disjoint on E))
    (hcover : ∀ᵐ x ∂M, x ∈ ⋃ i, E i)
    (hf : Integrable f M) (hg : Integrable g M)
    (hle : ∀ i, (∫ x in E i, f x ∂M) ≤ ∫ x in E i, g x ∂M) :
    (∫ x, f x ∂M) ≤ ∫ x, g x ∂M := by
  have heq : M = Measure.sum (fun i => M.restrict (E i)) :=
    (Measure.restrict_eq_self_of_ae_mem hcover).symm.trans (Measure.restrict_iUnion hd hm)
  rw [heq] at hf hg ⊢
  rw [integral_sum_measure hf, integral_sum_measure hg]
  exact (hasSum_integral_measure hf).summable.tsum_le_tsum hle
    (hasSum_integral_measure hg).summable

/-- On the size-(m) part of the tail conditioning, the height normalized by the
actual size has the same test integrals as under exact conditioning at (m). -/
private theorem weakly_actual_size (hμ : Hμ μ L) {Λ : ℝ → ℝ}
    (hlocal : Weakly (fun n => (treeExact μ n).map (fun t => (Hstar t : ℝ) / Λ n)) expOne) :
    Weakly (fun n => (treeAtLeast μ n).map (fun t => (Hstar t : ℝ) / Λ t.size)) expOne := by
  intro φ
  let B := bienaymeLaw μ.toMeasure
  let F (t : PlaneTree) := (Hstar t : ℝ) / Λ t.size
  let Fm (m : ℕ) (t : PlaneTree) := (Hstar t : ℝ) / Λ m
  let D := finiteTreeOrLeaf
  let C := ∫ x, φ x ∂expOne
  let g (T : LocallyFinite.Tree) := φ (F (D T))
  have hg : Measurable g :=
    (φ.continuous.measurable.comp (measurable_of_countable F)).comp measurable_finiteTreeOrLeaf
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (hlocal φ) (ε / 2) (half_pos hε))
  filter_upwards [eventually_sizeGe_ne_zero hlocal, eventually_ge_atTop N] with n hn hnε
  let M := B[|sizeGeEvent n]
  let : IsProbabilityMeasure M := cond_isProbabilityMeasure hn
  let E (m : {m : ℕ // n ≤ m}) := sizeEvent m.val
  have hmE (m : {m : ℕ // n ≤ m}) : MeasurableSet (E m) := measurableSet_sizeEvent _
  have hdE : Pairwise (Disjoint on E) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro T hi hj
    exact hij (Subtype.ext (hi.2.symm.trans hj.2))
  have hcover : ∀ᵐ T ∂M, T ∈ ⋃ m, E m := by
    filter_upwards [cond_absolutelyContinuous.ae_le (finite_ae hμ),
      ae_cond_mem (μ := B) (measurableSet_sizeGeEvent n)] with T hT hnT
    have hcard := hnT.resolve_left (not_not_intro hT)
    exact mem_iUnion.mpr ⟨⟨_, hcard⟩, hT, rfl⟩
  have hMg : Integrable g M :=
    (integrable_const ‖φ‖).mono' hg.aestronglyMeasurable
      (ae_of_all _ fun _ => φ.norm_coe_le_norm _)
  have heval (m : {m : ℕ // n ≤ m}) :
      (∫ T in E m, g T ∂M) = (M.real (E m)) *
        ∫ x, φ x ∂(treeExact μ m.val).map (Fm m.val) := by
    have hrest := cond_restrict_eq_smul_cond B (sizeEvent_subset_tail m.property)
    change M.restrict (E m) = _ at hrest
    have hw : M (E m) = (B (sizeGeEvent n))⁻¹ * B (E m) := by
      rw [cond_apply (measurableSet_sizeGeEvent n), inter_eq_right.mpr (sizeEvent_subset_tail m.property)]
    have he : ∀ᵐ T ∂B[|E m], g T = φ (Fm m.val (D T)) := by
      filter_upwards [ae_cond_mem (μ := B) (hmE m)] with T hT
      obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff T).mpr hT.1
      have ht := (LocallyFinite.toLocallyFinite_mem_sizeEvent_iff t m.val).mp hT
      simp only [g, F, Fm, D, finiteTreeOrLeaf_toLocallyFinite, ht]
    have hExact : treeExact μ m.val = (B[|E m]).map D :=
      LocallyFinite.sizeConditionedPlaneTreeLaw_eq_map _
    change M (E m) = (B (sizeGeEvent n))⁻¹ * B (sizeEvent m.val) at hw
    rw [hrest, integral_smul_measure, integral_congr_ae he, hExact,
      Measure.map_map (measurable_of_countable _) measurable_finiteTreeOrLeaf,
      integral_map ((measurable_of_countable (Fm m.val)).comp
        measurable_finiteTreeOrLeaf).aemeasurable φ.continuous.measurable.aestronglyMeasurable,
      ← hw]
    rfl
  have hconst (y : ℝ) (m : {m : ℕ // n ≤ m}) :
      (∫ _ in E m, y ∂M) = M.real (E m) * y := by
    rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
    rfl
  have hlow : C - ε / 2 ≤ ∫ T, g T ∂M := by
    have h := integral_le_of_partition hmE hdE hcover (integrable_const (C - ε / 2)) hMg
      (fun m => by
        rw [hconst, heval]
        have hclose := hN m.val (hnε.trans m.property)
        rw [Real.dist_eq] at hclose
        exact mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp hclose).1]) measureReal_nonneg)
    simpa [integral_const, probReal_univ] using h
  have hupp : (∫ T, g T ∂M) ≤ C + ε / 2 := by
    have h := integral_le_of_partition hmE hdE hcover hMg (integrable_const (C + ε / 2))
      (fun m => by
        rw [hconst, heval]
        have hclose := hN m.val (hnε.trans m.property)
        rw [Real.dist_eq] at hclose
        exact mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp hclose).2]) measureReal_nonneg)
    simpa [integral_const, probReal_univ] using h
  change dist (∫ x, φ x ∂(treeAtLeast μ n).map F) C < ε
  have hmap : treeAtLeast μ n = M.map D := by
    change (tailPlaneTreeLaw μ n).toMeasure = _
    rw [tailPlaneTreeLaw, ProbabilityMeasure.toMeasure_map, tailTreeLaw_toMeasure μ n hn]
  rw [hmap, Measure.map_map (measurable_of_countable F) measurable_finiteTreeOrLeaf,
    integral_map ((measurable_of_countable F).comp measurable_finiteTreeOrLeaf).aemeasurable
      φ.continuous.measurable.aestronglyMeasurable, Real.dist_eq]
  change |(∫ T, g T ∂M) - C| < ε
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private theorem weakly_tail_size (hμ : Hμ μ L) :
    Weakly (fun n => (treeAtLeast μ n).map (fun t => (t.size : ℝ) / n)) JLaw := by
  let ν := stepLaw μ
  have hν := Theorem6.hμ_to_HX hμ
  let a := canonicalA ν
  have ha : IsNorming ν a :=
    tendsto_mul_tail_tailQuantile _ (CauchyFunctionalLimit.indexOneStepLaw hν)
  let horizon : ℝ≥0 := (0 : ℕ) + 2
  let F (n : ℕ) (ω : Increments) := observe horizon n |b ν a n| (W ω)
  let G (r : ℝ) := ((descent false r).restrict horizon, r)
  have hF (n : ℕ) : Measurable (F n) := (measurable_observe _ _ _).comp measurable_walkPath_fun
  have hG : Measurable G := measurable_descent_pair _
  let Y (n : ℕ) (ω : Increments) := ((ζ ω).toNat : ℝ) / n
  let S (n : ℕ) (t : PlaneTree) := (t.size : ℝ) / n
  have hm : LocallyFinite.offspringMean μ.toMeasure ≤ 1 := by
    rw [LocallyFinite.offspringMean_toMeasure, hμ.critical]
  have hne := Theorem6.hμ_pmf_one_ne_one hμ
  have hmap (n : ℕ) (hn : 0 < n) :
      (meanderLaw ν n).map (Y n) = (treeAtLeast μ n).map (S n) := by
    have hpre : (Measure.infinitePi fun _ : ℕ => ν) (prefixEvent n) ≠ 0 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact prefixEvent_ne_zero hν k
    have hae : ∀ᵐ ω ∂meanderLaw ν n, ζ ω < ⊤ ∧ ∀ i, -1 ≤ ω i := by
      rw [meanderLaw, conditionedPathLaw_toMeasure _ hpre]
      exact cond_absolutelyContinuous.ae_le ((ae_walkHitting_lt_top_iid_stepLaw μ hm hne).and
        (ae_all_neg_one_le_iid_stepLaw μ))
    have htree := congrArg ProbabilityMeasure.toMeasure
      (map_firstPassagePlaneTree_conditionedPathLaw μ hm hne n)
    change (meanderLaw ν n).map firstPassagePlaneTree = treeAtLeast μ n at htree
    rw [← htree, Measure.map_map (measurable_of_countable _) measurable_firstPassagePlaneTree]
    apply Measure.map_congr
    filter_upwards [hae] with ω hω
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hω.1.ne
    change ((ζ ω).toNat : ℝ) / n = ((firstPassagePlaneTree ω).size : ℝ) / n
    rw [← hk, size_firstPassagePlaneTree hk.symm (fun i _ => hω.2 i)]
    rfl
  intro φ
  have h := theorem30_meander_path_lifetime_proof hν ha 0
    (φ.compContinuous ⟨Prod.snd, continuous_snd⟩)
  change Tendsto (fun n => ∫ x, (φ.compContinuous ⟨Prod.snd, continuous_snd⟩) x
    ∂(meanderLaw ν n).map (F n)) atTop
    (𝓝 (∫ x, (φ.compContinuous ⟨Prod.snd, continuous_snd⟩) x ∂JLaw.map G)) at h
  have htest (n : ℕ) : (∫ x, (φ.compContinuous ⟨Prod.snd, continuous_snd⟩) x
      ∂(meanderLaw ν n).map (F n)) = ∫ x, φ x ∂(meanderLaw ν n).map (Y n) := by
    have hY : Measurable (Y n) := measurable_snd.comp (hF n)
    rw [integral_map (hF n).aemeasurable
      (φ.compContinuous ⟨Prod.snd, continuous_snd⟩).continuous.measurable.aestronglyMeasurable,
      integral_map hY.aemeasurable
        φ.continuous.measurable.aestronglyMeasurable]
    rfl
  rw [integral_map hG.aemeasurable
    (φ.compContinuous ⟨Prod.snd, continuous_snd⟩).continuous.measurable.aestronglyMeasurable] at h
  change Tendsto _ atTop (𝓝 (∫ x, φ x ∂JLaw)) at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [htest, hmap n hn]

theorem transfer_local_height (hμ : Hμ μ L) {Λ : ℝ → ℝ} (hΛ : Slow Λ)
    (hlocal : Weakly (fun n => (treeExact μ n).map (fun t => (Hstar t : ℝ) / Λ n)) expOne) :
    Weakly (fun n => (treeAtLeast μ n).map (fun t => (Hstar t : ℝ) / Λ n)) expOne := by
  let P := tailPlaneTreeLaw μ
  let F (n : ℕ) (t : PlaneTree) := (Hstar t : ℝ) / Λ n
  let G (_ : ℕ) (t : PlaneTree) := (Hstar t : ℝ) / Λ t.size
  let S (n : ℕ) (t : PlaneTree) := (t.size : ℝ) / n
  let RE : ProbabilityMeasure ℝ := ⟨expOne, isProbabilityMeasure_expMeasure one_pos⟩
  let RJ : ProbabilityMeasure ℝ := ⟨JLaw, isProbabilityMeasure_paretoMeasure one_pos one_pos⟩
  let : NullSingletonClass RE.toMeasure := ⟨fun x => by
    change gammaMeasure 1 1 {x} = 0
    rw [gammaMeasure, withDensity_apply _ (measurableSet_singleton x)]
    simp⟩
  let : NullSingletonClass RJ.toMeasure := ⟨fun x => by
    change paretoMeasure 1 1 {x} = 0
    rw [paretoMeasure, withDensity_apply _ (measurableSet_singleton x)]
    simp⟩
  have hG := weakly_actual_size hμ hlocal
  have hS := weakly_tail_size hμ
  have herr (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n => (P n).toMeasure.real {t | ε < dist (F n t) (G n t)}) atTop (𝓝 0) := by
    rw [tendsto_order]
    refine ⟨fun l hl => Eventually.of_forall fun _ => hl.trans_le measureReal_nonneg, ?_⟩
    intro η hη
    obtain ⟨K, hK, hKE, hKJ⟩ := ((eventually_ge_atTop (1 : ℕ)).and
      (((measureReal_Ioi_atTop RE).eventually_lt_const (show 0 < η / 4 by positivity)).and
       ((measureReal_Ioi_atTop RJ).eventually_lt_const (show 0 < η / 4 by positivity)))).exists
    have hKr : 1 ≤ (K : ℝ) := by exact_mod_cast hK
    have hKr0 : 0 < (K : ℝ) := zero_lt_one.trans_le hKr
    have hGE := (weakly_map_Ioi P G RE hG K).eventually_lt_const
      (hKE.trans (by linarith : η / 4 < η / 2))
    have hSJ := (weakly_map_Ioi P S RJ hS K).eventually_lt_const
      (hKJ.trans (by linarith : η / 4 < η / 2))
    obtain ⟨N, hN⟩ := SlowVariation.slow_uniform_convergence hΛ.measurable (fun x hx => (hΛ.pos x hx).le)
      hΛ.variation one_pos hKr (show 0 < ε / (K : ℝ) from div_pos hε hKr0)
    filter_upwards [hGE, hSJ, eventually_sizeGe_ne_zero hlocal,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop N, eventually_gt_atTop (0 : ℕ)]
      with n hGE hSJ hSize hnN hn
    let A := {t : PlaneTree | (K : ℝ) < G n t}
    let B := {t : PlaneTree | (K : ℝ) < S n t}
    let Z := {t : PlaneTree | ¬ n ≤ t.size}
    have hZ : (P n).toMeasure.real Z = 0 := by
      have hz : (P n).toMeasure Z = 0 := ae_iff.mp
        (ae_tailPlaneTreeLaw_sizeGe μ n hSize (finite_ae hμ))
      rw [Measure.real, hz, ENNReal.toReal_zero]
    have hA : (P n).toMeasure.real A < η / 2 := by
      rw [ProbabilityMeasure.toMeasure_map, map_measureReal_apply (measurable_of_countable _)
        measurableSet_Ioi] at hGE
      exact hGE
    have hB : (P n).toMeasure.real B < η / 2 := by
      rw [ProbabilityMeasure.toMeasure_map, map_measureReal_apply (measurable_of_countable _)
        measurableSet_Ioi] at hSJ
      exact hSJ
    have hsub : {t : PlaneTree | ε < dist (F n t) (G n t)} ⊆ A ∪ B ∪ Z := by
      intro t ht
      by_contra! hbad
      simp only [A, B, Z, mem_union, mem_ofPred_eq, not_or, not_lt, not_not] at hbad
      have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have hr : S n t ∈ Icc (1 : ℝ) K :=
        ⟨(one_le_div₀ hnr).mpr (by exact_mod_cast hbad.2), hbad.1.2⟩
      have hsmall := hN n hnN (S n t) hr
      have heq : S n t * n = (t.size : ℝ) := div_mul_cancel₀ _ hnr.ne'
      rw [heq] at hsmall
      have hp : 0 < Λ t.size := hΛ.pos _ (Nat.cast_pos.mpr (hn.trans_le hbad.2))
      have hGpos : 0 ≤ G n t := div_nonneg (Nat.cast_nonneg _) hp.le
      have hdiff : F n t - G n t = G n t * (Λ t.size / Λ n - 1) := by
        dsimp [F, G]
        field_simp [hp.ne', (hΛ.pos _ hnr).ne']
      have hm := mul_lt_mul_of_pos_left hsmall hKr0
      have hle : |F n t - G n t| ≤ (K : ℝ) * |Λ t.size / Λ n - 1| := by
        rw [hdiff, abs_mul, abs_of_nonneg hGpos]
        exact mul_le_mul_of_nonneg_right hbad.1.1 (abs_nonneg _)
      rw [mul_div_cancel₀ _ hKr0.ne'] at hm
      change ε < dist (F n t) (G n t) at ht
      rw [Real.dist_eq] at ht
      exact (not_lt_of_ge (hle.trans hm.le)) ht
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans_lt ?_
    have hsum : (P n).toMeasure.real (A ∪ B ∪ Z) ≤
        (P n).toMeasure.real A + (P n).toMeasure.real B + (P n).toMeasure.real Z :=
      (measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _)
    exact hsum.trans_lt (by linarith)
  have hlim : Tendsto (fun n => (P n).map (G n)) atTop (𝓝 RE) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hG
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability P
      (fun _ => measurable_of_countable _) (fun _ => measurable_of_countable _) herr hlim)

end CriticalCauchyCondensation.Theorem5

module

public import CriticalCauchyCondensation.Defs
public import CriticalCauchyCondensation.Proofs.Corollary32.Coupling
public import CriticalCauchyCondensation.Proofs.Corollary32.Ladder
public import CriticalCauchyCondensation.Proofs.Proposition15
public import CriticalCauchyCondensation.Proofs.Measurability
public import CriticalCauchyCondensation.Proofs.Theorem27
public import BGW.StableTrees.Attraction.TailTransfer
public import BGW.Looptrees.TailTreeMaximum

/-!
# Proof of Corollary 32

The corresponding statement in `CriticalCauchyCondensation.Statements` is proved by
the theorem of this module.
-/

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccCorollary32ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccCorollary32GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccCorollary32MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Corollary32

private theorem rightTail_stepLaw_natCeil (μ : PMF ℕ) {x : ℝ} (_hx : 0 ≤ x) :
    rightTail (stepLaw μ) x = μ.toMeasure.real (Ici (⌈x + 1⌉₊)) := by
  rw [rightTail, measureReal_def, stepLaw, Measure.map_apply (measurable_of_countable _)
    MeasurableSet.of_discrete]
  congr 2
  ext k
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ici]
  constructor
  · intro h
    have hreal : x ≤ (k : ℝ) - 1 := by exact_mod_cast h
    apply Nat.ceil_le.mpr
    linarith
  · intro h
    have hk : ((⌈x + 1⌉₊ : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
    have hle := (Nat.le_ceil (x + 1)).trans hk
    exact_mod_cast (show x ≤ (k : ℝ) - 1 by linarith)


private theorem stepLaw_hx (hμ : Hμ μ L) : HX (stepLaw μ) L := by
  refine ⟨Attraction.stepLaw_lt_neg_one μ, Attraction.integrable_stepLaw hμ.critical,
    Attraction.mean_stepLaw hμ.critical,
    hμ.slow, ?_⟩
  let k : ℝ → ℕ := fun x => ⌈x + 1⌉₊
  have hkTop : Tendsto k atTop atTop := by
    exact tendsto_atTop_mono (f := fun x : ℝ => ⌈x⌉₊) (g := k)
      (fun x : ℝ => Nat.ceil_le_ceil (by linarith)) tendsto_nat_ceil_atTop
  have hkDiv : Tendsto (fun x : ℝ => (k x : ℝ) / x) atTop (𝓝 1) := by
    have hinv : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := by
      simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
    have h := (tendsto_nat_ceil_div_atTop (R := ℝ)).add
      hinv
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    dsimp only [k]
    rw [Nat.ceil_add_one hx]
    push_cast
    ring
  have hkDiv0 := hkDiv.inv₀ one_ne_zero
  have hLratio := BGW.StableTrees.Attraction.TailTransfer.slow_ratio_tendsto
    hμ.slow.measurable (fun y hy => (hμ.slow.pos y hy).le) hμ.slow.variation one_pos
    tendsto_id hkDiv
  have hcomp := hμ.tail.comp hkTop
  have hextra := hLratio.div hkDiv one_ne_zero
  have hprod := hcomp.mul hextra
  rw [one_mul] at hprod
  change Tendsto (fun x : ℝ => rightTail (stepLaw μ) x / (L x / x)) atTop (𝓝 1)
  simp only [div_one] at hprod
  apply hprod.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  simp only [Function.comp_apply, k, id_eq, Pi.div_apply]
  rw [rightTail_stepLaw_natCeil μ (by linarith)]
  have hk0 : ((⌈x + 1⌉₊ : ℕ) : ℝ) ≠ 0 := by positivity
  have hx0 : 0 < x := by linarith
  have hkR : ((⌈x + 1⌉₊ : ℕ) : ℝ) / x * x = ((⌈x + 1⌉₊ : ℕ) : ℝ) := by
    exact div_mul_cancel₀ _ hx0.ne'
  rw [hkR]
  field_simp [hk0, hx0.ne', (hμ.slow.pos x hx0).ne',
    (hμ.slow.pos (k x) (by dsimp [k]; positivity)).ne']
  exact mul_inv_cancel_right₀ (hμ.slow.pos (k x) (by dsimp [k]; positivity)).ne' _

private theorem mu_one_ne_one (hμ : Hμ μ L) : μ 1 ≠ 1 := by
  intro h1
  have hone : μ.toMeasure ({1} : Set ℕ) = 1 := by
    simpa only [PMF.toMeasure_apply_singleton μ 1 (measurableSet_singleton 1)] using h1
  have hnull (n : ℕ) (hn : 2 ≤ n) : μ.toMeasure (Ici n) = 0 := by
    apply measure_mono_null (t := ({1} : Set ℕ)ᶜ)
    · intro k hk hk1
      have he : k = 1 := mem_singleton_iff.mp hk1
      have hkm : 2 ≤ k := hn.trans hk
      omega
    · exact (prob_compl_eq_zero_iff (measurableSet_singleton 1)).2 hone
  obtain ⟨n, hn, hg⟩ := ((eventually_ge_atTop (2 : ℕ)).and
    (hμ.tail.eventually_const_lt zero_lt_one)).exists
  norm_num [Measure.real, hnull n hn] at hg

private def dropWalk (w : ℕ → ℤ) : Increments := fun i => w (i + 1) - w i

private theorem measurable_dropWalk : Measurable dropWalk :=
  Measurable.of_eval fun i => (measurable_pi_apply (i + 1)).sub (measurable_pi_apply i)

private theorem dropWalk_walkPath (ω : Increments) : dropWalk (W ω) = ω := by
  funext i
  simp only [dropWalk, walkPath_succ]
  ring

private theorem real_map_event {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {M : Measure Ω} {f : Ω → Y} (hf : Measurable f)
    {N : Measure Y} (hlaw : M.map f = N) {S : Set Y}
    (hS : MeasurableSet S) : M.real (f ⁻¹' S) = N.real S := by
  change (M (f ⁻¹' S)).toReal = (N S).toReal
  rw [← hlaw, Measure.map_apply hf hS]

private theorem tendsto_event_of_bad {Ω : Type*} [MeasurableSpace Ω]
    (M : Measure Ω) [IsProbabilityMeasure M] (f g : ℕ → Ω → ℕ) (S : ℕ → Set ℕ)
    (c : ℝ) (hbad : Tendsto (fun n => M.real {ω | f n ω ≠ g n ω}) atTop (𝓝 0))
    (hg : Tendsto (fun n => M.real {ω | g n ω ∈ S n}) atTop (𝓝 c)) :
    Tendsto (fun n => M.real {ω | f n ω ∈ S n}) atTop (𝓝 c) := by
  have hdist : Tendsto (fun n => dist (M.real {ω | f n ω ∈ S n})
      (M.real {ω | g n ω ∈ S n})) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa only [Real.dist_eq, sub_zero, abs_abs] using hbad)
    have hfg : {ω | f n ω ∈ S n} ⊆ {ω | g n ω ∈ S n} ∪ {ω | f n ω ≠ g n ω} := by
      intro ω hω
      by_cases h : f n ω = g n ω
      · exact Or.inl (by simpa only [Set.mem_ofPred_eq, h] using hω)
      · exact Or.inr h
    have hgf : {ω | g n ω ∈ S n} ⊆ {ω | f n ω ∈ S n} ∪ {ω | f n ω ≠ g n ω} := by
      intro ω hω
      by_cases h : f n ω = g n ω
      · exact Or.inl (by simpa only [Set.mem_ofPred_eq, h] using hω)
      · exact Or.inr h
    have h1 := (measureReal_mono (μ := M) hfg (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)
    have h2 := (measureReal_mono (μ := M) hgf (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have hdist_bound (n : ℕ) : dist (M.real {ω | f n ω ∈ S n})
      (M.real {ω | g n ω ∈ S n}) ≤ M.real {ω | f n ω ≠ g n ω} := by
    have hfg : {ω | f n ω ∈ S n} ⊆ {ω | g n ω ∈ S n} ∪ {ω | f n ω ≠ g n ω} := by
      intro ω hω
      by_cases h : f n ω = g n ω
      · exact Or.inl (by simpa only [Set.mem_ofPred_eq, h] using hω)
      · exact Or.inr h
    have hgf : {ω | g n ω ∈ S n} ⊆ {ω | f n ω ∈ S n} ∪ {ω | f n ω ≠ g n ω} := by
      intro ω hω
      by_cases h : f n ω = g n ω
      · exact Or.inl (by simpa only [Set.mem_ofPred_eq, h] using hω)
      · exact Or.inr h
    have h1 := (measureReal_mono (μ := M) hfg (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)
    have h2 := (measureReal_mono (μ := M) hgf (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hg0 := tendsto_iff_dist_tendsto_zero.mp hg
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (by simpa only [zero_add] using hbad.add hg0)
  exact (dist_triangle _ _ _).trans (add_le_add_left (hdist_bound n) _)

private theorem tendsto_tv_event {Y : Type*} [MeasurableSpace Y] {P Q : ℕ → Measure Y}
    (hP : ∀ n, IsProbabilityMeasure (P n)) (hQ : ∀ n, IsProbabilityMeasure (Q n))
    (htv : Tendsto (fun n => tvDist (P n) (Q n)) atTop (𝓝 0))
    (S : ℕ → Set Y) (hS : ∀ n, MeasurableSet (S n)) (c : ℝ)
    (hlim : Tendsto (fun n => (Q n).real (S n)) atTop (𝓝 c)) :
    Tendsto (fun n => (P n).real (S n)) atTop (𝓝 c) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (by simpa only [zero_add] using htv.add (tendsto_iff_dist_tendsto_zero.mp hlim))
  have hv : ENNReal.ofReal |(P n).real (S n) - (Q n).real (S n)| ≤ etvDist (P n) (Q n) := by
    let _ := hP n
    let _ := hQ n
    let V := (P n).toSignedMeasure - (Q n).toSignedMeasure
    rw [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist]
    change _ ≤ V.variation univ
    rw [← Measure.toSignedMeasure_sub_apply (hS n), ← Real.enorm_eq_ofReal_abs]
    exact (V.enorm_measure_le_variation (S n)).trans (measure_mono (subset_univ _))
  let _ := hP n
  let _ := hQ n
  have hv' := ENNReal.toReal_mono (etvDist_ne_top (P n) (Q n)) hv
  rw [ENNReal.toReal_ofReal (abs_nonneg _), ← tvDist, ← Real.dist_eq] at hv'
  calc
    dist ((P n).real (S n)) c ≤ dist ((P n).real (S n)) ((Q n).real (S n)) +
      dist ((Q n).real (S n)) c := dist_triangle _ _ _
    _ ≤ tvDist (P n) (Q n) + dist ((Q n).real (S n)) c := add_le_add_left hv' _

private theorem increment_tv (hν : HX (stepLaw μ) L) :
    let ν := stepLaw μ
    let a := canonicalA ν
    Tendsto (fun n => tvDist (meanderLaw ν n) (threeBlockLaw ν a n)) atTop (𝓝 0) := by
  let ν := stepLaw μ
  let a := canonicalA ν
  have ha : IsNorming ν a := tendsto_mul_tail_tailQuantile ν
    (CauchyFunctionalLimit.indexOneStepLaw hν)
  have h := theorem27_meander_tv_proof hν ha
  apply squeeze_zero (fun _ => tvDist_nonneg) (fun n => ?_) h
  let _ : IsProbabilityMeasure (meanderLaw ν n) := by
    change IsProbabilityMeasure ((conditionedPathLaw ν n).toMeasure)
    infer_instance
  let _ : IsProbabilityMeasure ((meanderLaw ν n).map W) := inferInstance
  let _ : IsProbabilityMeasure (νn ν a n) := isProbabilityMeasure_νn_proof hν ha n
  have hb := BGW.Probability.TotalVariation.tvDist_map_le ((meanderLaw ν n).map W)
    (νn ν a n) dropWalk measurable_dropWalk
  have hleft : ((meanderLaw ν n).map W).map dropWalk = meanderLaw ν n := by
    rw [Measure.map_map measurable_dropWalk measurable_walkPath_fun,
      show dropWalk ∘ W = id from funext dropWalk_walkPath, Measure.map_id]
  have hright : (νn ν a n).map dropWalk = threeBlockLaw ν a n := by
    rw [νn, Measure.map_map measurable_dropWalk measurable_walkPath_fun,
      show dropWalk ∘ W = id from funext dropWalk_walkPath, Measure.map_id]
  rw [hleft, hright] at hb
  exact hb

private theorem treeLaw_eq_meander (hμ : Hμ μ L) (hne : μ 1 ≠ 1) (n : ℕ) :
    (meanderLaw (stepLaw μ) n).map firstPassagePlaneTree = treeAtLeast μ n := by
  have hm : LocallyFinite.offspringMean μ.toMeasure ≤ 1 := by
    rw [LocallyFinite.offspringMean_toMeasure]
    exact le_of_eq hμ.critical
  simpa only [meanderLaw, treeAtLeast, ProbabilityMeasure.toMeasure_map] using
    congrArg ProbabilityMeasure.toMeasure
      (map_firstPassagePlaneTree_conditionedPathLaw μ hm hne n)

private theorem transfer_tree_event (hμ : Hμ μ L) (S : ℕ → Set ℕ)
    (hS : ∀ n, MeasurableSet (S n)) {c : ℝ}
    (hbase : Tendsto (fun n => (walkLaw (stepLaw μ)).real {ω | I n ω ∈ S n})
      atTop (𝓝 c)) :
    Tendsto (fun n => (treeAtLeast μ n).real {t | Ustar t ∈ S n}) atTop (𝓝 c) := by
  let ν := stepLaw μ
  let a := canonicalA ν
  let M := cor32CouplingMeasure ν
  have hν := stepLaw_hx hμ
  have ha : IsNorming ν a := tendsto_mul_tail_tailQuantile ν
    (CauchyFunctionalLimit.indexOneStepLaw hν)
  obtain ⟨X, J, hX, hJ, hXlaw, hJlaw, hbad⟩ := coupling_ustar_ne_tendsto_zero hν ha
  let : IsProbabilityMeasure M := isProbabilityMeasure_cor32Coupling ν
  have hfst : MeasurePreserving Prod.fst M (walkLaw ν) := measurePreserving_cor32_fst ν
  have hg : Tendsto (fun n => M.real {q | I n q.1 ∈ S n}) atTop (𝓝 c) := by
    apply hbase.congr'
    filter_upwards [] with n
    exact (real_map_event hfst.measurable hfst.map_eq
      (measurable_lastWeakLadder n (hS n))).symm
  have hM := tendsto_event_of_bad M
    (fun n q => Ustar (firstPassagePlaneTree (spliceIncrements (I n q.1)
      (cor32ReversePrefix (I n q.1) q.1) (X n q.2.1) q.2.2)))
    (fun n q => I n q.1) S c hbad hg
  have hthree : Tendsto (fun n => (threeBlockLaw ν a n).real {ω |
      Ustar (firstPassagePlaneTree ω) ∈ S n}) atTop (𝓝 c) := by
    apply hM.congr'
    filter_upwards [hXlaw] with n hn
    exact real_map_event (measurable_splice_cor32 (hX n))
      (map_splice_eq_threeBlock hν ha (hX n) hn)
      (((measurable_of_countable (fun t : PlaneTree => Ustar t)).comp
        measurable_firstPassagePlaneTree) (hS n))
  have hmeander := tendsto_tv_event
    (fun n => by
      change IsProbabilityMeasure ((conditionedPathLaw ν n).toMeasure)
      infer_instance)
    (fun n => by
      change IsProbabilityMeasure ((cauchyThreeBlockLaw ν a n).toMeasure)
      infer_instance)
    (increment_tv (μ := μ) hν) (fun n =>
      (fun ω => Ustar (firstPassagePlaneTree ω)) ⁻¹' S n) (fun n =>
      ((measurable_of_countable (fun t : PlaneTree => Ustar t)).comp
        measurable_firstPassagePlaneTree) (hS n)) c hthree
  have hne := mu_one_ne_one hμ
  apply hmeander.congr'
  filter_upwards [] with n
  convert
    (real_map_event (S := {t : PlaneTree | Ustar t ∈ S n})
      measurable_firstPassagePlaneTree (treeLaw_eq_meander hμ hne n)
    ((measurable_of_countable (fun t : PlaneTree => Ustar t)) (hS n)))
  ext ω
  rfl

end Corollary32

open Corollary32

/-- Corollary 32 (`cor:U-tail`). -/
theorem corollary32_index_cdf_proof (hμ : Hμ μ L) :
    ∀ x ∈ Ioo (0 : ℝ) 1, Tendsto (fun n : ℕ => (treeAtLeast μ n).real
      {t | ladderScale (stepLaw μ) (Ustar t) / ladderScale (stepLaw μ) n ≤ x}) atTop (𝓝 x) := by
  intro x hx
  let S : ℕ → Set ℕ := fun n => {k |
    ladderScale (stepLaw μ) k / ladderScale (stepLaw μ) n ≤ x}
  have hS (n : ℕ) : MeasurableSet (S n) := by
    apply measurableSet_le
      ((measurable_of_countable fun k : ℕ => ladderScale (stepLaw μ) k).div_const _)
      measurable_const
  simpa only [S, Set.mem_ofPred_eq] using
    transfer_tree_event hμ S hS (by
      simpa only [S, Set.mem_ofPred_eq] using ladder_cdf_discrete (stepLaw_hx hμ) x hx)

/-- Corollary 32 (`cor:U-tail`). -/
theorem corollary32_index_sublinear_proof (hμ : Hμ μ L) :
    InProbabilityZero (treeAtLeast μ) (fun n t => (Ustar t : ℝ) / n) := by
  intro ε hε
  let S : ℕ → Set ℕ := fun n => {k | ε < |(k : ℝ) / n|}
  have hS (n : ℕ) : MeasurableSet (S n) := by
    dsimp [S]
    measurability
  simpa only [S, Set.mem_ofPred_eq] using
    transfer_tree_event hμ S hS (by
      simpa only [S, Set.mem_ofPred_eq] using proposition15_ladder_sublinear_proof (stepLaw_hx hμ) ε hε)

end CriticalCauchyCondensation

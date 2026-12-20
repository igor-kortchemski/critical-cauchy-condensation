module

public import CriticalCauchyCondensation.Defs
import CriticalCauchyCondensation.Proofs.CauchyFunctionalLimit
import CriticalCauchyCondensation.Proofs.Corollary22
import CriticalCauchyCondensation.Proofs.Measurability
import all BGW.Probability.RandomWalk.NegativeDriftHittingTail
import all BGW.StableTrees.IndexOne.LadderTimesAuxCenter
import BGW.MetricMeasure.WeakPerturbation

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccTheorem1DegreeListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTheorem1DegreeGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTheorem1DegreeMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Theorem1

open BGW.Probability.WordStatistics
open BGW.MetricMeasure
open BGW.StableTrees.Attraction.TransformConvergence (centeredScaledWalk_eq_map)

def pathIncrements {n : ℕ} (w : Fin (n + 1) → ℤ) : List ℤ :=
  List.ofFn fun i : Fin n => w i.succ - w i.castSucc

def pathDegree {n : ℕ} (w : Fin (n + 1) → ℤ) : ℕ :=
  listMaxDegree ((pathIncrements w).map fun z => (z + 1).toNat)

theorem pathIncrements_tree (t : PlaneTree) {n : ℕ} (ht : t.size = n) :
    pathIncrements (fun i : Fin (n + 1) => t.lukasiewicz i) = t.increments := by
  subst n
  apply List.ext_getElem (by simp [pathIncrements])
  intro j hj hj'
  simp only [pathIncrements, List.getElem_ofFn, Fin.val_succ, Fin.val_castSucc]
  rw [PlaneTree.lukasiewicz, PlaneTree.lukasiewicz, List.take_succ_eq_append_getElem hj',
    List.sum_append, List.sum_singleton, add_sub_cancel_left]

theorem pathDegree_tree (t : PlaneTree) {n : ℕ} (ht : t.size = n) :
    pathDegree (fun i : Fin (n + 1) => t.lukasiewicz i) = Δ t := by
  change pathDegree _ = listMaxDegree t.degrees
  rw [pathDegree, pathIncrements_tree t ht, PlaneTree.increments,
    List.map_map]
  simp [Function.comp_def]

theorem forcedBridge_length (n : ℕ) (ω : Increments) : (forcedBridge n ω).length = n := by
  by_cases hn : n = 0
  · simp [forcedBridge, hn]
  · simp [forcedBridge, hn]
    omega

theorem pathIncrements_forced (n : ℕ) (ω : Increments) :
    pathIncrements (fun i : Fin (n + 1) => Z n ω i) =
      (forcedBridge n ω).rotate (vervaatIndex (forcedBridge n ω)) := by
  apply List.ext_getElem (by simp [pathIncrements, forcedBridge_length])
  intro j hj hj'
  simp only [pathIncrements, List.getElem_ofFn, Fin.val_succ, Fin.val_castSucc, walkPath_succ,
    add_sub_cancel_left, zIncrements, List.getElem?_eq_getElem hj', Option.getD_some]

theorem pathDegree_forced (n : ℕ) (hn : 0 < n) (ω : Increments) (hg : ω ∈ uniqueForcedJump n)
    (hs : 0 ≤ -W ω (n - 1)) :
    (pathDegree (fun i : Fin (n + 1) => Z n ω i) : ℤ) = -W ω (n - 1) := by
  have hw : forcedBridge n ω =
      List.ofFn (fun i : Fin (n - 1) => ω i) ++ [-1 - W ω (n - 1)] := by
    simp [forcedBridge, hn.ne']
  rw [pathDegree, pathIncrements_forced]
  have hmax : listMaxDegree (((forcedBridge n ω).rotate
      (vervaatIndex (forcedBridge n ω))).map fun z => (z + 1).toNat) =
        (-W ω (n - 1)).toNat := by
    apply le_antisymm
    · apply listMaxDegree_le_of_forall
      intro d hd
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hd
      rw [List.mem_rotate, hw, List.mem_append] at hz
      rcases hz with hz | hz
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
        have hi := hg i.val i.isLt
        omega
      · simp only [List.mem_singleton] at hz
        rw [hz]
        omega
    · apply le_listMaxDegree_of_mem
      have hm : -1 - W ω (n - 1) ∈ (forcedBridge n ω).rotate
          (vervaatIndex (forcedBridge n ω)) := by
        rw [List.mem_rotate, hw]
        simp
      exact List.mem_map.mpr ⟨_, hm, by congr 1; omega⟩
  rw [hmax, Int.toNat_of_nonneg hs]

private theorem walk_at_time_map (n : ℕ) :
    (walkLaw ν).map (fun ω => W ω n) = intWalk ν n := by
  rw [← map_sum_pi_eq_intWalk, ← map_infinitePi_prefix ν n, walkLaw,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext ω
  simp [walkPath, Fin.sum_univ_eq_sum_range]

private theorem neg_centered_block (hν : HX ν L) (ha : IsNorming ν a) :
    Tendsto (fun n => (CauchyFunctionalLimit.blockLaw ν a n (n - 1)).map
      (fun x : ℝ => -x)) atTop
      (𝓝 ((CauchyFunctionalLimit.incrementLaw 1).map
        ((fun x : ℝ => -x)))) := by
  have hfrac : Tendsto (fun n : ℕ => (((n - 1 : ℕ) : ℝ) / n)) atTop (𝓝 (1 : ℝ)) := by
    have H := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).sub
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop)
    refine (show Tendsto (fun n : ℕ => 1 - (n : ℝ)⁻¹) atTop (𝓝 (1 : ℝ)) by simpa using H).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_div, div_self (by positivity : (n : ℝ) ≠ 0)]
    simp [one_div]
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (CauchyFunctionalLimit.tendsto_blockLaw hν ha tendsto_id (t := 1) hfrac) continuous_neg

theorem weakly_neg_walk (hν : HX ν L) (ha : IsNorming ν a) :
    Weakly (fun n => (walkLaw ν).map
      (fun ω => (-(W ω (n - 1) : ℝ) - |b ν a n|) / a n)) maxFluctuationLaw := by
  let R := (CauchyFunctionalLimit.incrementLaw 1).map
    ((fun x : ℝ => -x))
  have hR : (R : Measure ℝ) = maxFluctuationLaw := by
    simp only [R, CauchyFunctionalLimit.incrementLaw, ProbabilityMeasure.toMeasure_map,
      maxFluctuationLaw]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext x
    simp [Function.comp_apply, sub_eq_add_neg, add_comm]
  let M : ProbabilityMeasure Increments := ⟨walkLaw ν, isProbabilityMeasure_walkLaw_proof⟩
  let F (n : ℕ) (ω : Increments) := (-(W ω (n - 1) : ℝ) - |b ν a n|) / a n
  let G (n : ℕ) (ω : Increments) :=
    -(((W ω (n - 1) : ℝ) - ((n - 1 : ℕ) : ℝ) * truncMean ν (a n)) / a n)
  have hF (n : ℕ) : Measurable (F n) :=
    (((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (measurable_walkPath (n - 1))).neg.sub_const _).div_const _
  have hG (n : ℕ) : Measurable (G n) :=
    ((((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (measurable_walkPath (n - 1))).sub_const _).div_const _).neg
  have hmap (n : ℕ) : M.map (G n) =
      (CauchyFunctionalLimit.blockLaw ν a n (n - 1)).map
        ((fun x : ℝ => -x)) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    change (walkLaw ν).map (G n) = (BGW.StableTrees.Attraction.TransformConvergence.centeredScaledWalk
      ν (truncMean ν (a n)) (a n) (n - 1)).map (fun x : ℝ => -x)
    rw [centeredScaledWalk_eq_map, ← walk_at_time_map (ν := ν), Measure.map_map (by fun_prop)
      (by fun_prop), Measure.map_map (by fun_prop) (measurable_walkPath _)]
    rfl
  have hlim : Tendsto (fun n => M.map (G n)) atTop (𝓝 R) :=
    (neg_centered_block hν ha).congr fun n => (hmap n).symm
  have hconv := tendsto_probabilityMap_of_error_probability (fun _ => M) hF hG ?_ hlim
  · rw [← hR]
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv
  · intro ε hε
    apply tendsto_const_nhds.congr'
    have hsmall := CauchyFunctionalLimit.tendsto_step_centering hν ha
    have hb := LadderTimesAux.center_calibration_basic (CauchyFunctionalLimit.indexOneStepLaw hν)
      hν.centered ha
    filter_upwards [eventually_gt_atTop (0 : ℕ), hb,
      (Metric.tendsto_nhds.mp hsmall) ε hε] with n hn hbn hsmall'
    have heq : ∀ ω, dist (F n ω) (G n ω) = |truncMean ν (a n) / a n| := by
      intro ω
      rw [Real.dist_eq]
      dsimp only [F, G]
      rw [abs_of_neg hbn.1, truncCentering, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      congr 1
      ring
    simp only [heq, Real.dist_eq, sub_zero] at hsmall' ⊢
    have hset : {ω : Increments | ε < |truncMean ν (a n) / a n|} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ => not_lt_of_ge hsmall'.le
    rw [hset, measureReal_empty]

theorem weakly_forced_degree (hν : HXLoc ν L) (hx : HX ν L) (ha : IsNorming ν a)
    (hskip : ∀ᵐ ω ∂walkLaw ν, ∀ i, -1 ≤ ω i) :
    Weakly (fun n => (walkLaw ν).map (fun ω =>
      ((pathDegree (fun i : Fin (n + 1) => Z n ω i) : ℝ) - |b ν a n|) / a n))
      maxFluctuationLaw := by
  let M : ProbabilityMeasure Increments := ⟨walkLaw ν, isProbabilityMeasure_walkLaw_proof⟩
  let R : ProbabilityMeasure ℝ := ⟨maxFluctuationLaw, by
    unfold maxFluctuationLaw
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable
      (fun x : ℝ => -x - (1 - Real.eulerMascheroniConstant))).aemeasurable).2 inferInstance⟩
  let G (n : ℕ) (ω : Increments) := (-(W ω (n - 1) : ℝ) - |b ν a n|) / a n
  let F (n : ℕ) (ω : Increments) :=
    ((pathDegree (fun i : Fin (n + 1) => Z n ω i) : ℝ) - |b ν a n|) / a n
  have hF (n : ℕ) : Measurable (F n) :=
    (measurable_of_countable (fun w : Fin (n + 1) → ℤ =>
      ((pathDegree w : ℝ) - |b ν a n|) / a n)).comp (measurable_Z_proof n)
  have hG (n : ℕ) : Measurable (G n) :=
    (((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (measurable_walkPath (n - 1))).neg.sub_const _).div_const _
  have hlim : Tendsto (fun n => M.map (G n)) atTop (𝓝 R) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr (weakly_neg_walk hx ha)
  have H := tendsto_probabilityMap_of_error_probability (fun _ => M) hF hG ?_ hlim
  · exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp H
  · intro ε hε
    let : IsProbabilityMeasure (walkLaw ν) := M.2
    have hbad : Tendsto (fun n => (walkLaw ν).real (uniqueForcedJump n)ᶜ) atTop (𝓝 0) := by
      simpa only [measureReal_compl (Corollary22.measurable_uniqueForcedJump _), probReal_univ,
        sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub (corollary22_forced_jump_proof hν)
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hbad
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hskip] with ω hs hω
    by_contra! h
    have hg : ω ∈ uniqueForcedJump n := by simpa using h
    have hj := hg 0 (by omega)
    have hD := pathDegree_forced n (by omega) ω hg (by have := hs 0; omega)
    have hcast : (pathDegree (fun i : Fin (n + 1) => Z n ω i) : ℝ) =
          -(W ω (n - 1) : ℝ) := by exact_mod_cast hD
    change ε < dist (F n ω) (G n ω) at hω
    simp [F, G, hcast, not_lt_of_ge hε.le] at hω

end Theorem1

end CriticalCauchyCondensation

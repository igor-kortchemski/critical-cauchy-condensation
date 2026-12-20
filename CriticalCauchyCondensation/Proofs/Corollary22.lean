module

public import CriticalCauchyCondensation.Defs
public import CriticalCauchyCondensation.Proofs.Corollary22.Deterministic
import CriticalCauchyCondensation.Proofs.CauchyFunctionalLimit
import BGW.StableTrees.IndexOne.ConcentrationAux
import all BGW.StableTrees.IndexOne.LadderTimesAuxCenter
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Proof of Corollary 22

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
local instance cccCorollary22ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccCorollary22GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccCorollary22MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Corollary22

open BGW.StableTrees.IndexOne.LadderTimesAux

/-- The local atom asymptotic gives the closed-tail formulation of index-one attraction. -/
theorem tail_asymptotic (hν : HXLoc ν L) :
    Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1) := by
  have hlocal : Tendsto (fun k : ℕ => ν.real {z : ℤ | z = (k : ℤ)} /
      (L k / (k : ℝ) ^ 2)) atTop (𝓝 1) := by
    simpa only [Asymptotic, Set.ofPred_eq_eq_singleton] using hν.localMass
  exact nonstrictTail_div_local_tendsto_one ν hν.slow.pos hν.slow.measurable
    hν.slow.variation hlocal

private theorem map_prefix (n : ℕ) :
    (walkLaw ν).map (fun (ω : Increments) (i : Fin n) => ω i) =
      Measure.pi (fun _ : Fin n => ν) :=
  (Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective).trans (Measure.infinitePi_eq_pi _)

/-- The centered walk is negligible at its own centering scale. The rescaling argument is
adapted from `LadderTimesAuxBerger.residual_centered_tail`. -/
private theorem centered_tail (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (walkLaw ν).real
      {ω | ε * absCenter ν a n ≤ |(W ω n : ℝ) - truncCentering ν a n|}) atTop (𝓝 0) := by
  let P : Measure Increments := walkLaw ν
  let : IsProbabilityMeasure P := by dsimp [P, walkLaw]; infer_instance
  let S (n : ℕ) (ω : Increments) := ∑ i : Fin n, (ω i : ℝ)
  let X (n : ℕ) (ω : Increments) := (S n ω - truncCentering ν a n) / a n
  let Zeta (y : ℝ) := y + (1 - Real.eulerMascheroniConstant)
  let B := absCenter ν a
  have hcast : Measurable (fun z : ℤ => (z : ℝ)) := measurable_of_countable _
  have hS (n : ℕ) : Measurable (S n) :=
    Finset.measurable_fun_sum _ fun i _ => hcast.comp (measurable_pi_apply _)
  have hX (n : ℕ) : Measurable (X n) := ((hS n).sub_const _).div_const _
  have hdist : TendstoInDistribution X atTop Zeta (fun _ => P) stableLawOne := by
    apply (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun n => (hX n).aemeasurable) (show AEMeasurable Zeta stableLawOne from
        (continuous_id.add continuous_const).measurable.aemeasurable)).2
    intro f
    apply (tendsto_pi_sum_truncCentering ν hν ha f).congr'
    filter_upwards [] with n
    have hm : Measurable (fun (ω : Increments) (i : Fin n) => ω i) :=
      Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)
    rw [← map_prefix (ν := ν) n]
    exact integral_map hm.aemeasurable (measurable_of_countable _).aestronglyMeasurable
  have hr := a_div_absCenter hν hmean ha
  have hrMeasure : TendstoInMeasure P (fun n (_ : Increments) => a n / B n)
      atTop (fun _ => (0 : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => hr)
  have hscaled := hdist.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.2 * p.1) (by fun_prop)
    hrMeasure (fun _ => aemeasurable_const)
  let A : Set ℝ := {x | ε ≤ |x|}
  have hA : IsClosed A := isClosed_le continuous_const continuous_abs
  have hA0 : (0 : ℝ) ∉ A := by simpa [A] using hε.not_ge
  have hlim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hscaled.tendsto
    (E := A) (by
      change (Measure.map (fun y => (0 : ℝ) * Zeta y) stableLawOne) (frontier A) = 0
      simp only [zero_mul, Measure.map_const, measure_univ, one_smul]
      rw [Measure.dirac_apply' _ measurableSet_frontier,
        indicator_of_notMem (fun h => hA0 (hA.frontier_subset h))])
  change Tendsto (fun n => (P.map (fun ω => a n / B n * X n ω)) A) atTop
    (𝓝 ((Measure.map (fun y : ℝ => (0 : ℝ) * Zeta y) (stableLawOne : Measure ℝ)) A)) at hlim
  simp only [zero_mul, Measure.map_const, measure_univ, one_smul, Measure.dirac_apply' _ hA.measurableSet,
    indicator_of_notMem hA0] at hlim
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  simp only [ENNReal.toReal_zero, Function.comp_def] at ht
  apply ht.congr'
  filter_upwards [(hν.tendsto_scale_atTop ha).eventually_gt_atTop 0,
    (absCenter_atTop hν hmean ha).eventually_gt_atTop 0] with n han hBn
  have hfun : Measurable (fun ω => a n / B n * X n ω) := measurable_const.mul (hX n)
  rw [measureReal_def, Measure.map_apply hfun hA.measurableSet, ← measureReal_def]
  congr 1
  ext ω
  have hSn : S n ω = (W ω n : ℝ) := by
    change (∑ i : Fin n, (ω i : ℝ)) = ((∑ i ∈ Finset.range n, ω i : ℤ) : ℝ)
    rw [Int.cast_sum]
    exact Fin.sum_univ_eq_sum_range (fun i => (ω i : ℝ)) n
  change ε ≤ |a n / B n * X n ω| ↔
    ε * absCenter ν a n ≤ |(W ω n : ℝ) - truncCentering ν a n|
  change 0 < B n at hBn
  have he : a n / B n * X n ω = (S n ω - truncCentering ν a n) / B n := by
    dsimp [X]
    rw [div_mul_div_comm, mul_comm (a n), mul_div_mul_right _ _ han.ne']
  rw [he, hSn, abs_div, abs_of_pos hBn, le_div_iff₀ hBn]

/-- Above a positive fraction of the centering scale, the union bound vanishes. -/
private theorem large_jump_bound (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0) (ha : IsNorming ν a) :
    Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (absCenter ν a n / 2)) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro q hq
    exact Eventually.of_forall fun n => hq.trans_le (mul_nonneg (Nat.cast_nonneg n)
      measureReal_nonneg)
  · intro q hq
    let K := 2 / q
    have hK : 0 < K := by dsimp [K]; positivity
    have hKq : 1 / K < q := by dsimp [K]; rw [one_div_div]; linarith
    filter_upwards [(a_div_absCenter hν hmean ha).eventually
        (Iio_mem_nhds (show 0 < 1 / (2 * K) by positivity)),
      (absCenter_atTop hν hmean ha).eventually_gt_atTop 0,
      (hν.tendsto_rescaled_tail ha hK).eventually (Iio_mem_nhds hKq)]
      with n hsmall hB htail
    have hsmall' : a n / absCenter ν a n < 1 / (2 * K) := hsmall
    have hcompare : K * a n ≤ absCenter ν a n / 2 := by
      have hh := (div_lt_div_iff₀ hB (show 0 < 2 * K by positivity)).mp hsmall'
      linarith
    exact (mul_le_mul_of_nonneg_left (rightTail_antitone hcompare) (Nat.cast_nonneg n)).trans_lt
      htail

private theorem coord_tail (i : ℕ) (c : ℝ) :
    (walkLaw ν).real {ω | c ≤ (ω i : ℝ)} = rightTail ν c := by
  change (walkLaw ν).real ((Function.eval i) ⁻¹' {z : ℤ | c ≤ (z : ℝ)}) = _
  rw [measureReal_def, ← Measure.map_apply (measurable_pi_apply i) MeasurableSet.of_discrete,
    walkLaw, Measure.infinitePi_map_eval]
  rfl

theorem measurable_uniqueForcedJump (n : ℕ) :
    MeasurableSet (uniqueForcedJump n) := by
  have he : uniqueForcedJump n =
      ⋂ i : Fin (n - 1), {ω | ω i < -1 - W ω (n - 1)} := by
    ext ω
    simp [uniqueForcedJump, Fin.forall_iff]
  rw [he]
  exact MeasurableSet.iInter fun i =>
    measurableSet_lt (measurable_pi_apply i.val) (measurable_const.sub (measurable_walkPath _))

end Corollary22

open Corollary22 BGW.StableTrees.IndexOne.LadderTimesAux

/-- Corollary 22 (`cor:timereversal`). -/
theorem corollary22_forced_jump_proof (hν : HXLoc ν L) :
    Tendsto (fun n => (walkLaw ν).real (uniqueForcedJump n)) atTop (𝓝 1) := by
  let : IsProbabilityMeasure (walkLaw ν) := by unfold walkLaw; infer_instance
  have hi := CauchyFunctionalLimit.indexOneStepLaw
    (⟨hν.skipFree, hν.integrable, hν.centered, hν.slow, tail_asymptotic hν⟩ : HX ν L)
  let a := canonicalA ν
  have ha : IsNorming ν a := tendsto_mul_tail_tailQuantile ν hi
  let B := absCenter ν a
  let D (m : ℕ) : Set Increments :=
    {ω | (1 / 4 : ℝ) * B m ≤ |(W ω m : ℝ) - b ν a m|}
  let J (m : ℕ) : Set Increments := ⋃ i : Fin m, {ω | B m / 2 ≤ (ω i : ℝ)}
  have hd : Tendsto (fun m => (walkLaw ν).real (D m)) atTop (𝓝 0) :=
    centered_tail hi hν.centered ha (by norm_num)
  have hj (m : ℕ) : (walkLaw ν).real (J m) ≤ (m : ℝ) * rightTail ν (B m / 2) := by
    apply (measureReal_iUnion_fintype_le _).trans
    simp only [coord_tail, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_rfl
  have hsum' := hd.add (large_jump_bound hi hν.centered ha)
  have hsum : Tendsto (fun n : ℕ => (walkLaw ν).real (D (n - 1)) +
      ((n - 1 : ℕ) : ℝ) * rightTail ν (B (n - 1) / 2)) atTop (𝓝 0) := by
    simpa only [zero_add, Function.comp_apply, Function.comp_def, B] using hsum'.comp (tendsto_sub_atTop_nat 1)
  have hbad : Tendsto (fun n => (walkLaw ν).real (uniqueForcedJump n)ᶜ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    · exact Eventually.of_forall fun _ => measureReal_nonneg
    · have hcal := (tendsto_sub_atTop_nat 1).eventually
        (center_calibration_basic hi hν.centered ha)
      have hB := (tendsto_sub_atTop_nat 1).eventually
        ((absCenter_atTop hi hν.centered ha).eventually_gt_atTop 4)
      filter_upwards [hcal, hB] with n hc hB
      have hsub : (uniqueForcedJump n)ᶜ ⊆ D (n - 1) ∪ J (n - 1) := by
        intro ω hω
        by_contra hgood
        have hnD : ω ∉ D (n - 1) := fun h => hgood (Or.inl h)
        have hnJ : ω ∉ J (n - 1) := fun h => hgood (Or.inr h)
        apply hω
        intro i hi
        have hlarge : (ω i : ℝ) < B (n - 1) / 2 := by
          apply lt_of_not_ge
          intro h
          exact hnJ (mem_iUnion.mpr ⟨⟨i, hi⟩, h⟩)
        have hd' : |(W ω (n - 1) : ℝ) - b ν a (n - 1)| < (1 / 4 : ℝ) * B (n - 1) :=
          lt_of_not_ge hnD
        have he : B (n - 1) = -b ν a (n - 1) := abs_of_neg hc.1
        have hlt : (ω i : ℝ) < -1 - (W ω (n - 1) : ℝ) := by
          linarith only [hlarge, (abs_lt.mp hd').2, he, hB]
        exact_mod_cast hlt
      exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
        (add_le_add_right (hj (n - 1)) _))
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hbad
  rw [sub_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun n => by
    change 1 - (walkLaw ν).real (uniqueForcedJump n)ᶜ = (walkLaw ν).real (uniqueForcedJump n)
    rw [measureReal_compl (measurable_uniqueForcedJump n), probReal_univ, sub_sub_cancel]

-- The corrected identity is deterministic, so the distributional hypotheses of the statement are unused.
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
/-- Corollary 22 (`cor:timereversal`). -/
theorem corollary22_reversed_prefix_proof (hν : HXLoc ν L) {n : ℕ} (hn : 0 < n)
    {ω : Increments} (hE : ω ∈ uniqueForcedJump n) :
    Vz n ω = hatI n ω ∧ ∀ i ≤ Vz n ω, Z n ω (Vz n ω) - Z n ω (Vz n ω - i) = hatW n ω i :=
  Corollary22.reversed_prefix hn hE

end CriticalCauchyCondensation

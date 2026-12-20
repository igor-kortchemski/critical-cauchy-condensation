module

public import CriticalCauchyCondensation.Proofs.Corollary14
import CriticalCauchyCondensation.Proofs.Theorem1.Height
import CriticalCauchyCondensation.Proofs.Lemma9
import all BGW.Looptrees.TailTreeMaximum
import all BGW.StableTrees.IndexOne.LadderTimesAuxCenter
import BGW.StableTrees.Attraction.TailTransfer

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccTheorem4HeightListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTheorem4HeightGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTheorem4HeightMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Theorem4

theorem stepHyp (hμ : Hμ μ L) : HX (stepLaw μ) L := by
  refine ⟨Attraction.stepLaw_lt_neg_one μ, Attraction.integrable_stepLaw hμ.critical,
    Attraction.mean_stepLaw hμ.critical, hμ.slow, ?_⟩
  let k (x : ℝ) := ⌈x + 1⌉₊
  have htop : Tendsto k atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
  have hratio : Tendsto (fun x => (k x : ℝ) / x) atTop (𝓝 1) := by
    have h := (tendsto_nat_ceil_div_atTop (R := ℝ)).add (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    dsimp [k]
    rw [Nat.ceil_add_one hx, Nat.cast_add, add_div, Nat.cast_one, one_div]
  have hL := Attraction.TailTransfer.slow_ratio_tendsto hμ.slow.measurable
    (fun x hx => (hμ.slow.pos x hx).le) hμ.slow.variation one_pos tendsto_id hratio
  have h := (hμ.tail.comp htop).mul (hL.div hratio one_ne_zero)
  rw [div_one, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hk : 0 < (k x : ℝ) := by
    dsimp [k]
    exact (by linarith : 0 < x + 1).trans_le (Nat.le_ceil _)
  have he : rightTail (stepLaw μ) x = μ.toMeasure.real (Ici (k x)) := by
    rw [rightTail, Measure.real, stepLaw, Measure.map_apply (measurable_of_countable _)
      MeasurableSet.of_discrete, Measure.real]
    congr 2
    ext j
    simp only [mem_preimage, mem_ofPred_eq, mem_Ici, k, Nat.ceil_le]
    push_cast
    constructor <;> intro hj <;> linarith
  change _ = rightTail (stepLaw μ) x / (L x / x)
  rw [he]
  simp only [Function.comp_apply, Pi.div_apply, id_eq, div_mul_cancel₀ _ hx.ne']
  change ((μ.toMeasure.real (Ici (k x)) / (L (k x) / (k x))) *
    ((L (k x) / L x) / ((k x : ℝ) / x))) = _
  field_simp [hx.ne', hk.ne', (hμ.slow.pos x hx).ne', (hμ.slow.pos _ hk).ne']

theorem offspring_ne_one (hμ : Hμ μ L) : μ 1 ≠ 1 := by
  intro h
  have hone : μ.toMeasure ({1} : Set ℕ) = 1 := by
    simpa only [PMF.toMeasure_apply_singleton μ 1 (measurableSet_singleton 1)] using h
  obtain ⟨m, hm, htail⟩ := ((eventually_ge_atTop (2 : ℕ)).and
    (hμ.tail.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)))).exists
  have hnull : μ.toMeasure (Ici m) = 0 := by
    apply measure_mono_null (t := ({1} : Set ℕ)ᶜ)
    · intro j hj hj1
      have hj' : m ≤ j := hj
      have h1 : j = 1 := mem_singleton_iff.mp hj1
      omega
    · exact (prob_compl_eq_zero_iff (measurableSet_singleton 1)).2 hone
  change 0 < μ.toMeasure.real (Ici m) / (L m / m) at htail
  simp [Measure.real, hnull] at htail

private theorem firstPassage_unconditioned (hμ : Hμ μ L) :
    (walkLaw (stepLaw μ)).map firstPassagePlaneTree = treeLaw μ := by
  have hm : LocallyFinite.offspringMean μ.toMeasure ≤ 1 := by
    rw [LocallyFinite.offspringMean_toMeasure, hμ.critical]
  have hsize : Attraction.sizeGeEvent 0 = Set.univ := by
    ext t
    simp [Attraction.sizeGeEvent]
  have hprefix : prefixEvent 0 = Set.univ := by
    ext ω
    simp [prefixEvent]
  have h := congrArg ProbabilityMeasure.toMeasure
    (map_firstPassagePlaneTree_conditionedPathLaw μ hm (offspring_ne_one hμ) 0)
  rw [ProbabilityMeasure.toMeasure_map, conditionedPathLaw_toMeasure _
    (by rw [hprefix, measure_univ]; exact one_ne_zero), hprefix, cond_univ] at h
  rwa [tailPlaneTreeLaw, ProbabilityMeasure.toMeasure_map,
    DiscreteForest.tailTreeLaw_toMeasure μ 0 (by rw [hsize, measure_univ]; exact one_ne_zero),
    hsize, cond_univ] at h

private theorem survival_lower (hν : HX ν L) (ha : IsNorming ν a) :
    ∀ᶠ n in atTop, 1 / (2 * |b ν a n| ^ 2) ≤ survivalTail ν n := by
  let B n := |b ν a n|
  have hB := LadderTimesAux.absCenter_atTop (CauchyFunctionalLimit.indexOneStepLaw hν)
    hν.centered ha
  have hfactor := corollary14_big_jump_factor_proof hν ha
  change Tendsto (fun n => rightTail ν (B n) / (survivalTail ν n * weakLadderTail ν n))
    atTop (𝓝 1) at hfactor
  filter_upwards [hB.eventually (Theorem1.eventual_tail_lower hν one_pos),
    hB.eventually_gt_atTop 0, hfactor.eventually_lt_const (show (1 : ℝ) < 2 by norm_num),
    hfactor.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with n hlo hb hf hfpos
  change 1 / B n ^ (1 + (1 : ℝ)) ≤ rightTail ν (B n) at hlo
  norm_num only [one_add_one_eq_two, Real.rpow_two] at hlo
  change 0 < rightTail ν (B n) / (survivalTail ν n * weakLadderTail ν n) at hfpos
  have hb' : 0 < B n := hb
  have hS : 0 ≤ survivalTail ν n := measureReal_nonneg
  have hW : 0 ≤ weakLadderTail ν n := measureReal_nonneg
  have hW' : weakLadderTail ν n ≤ 1 := by
    unfold weakLadderTail Measure.real
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr
      (prob_le_one)
  have hd : 0 ≤ survivalTail ν n * weakLadderTail ν n := mul_nonneg hS hW
  have hd' : 0 < survivalTail ν n * weakLadderTail ν n := by
    by_contra! hz
    have hz' := le_antisymm hz hd
    simp [hz'] at hfpos
  have hf' := (div_lt_iff₀ hd').mp hf
  have hmul := mul_le_of_le_one_right hS hW'
  change 1 / (2 * B n ^ 2) ≤ _
  rw [show 1 / (2 * B n ^ 2) = (1 / B n ^ 2) / 2 by ring]
  exact (div_le_iff₀ (by norm_num)).mpr (hlo.trans (hf'.le.trans (by linarith)))

theorem height_small (hμ : Hμ μ L) (ha : IsNorming (stepLaw μ) a)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (treeAtLeast μ n).real {t | ε * |b (stepLaw μ) a n| <
      (t.treeHeight : ℝ)}) atTop (𝓝 0) := by
  let ν := stepLaw μ
  let : IsProbabilityMeasure (walkLaw (stepLaw μ)) := by unfold walkLaw; infer_instance
  let hx := stepHyp hμ
  let B n := |b ν a n|
  let k n := ⌈ε * B n⌉₊
  have hB : Tendsto B atTop atTop :=
    LadderTimesAux.absCenter_atTop (CauchyFunctionalLimit.indexOneStepLaw hx) hx.centered ha
  have hk : Tendsto k atTop atTop :=
    tendsto_nat_ceil_atTop.comp (hB.const_mul_atTop hε)
  have hne := offspring_ne_one hμ
  have hm : LocallyFinite.offspringMean μ.toMeasure ≤ 1 := by
    rw [LocallyFinite.offspringMean_toMeasure, hμ.critical]
  obtain ⟨C, hC, hpoly⟩ := Theorem1.height_polynomial hμ.critical hne hx
  have hlim : Tendsto (fun n => (2 * C / ε ^ 16) / B n ^ 14) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 14 ≠ 0)).comp hB)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hlim
  filter_upwards [hk.eventually hpoly, survival_lower hx ha, hB.eventually_gt_atTop 0]
    with n hpolyN hlow hb
  have hb' : 0 < B n := hb
  let A : Set PlaneTree := {t | ε * B n < (t.treeHeight : ℝ)}
  have hA : MeasurableSet A := (to_countable _).measurableSet
  have hP : (walkLaw ν) (prefixEvent n) ≠ 0 := by
    intro hz
    have hS : survivalTail ν n = 0 := by
      change ((walkLaw ν) (prefixEvent n)).toReal = 0
      rw [hz, ENNReal.toReal_zero]
    rw [hS] at hlow
    exact (not_le_of_gt (by positivity : 0 < 1 / (2 * B n ^ 2))) hlow
  have htr : treeAtLeast μ n = ((walkLaw ν)[|prefixEvent n]).map firstPassagePlaneTree := by
    have he := congrArg ProbabilityMeasure.toMeasure
      (map_firstPassagePlaneTree_conditionedPathLaw μ hm hne n)
    rw [ProbabilityMeasure.toMeasure_map, conditionedPathLaw_toMeasure _ hP] at he
    exact he.symm
  have hheight : (treeAtLeast μ n).real A ≤
      (treeLaw μ).real {t | k n ≤ t.treeHeight} / survivalTail ν n := by
    rw [htr, Measure.real, Measure.map_apply measurable_firstPassagePlaneTree hA,
      cond_apply (measurableSet_prefixEvent n), ENNReal.toReal_mul, ENNReal.toReal_inv,
      survivalTail_eq_measureReal_prefixEvent, div_eq_mul_inv, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr ENNReal.toReal_nonneg)
    rw [← firstPassage_unconditioned hμ, Measure.real,
      Measure.map_apply measurable_firstPassagePlaneTree (to_countable _).measurableSet]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro ω hω
    exact Nat.ceil_le.mpr hω.2.le
  rw [Lemma9.treeLaw_height_eq_survival hμ.critical hne] at hheight
  have hlow' : 0 < 1 / (2 * B n ^ 2) := by positivity
  have hkc : ε * B n ≤ (k n : ℝ) := Nat.le_ceil _
  have hsmall : C / (k n : ℝ) ^ 16 ≤ C / (ε * B n) ^ 16 :=
    div_le_div_of_nonneg_left hC.le (by positivity)
      (pow_le_pow_left₀ (by positivity) hkc 16)
  change (treeAtLeast μ n).real A ≤ _
  calc
    _ ≤ (C / (ε * B n) ^ 16) / survivalTail ν n :=
      hheight.trans (div_le_div_of_nonneg_right (hpolyN.trans hsmall) (hlow'.le.trans hlow))
    _ ≤ (C / (ε * B n) ^ 16) / (1 / (2 * B n ^ 2)) :=
      div_le_div_of_nonneg_left (by positivity) hlow' hlow
    _ = _ := by field_simp

end Theorem4
end CriticalCauchyCondensation

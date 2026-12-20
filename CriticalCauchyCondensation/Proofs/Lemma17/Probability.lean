module

public import CriticalCauchyCondensation.Defs
public import BGW.LocallyFinite.Normalization
public import BGW.LocallyFinite.WalkLaw
public import BGW.StableTrees.IndexOne.LadderTimes
public import BGW.StableTrees.IndexOne.ArmendarizLoulakisAux
public import BGW.StableTrees.OffspringMean
public import BGW.Probability.RandomWalk.NegativeDriftHittingTail
public import Mathlib.Probability.ProductMeasure

import all BGW.LocallyFinite.NongenericAttachedForestAuxProgeny
import all BGW.Looptrees.TailTreeMaximum

/-! Probability transport for Lemma 17: Kemperman's formula and the tail of the
first hitting time. The shifted-PMF construction is adapted from
`BGW.StableTrees.LeafConditioning.ForestLeafTailAux`. -/

public section
noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Function

attribute [local instance] planeTreeMeasurableSpace
local instance cccLemma17ProbabilityListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccLemma17ProbabilityGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccLemma17ProbabilityMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Lemma17

local instance walkLawProbability17 : IsProbabilityMeasure (walkLaw ν) := by
  dsimp [walkLaw]
  infer_instance

open BGW.LocallyFinite
open BGW.StableTrees.Attraction
open BGW.StableTrees.IndexOne.ArmendarizLoulakisAux

/-- The offspring law whose increment law is the given downward-skip-free law. -/
def offspring17 (ν : Measure ℤ) [IsProbabilityMeasure ν] : PMF ℕ :=
  ν.toPMF.map (fun z : ℤ => (z + 1).toNat)

theorem offspring17_stepLaw (hskip : ν (Iio (-1)) = 0) : stepLaw (offspring17 ν) = ν := by
  let g : ℤ → ℕ := fun z => (z + 1).toNat
  let e : ℕ → ℤ := fun k => (k : ℤ) - 1
  rw [offspring17, stepLaw,
    ← PMF.toMeasure_map (fun z : ℤ => (z + 1).toNat) ν.toPMF
      (measurable_of_countable _),
    Measure.toPMF_toMeasure, Measure.map_map (measurable_of_countable _)
      (measurable_of_countable _)]
  conv_rhs => rw [← Measure.map_id (μ := ν)]
  apply Measure.map_congr
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hskip] with z hz
  have hz' : -1 ≤ z := le_of_not_gt hz
  dsimp only [Function.comp_def, g, e]
  change (((z + 1).toNat : ℤ) - 1) = z
  rw [Int.toNat_of_nonneg (by omega)]
  omega

/-- Criticality transfers to the shifted offspring PMF. Adapted from the analogous
`blockOffspring_critical` construction in `ForestLeafTailAux`. -/
theorem offspring17_critical (hskip : ν (Iio (-1)) = 0)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0) : IsCritical (offspring17 ν) := by
  let η := offspring17 ν
  have hstep : stepLaw η = ν := offspring17_stepLaw hskip
  have hsub : Integrable (fun k : ℕ => ((k : ℝ) - 1)) η.toMeasure := by
    rw [← hstep, stepLaw, integrable_map_measure
      (measurable_of_countable _).aestronglyMeasurable
      (measurable_of_countable _).aemeasurable] at hint
    simpa only [Function.comp_def, Int.cast_sub, Int.cast_natCast, Int.cast_one] using hint
  have hnat : Integrable (fun k : ℕ => (k : ℝ)) η.toMeasure := by
    apply (hsub.add (integrable_const (1 : ℝ))).congr
    exact ae_of_all _ fun k => by simp
  have hreal : ∫ k : ℕ, (k : ℝ) ∂η.toMeasure = 1 := by
    have hm := hmean
    rw [← hstep, stepLaw, integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable] at hm
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one] at hm
    rw [integral_sub hnat (integrable_const _), integral_const] at hm
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
      sub_eq_zero] using hm
  have heq : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂η.toMeasure) =
      ENNReal.ofReal (∫ k : ℕ, (k : ℝ) ∂η.toMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal hnat (ae_of_all _ fun k => by positivity)]
    apply lintegral_congr
    intro k
    simp
  apply (isCritical_iff_offspringMean_eq_one η).mpr
  rw [offspringMean, heq, hreal, ENNReal.ofReal_one]

theorem offspring17_zero_ne_zero (hminus : 0 < ν.real {-1}) : offspring17 ν 0 ≠ 0 := by
  intro hz
  have hz' : (offspring17 ν).toMeasure {0} = 0 := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hz]
  have hmap : ν {-1} ≤ (offspring17 ν).toMeasure {0} := by
    rw [offspring17, PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _)
      (measurableSet_singleton _), Measure.toPMF_toMeasure]
    exact measure_mono (by intro z hz; simp only [Set.mem_singleton_iff] at hz; subst z; simp)
  have hne : ν {-1} ≠ 0 := by
    simpa only [measureReal_def, ne_eq, ENNReal.toReal_eq_zero_iff, measure_ne_top ν {-1},
      or_false] using hminus.ne'
  exact hne (le_zero_iff.mp (hmap.trans hz'.le))

theorem offspring17_one_ne_one (hminus : 0 < ν.real {-1}) : offspring17 ν 1 ≠ 1 := by
  have h0 : 0 < (offspring17 ν 0).toReal := ENNReal.toReal_pos
    (offspring17_zero_ne_zero hminus) (PMF.apply_ne_top _ _)
  have hdis : Disjoint ({0} : Set ℕ) {1} := by simp
  have hmass : offspring17 ν 0 + offspring17 ν 1 ≤ 1 := by
    calc
      _ = (offspring17 ν).toMeasure ({0} ∪ {1}) := by
        rw [measure_union hdis (measurableSet_singleton 1),
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0),
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 1)]
      _ ≤ (offspring17 ν).toMeasure Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hreal : (offspring17 ν 0).toReal + (offspring17 ν 1).toReal ≤ 1 := by
    have h := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hmass
    simpa [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] using h
  intro hone
  rw [hone, ENNReal.toReal_one] at hreal
  linarith

private theorem survival_eq_sizeGe (hskip : ν (Iio (-1)) = 0) (n : ℕ) :
    survivalTail ν n = (bienaymeLaw (offspring17 ν).toMeasure).real (sizeGeEvent n) := by
  cases n with
  | zero =>
      simp only [survivalTail_zero]
      have hset : sizeGeEvent 0 = Set.univ := by
        ext T
        simp [sizeGeEvent]
      rw [hset, measureReal_def, measure_univ, ENNReal.toReal_one]
  | succ n =>
      have h := NongenericAttachedForest.survivalTail_eq_sizeGe
        (μ := (offspring17 ν).toMeasure) n
      change survivalTail (stepLaw (offspring17 ν)) (n + 1) = _ at h
      rwa [offspring17_stepLaw hskip] at h

omit [IsProbabilityMeasure ν] in
private theorem survival_eq_le_hitting (n : ℕ) :
    survivalTail ν n = (walkLaw ν).real {ω | (n : ℕ∞) ≤ ζ ω} := by
  change survivalTail ν n = (walkLaw ν).real {ω | (n : ℕ∞) ≤ walkHitting ω}
  rw [survivalTail_eq_measureReal_prefixEvent, walkLaw,
    prefixEvent_eq_le_walkHitting]
  rfl

private theorem hitting_measurableSet (n : ℕ) :
    MeasurableSet {ω : Increments | (n : ℕ∞) ≤ ζ ω} := by
  have h := measurableSet_prefixEvent n
  rw [prefixEvent_eq_le_walkHitting] at h
  exact h

private theorem measurableSet_hitting_eq (k : ℕ) :
    MeasurableSet {ω : Increments | ζ ω = (k : ℕ∞)} := by
  change MeasurableSet (walkHitting ⁻¹' ({(k : ℕ∞)} : Set ℕ∞))
  exact measurable_walkHitting MeasurableSet.of_discrete

/-- At a finite size, the difference of two inclusive tree tails is the exact size mass. -/
theorem walk_excursion_eq_tree_size (hskip : ν (Iio (-1)) = 0) (n : ℕ) :
    (walkLaw ν).real {ω | ζ ω = n} =
      (bienaymeLaw (offspring17 ν).toMeasure).real (sizeEvent n) := by
  have hset : {ω : Increments | ζ ω = n} =
      {ω | (n : ℕ∞) ≤ ζ ω} \ {ω | ((n + 1 : ℕ) : ℕ∞) ≤ ζ ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
    constructor
    · intro h
      rw [h]
      exact ⟨le_rfl, fun hn => by
        have hn' : n + 1 ≤ n := by exact_mod_cast hn
        omega⟩
    · rintro ⟨hlo, hhi⟩
      exact le_antisymm (ENat.lt_natCast_add_one_iff.mp (lt_of_not_ge hhi)) hlo
  have hsub : {ω : Increments | ((n + 1 : ℕ) : ℕ∞) ≤ ζ ω} ⊆
      {ω | (n : ℕ∞) ≤ ζ ω} := by
    intro ω hω
    have hnat : (n : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) := by
      exact_mod_cast Nat.le_succ n
    exact hnat.trans hω
  rw [hset, measureReal_sdiff hsub (hitting_measurableSet (n + 1))
      (measure_ne_top (walkLaw ν) _),
    ← survival_eq_le_hitting n, ← survival_eq_le_hitting (n + 1),
    survival_eq_sizeGe hskip n, survival_eq_sizeGe hskip (n + 1)]
  have htree : sizeGeEvent n \ sizeGeEvent (n + 1) = sizeEvent n := by
    ext T
    by_cases hfin : FiniteVertices T
    · simp only [sizeGeEvent, sizeEvent, Set.mem_sdiff, Set.mem_ofPred_eq, hfin, not_true,
        false_or, true_and]
      omega
    · simp [sizeGeEvent, sizeEvent, hfin]
  have hsubtree : sizeGeEvent (n + 1) ⊆ sizeGeEvent n := by
    intro T hT
    rcases hT with hT | hT
    · exact Or.inl hT
    · exact Or.inr ((Nat.le_succ n).trans hT)
  rw [← htree, measureReal_sdiff hsubtree (DiscreteForest.measurableSet_sizeGeEvent (n + 1))
    (measure_ne_top (bienaymeLaw (offspring17 ν).toMeasure) _)]

/-- Kemperman's formula in real-valued form. -/
theorem kemperman17_real (hskip : ν (Iio (-1)) = 0) (n : ℕ) :
    (n : ℝ) * (walkLaw ν).real {ω | ζ ω = n} = intWalkProb ν n (-1) := by
  let η := offspring17 ν
  have hstep : stepLaw η = ν := offspring17_stepLaw hskip
  have hkem := LocallyFinite.natCast_mul_bienaymeLaw_sizeEvent_eq_pi η.toMeasure n
  have hreal := congrArg ENNReal.toReal hkem
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
  rw [walk_excursion_eq_tree_size hskip]
  change (n : ℝ) * (bienaymeLaw η.toMeasure).real (sizeEvent n) = _
  rw [measureReal_def, hreal]
  unfold intWalkProb
  rw [measureReal_def]
  have hpi : (Measure.pi fun _ : Fin n => η.toMeasure).map
      (fun z (i : Fin n) => (z i : ℤ) - 1) =
      Measure.pi (fun _ : Fin n => stepLaw η) :=
    by
      apply Measure.pi_map_pi (f := fun _ : Fin n => fun z : ℕ => (z : ℤ) - 1)
      intro i
      exact (measurable_of_countable _).aemeasurable
  rw [← hstep, ← map_sum_pi_eq_intWalk (stepLaw η) n, ← hpi]
  rw [Measure.map_apply (f := fun x : Fin n → ℤ => ∑ i, x i) (by fun_prop)
    (MeasurableSet.of_discrete)]
  rw [Measure.map_apply (f := fun (z : Fin n → ℕ) (i : Fin n) => (z i : ℤ) - 1)
    (measurable_of_countable _) (MeasurableSet.of_discrete)]
  have hpre : countBridges n = (fun (z : Fin n → ℕ) (i : Fin n) =>
      (z i : ℤ) - 1) ⁻¹' {z : Fin n → ℤ | ∑ i, z i = -1} := by
    ext z
    simp only [Set.mem_preimage, countBridges, Set.mem_ofPred_eq]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    constructor <;> intro h
    · have h' : (∑ i, (z i : ℤ)) + 1 = (n : ℤ) := by exact_mod_cast h
      omega
    · have h' : (∑ i, (z i : ℤ)) + 1 = (n : ℤ) := by omega
      exact_mod_cast h' 
  change ((Measure.pi fun _ : Fin n => η.toMeasure) (countBridges n)).toReal =
    ((Measure.pi fun _ : Fin n => η.toMeasure) ((fun (z : Fin n → ℕ) (i : Fin n) =>
      (z i : ℤ) - 1) ⁻¹' {z : Fin n → ℤ | ∑ i, z i = -1})).toReal
  rw [← hpre]

/-- Criticality makes the first negative hitting time almost surely finite. -/
theorem ae_hitting17_lt_top (hskip : ν (Iio (-1)) = 0)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0) (hminus : 0 < ν.real {-1}) :
    ∀ᵐ ω ∂(walkLaw ν), ζ ω < ⊤ := by
  have hc := offspring17_critical hskip hint hmean
  have hm : offspringMean (offspring17 ν).toMeasure ≤ 1 := by
    rw [offspringMean_toMeasure, hc]
  rw [walkLaw, ← offspring17_stepLaw hskip]
  exact ae_walkHitting_lt_top_iid_stepLaw (offspring17 ν) hm (offspring17_one_ne_one hminus)

omit [IsProbabilityMeasure ν] in
private theorem hitting_tail_ae (hfin : ∀ᵐ ω ∂(walkLaw ν), ζ ω < ⊤) (n : ℕ) :
    {ω : Increments | (n : ℕ∞) ≤ ζ ω} =ᵐ[walkLaw ν]
      ⋃ j : ℕ, {ω | ζ ω = (n + j : ℕ)} := by
  filter_upwards [hfin] with ω hω
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hω.ne
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  apply propext
  constructor
  · intro hn
    have hnk : n ≤ k := by exact_mod_cast (show (n : ℕ∞) ≤ (k : ℕ∞) by rwa [hk])
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hnk
    exact ⟨j, by rw [← hk]; exact_mod_cast hj⟩
  · rintro ⟨j, hj⟩
    rw [hj]
    exact_mod_cast Nat.le_add_right n j

/-- The survival probability is the tail series of exact hitting masses. -/
theorem survival17_eq_natTail (hfin : ∀ᵐ ω ∂(walkLaw ν), ζ ω < ⊤) (n : ℕ) :
    survivalTail ν n = natTail (fun k : ℕ => (walkLaw ν).real {ω | ζ ω = k}) n := by
  rw [survival_eq_le_hitting, measureReal_congr (hitting_tail_ae hfin n)]
  have hdis : Pairwise (Disjoint on fun j : ℕ => {ω : Increments | ζ ω = (n + j : ℕ)}) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    simp only [Set.mem_ofPred_eq] at hi hj
    rw [hi] at hj
    apply hij
    have hnat : n + i = n + j := by exact_mod_cast hj
    omega
  rw [measureReal_def, measure_iUnion hdis (fun j => measurableSet_hitting_eq (n + j)),
    ENNReal.tsum_toReal_eq (fun j => measure_ne_top (walkLaw ν) _)]
  rfl

/-- Exact hitting masses are summable when hitting is almost surely finite. -/
theorem summable17_excursions (hfin : ∀ᵐ ω ∂(walkLaw ν), ζ ω < ⊤) :
    Summable (fun k : ℕ => (walkLaw ν).real {ω | ζ ω = k}) := by
  let P : Measure Increments := walkLaw ν
  let E : ℕ → Set Increments := fun j => {ω | ζ ω = j}
  have hdis : Pairwise (Disjoint on E) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    change ζ ω = (i : ℕ∞) at hi
    change ζ ω = (j : ℕ∞) at hj
    exact hij (by exact_mod_cast (show (i : ℕ∞) = (j : ℕ∞) from hi.symm.trans hj))
  have hall : (⋃ j, E j) =ᵐ[P] Set.univ := by
    filter_upwards [hfin] with ω hω
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hω.ne
    apply propext
    simp only [Set.mem_univ]
    refine iff_true_intro ?_
    apply Set.mem_iUnion.2
    refine ⟨k, ?_⟩
    change ζ ω = (k : ℕ∞)
    exact hk.symm
  have hsum : (∑' j, P (E j)) = 1 := by
    rw [← measure_iUnion hdis (fun j => by
        dsimp only [E]
        exact measurableSet_hitting_eq j), measure_congr hall, measure_univ]
  apply ENNReal.summable_toReal (f := fun j => P (E j))
  rw [hsum]
  exact ENNReal.one_ne_top

end Lemma17
end CriticalCauchyCondensation

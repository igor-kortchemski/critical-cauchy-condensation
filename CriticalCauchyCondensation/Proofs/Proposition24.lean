module

public import CriticalCauchyCondensation.Proofs.Theorem23
public import CriticalCauchyCondensation.Proofs.Proposition8
public import CriticalCauchyCondensation.Proofs.Measurability
public import BGW.Tree.Height
import CriticalCauchyCondensation.Proofs.CauchyFunctionalLimit
import CriticalCauchyCondensation.Proofs.Corollary22
import all BGW.Looptrees.TailTreeMaximum

/-!
# Proof of Proposition 24

The exact-size tree is transported to the excursion-conditioned walk by the
finite Łukasiewicz coding.  The desired path convergence is then Theorem 23.
-/

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccProposition24ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccProposition24GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccProposition24MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Proposition24

open BGW.StableTrees.Attraction (integrable_stepLaw mean_stepLaw stepLaw_lt_neg_one)
open BGW.StableTrees.Attraction.TailTransfer (slow_ratio_tendsto)

private theorem step_atom (μ : PMF ℕ) (k : ℕ) :
    stepLaw μ {(k : ℤ) - 1} = μ k := by
  rw [stepLaw, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    ← PMF.toMeasure_apply_singleton μ k (measurableSet_singleton _)]
  congr 1
  ext j
  simp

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
  have hs : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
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

-- Adapted from `BGW.StableTrees.IndexOne.DeletedResidual`.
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
  have hzero := atom_neg_one_pos_of_mean_zero (CauchyFunctionalLimit.indexOneStepLaw h) h.centered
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
private theorem treeExact_path (hμ : HμLoc μ L) (n : ℕ) :
    (treeExact μ n).map (treePrefix n) =
      (excursionLaw (stepLaw μ) n).map (fun ω (i : Fin (n + 1)) => W ω i) := by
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

open BGW.LocallyFinite in
private theorem treeExact_ae_size (μ : PMF ℕ) (n : ℕ) :
    ∀ᵐ t ∂treeExact μ n, t.size = n := by
  change ∀ᵐ t ∂sizeConditionedPlaneTreeLaw μ.toMeasure n, t.size = n
  rw [sizeConditionedPlaneTreeLaw_eq_map, ae_map_iff measurable_finiteTreeOrLeaf.aemeasurable
    (Set.to_countable _).measurableSet]
  have h : ∀ᵐ t ∂(bienaymeLaw μ.toMeasure)[|sizeEvent n], t ∈ sizeEvent n := by
    rw [ae_iff, cond_apply (measurableSet_sizeEvent n)]
    change (bienaymeLaw μ.toMeasure (sizeEvent n))⁻¹ *
      bienaymeLaw μ.toMeasure (sizeEvent n ∩ (sizeEvent n)ᶜ) = 0
    simp
  filter_upwards [h] with t ht
  obtain ⟨s, rfl⟩ := (exists_toLocallyFinite_iff t).mpr ht.1
  simpa [finiteTreeOrLeaf_toLocallyFinite] using (toLocallyFinite_mem_sizeEvent_iff s n).mp ht

private theorem walkPathD_eval_natFloor (n : ℕ) (B : ℝ) {w : ℕ → ℤ}
    (hw : w 0 = 0) (T : ℝ≥0) (t : Icc (0 : ℝ) (T : ℝ)) :
    (walkPathD n B w).restrict T t = (w ⌊(n : ℝ) * ((t : ℝ) - 1)⌋₊ : ℝ) / B := by
  let x := (n : ℝ) * ((t : ℝ) - 1)
  change (if ⌊x⌋ < 0 then 0 else (w ⌊x⌋.toNat : ℝ) / B) = _
  rw [← Int.floor_toNat]
  split_ifs with h
  · rw [Int.toNat_of_nonpos h.le, hw, Int.cast_zero, zero_div]
  · rfl

private def prefixPath (n : ℕ) (B : ℝ) (x : Fin (n + 1) → ℤ) : D ((2 : ℝ≥0) : ℝ) ℝ :=
  (walkPathD n B (fun j => x ⟨min j n, Nat.lt_succ_of_le (min_le_right _ _)⟩)).restrict 2

private theorem prefixPath_eq (n : ℕ) (B : ℝ) {w : ℕ → ℤ} (hw : w 0 = 0) :
    prefixPath n B (fun i => w i) = (walkPathD n B w).restrict 2 := by
  ext t
  have ht : (t : ℝ) ≤ 2 := t.2.2
  have hj : ⌊(n : ℝ) * ((t : ℝ) - 1)⌋₊ ≤ n := by
    apply Nat.floor_le_of_le
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith)
  unfold prefixPath
  rw [walkPathD_eval_natFloor n B (by simpa only [min_eq_left (Nat.zero_le n)] using hw),
    walkPathD_eval_natFloor n B hw]
  change (w (min _ n) : ℝ) / B = _
  rw [min_eq_left hj]

private theorem treePosition_zero (t : PlaneTree) : treePosition t 0 = 0 := by
  simp [treePosition, PlaneTree.lukasiewicz]

private theorem tree_path_law (hμ : HμLoc μ L) (n : ℕ) :
    (treeExact μ n).map
      (fun t => (walkPathD n |b (stepLaw μ) a n| (treePosition t)).restrict 2) =
    (excursionLaw (stepLaw μ) n).map
      (fun ω => (walkPathD n |b (stepLaw μ) a n| (W ω)).restrict 2) := by
  let F := prefixPath n |b (stepLaw μ) a n|
  have hF : Measurable F := measurable_of_countable _
  calc
    _ = ((treeExact μ n).map (treePrefix n)).map F := by
      rw [Measure.map_map hF (measurable_of_countable _)]
      apply Measure.map_congr
      filter_upwards [treeExact_ae_size μ n] with t ht
      change _ = F (treePrefix n t)
      symm
      have hp : treePrefix n t = (fun i : Fin (n + 1) => treePosition t i) := by
        funext i
        simp [treePrefix, treePosition, ht, Nat.le_of_lt_succ i.isLt]
      rw [hp]
      exact prefixPath_eq n _ (treePosition_zero t)
    _ = ((excursionLaw (stepLaw μ) n).map
        (fun ω (i : Fin (n + 1)) => W ω i)).map F := by rw [treeExact_path hμ n]
    _ = _ := by
      have hW : Measurable (fun ω (i : Fin (n + 1)) => W ω i) :=
        Measurable.of_eval fun i => measurable_walkPath i
      rw [Measure.map_map hF hW]
      apply Measure.map_congr
      filter_upwards [] with ω
      exact prefixPath_eq n _ (walkPath_zero _)

end Proposition24

/-- Proposition 24 (`prop:luka-local`). -/
theorem proposition24_tree_path_proof (hμ : HμLoc μ L) (ha : IsNorming (stepLaw μ) a) :
    Weakly (fun n => (treeExact μ n).map
      (fun t => (walkPathD n |b (stepLaw μ) a n| (treePosition t)).restrict 2))
      (Measure.dirac ((descent false 1).restrict 2)) := by
  rw [show (fun n => (treeExact μ n).map
      (fun t => (walkPathD n |b (stepLaw μ) a n| (treePosition t)).restrict 2)) =
      (fun n => (excursionLaw (stepLaw μ) n).map
      (fun ω => (walkPathD n |b (stepLaw μ) a n| (W ω)).restrict 2)) from
    funext (Proposition24.tree_path_law hμ)]
  exact theorem23_excursion_path_proof (Proposition24.hxLoc_of_offspring hμ) ha

end CriticalCauchyCondensation

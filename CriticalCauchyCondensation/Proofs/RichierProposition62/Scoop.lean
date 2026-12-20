module

public import CriticalCauchyCondensation.Proofs.RichierPartition
import BGW.Tree.Tilting
import all BGW.RandomMaps.ScoopLawAuxParity
import all BGW.RandomMaps.ScoopLawAuxPartition

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccScoopListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccScoopGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccScoopMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace RichierProposition62

open BGW.PlaneTree BGW.Multitype.TwoType
open scoped Classical

/-- The partition formula at the free-perimeter fugacity. -/
theorem tilted_diskMass (k : ℕ) :
    ric17FreePerimeterMeasure qStar (1 / 6) (perimeterEvent k) =
      ENNReal.ofReal (RichierPartition.diskCandidate k) := by
  have hz : (6 : ℝ≥0∞) ^ k ≠ 0 := by positivity
  have ht : (6 : ℝ≥0∞) ^ k ≠ ∞ := ENNReal.pow_ne_top (by norm_num)
  apply (ENNReal.mul_right_inj hz ht).mp
  rw [← RichierPartition.diskMeasure_scale, richier_qStar_disk_partition_proof]
  have h6 : (6 : ℝ≥0∞) = ENNReal.ofReal 6 := by norm_num
  rw [h6, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 6),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (6 : ℝ) ^ k)]
  congr 1
  unfold RichierPartition.diskCandidate RichierPartition.diskTerm
  push_cast
  have h₁ : ((k : ℝ) + 1 / 2) ≠ 0 := by positivity
  have h₃ : ((k : ℝ) + 3 / 2) ≠ 0 := by positivity
  rw [show 2 * (k : ℝ) + 1 = 2 * ((k : ℝ) + 1 / 2) by ring,
    show 2 * (k : ℝ) + 3 = 2 * ((k : ℝ) + 3 / 2) by ring]
  field_simp
  ring

/-- Every positive even-perimeter filling sum is bounded by the corresponding disk sum. -/
theorem fillingPartition_le_diskMass {k : ℕ} (hk : k ≠ 0) :
    fillingPartition qStar (2 * k) ≤ ric17FreePerimeterMeasure qStar 1 (perimeterEvent k) := by
  rw [RichierPartition.diskPartition_eq_tsum hk, fillingPartition]
  let g : (Σ m, BoundaryMap m) → ℝ≥0∞ :=
    fun M => if M.2.perimeter = 2 * k then ↑(fillingWeight qStar M) else 0
  calc
    _ = ∑' F : SimpleFilling (2 * k), g F.1 := by
      apply tsum_congr
      intro F
      simp [g, F.2.2]
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective g

/-- The even-perimeter simple fillings have finite total weight. -/
theorem fillingPartition_even_ne_top {k : ℕ} (hk : k ≠ 0) :
    fillingPartition qStar (2 * k) ≠ ∞ := by
  have h := fillingPartition_le_diskMass hk
  rw [richier_qStar_disk_partition_proof] at h
  exact ne_of_lt (h.trans_lt ENNReal.ofReal_lt_top)

/-- The unnormalized disk cell identity supplied by the scoop decomposition. -/
theorem diskMass_eq_scoopTreeCellMass {k : ℕ} (hk : k ≠ 0) :
    ric17FreePerimeterMeasure qStar 1 (perimeterEvent k) =
      scoopTreeCellMass qStar (2 * k + 1) := by
  rw [RichierPartition.diskPartition_eq_tsum hk]
  let v : ScoopData → ℝ≥0∞ := fun D =>
    if D.1.1.size = 2 * k + 1 then ↑(scoopWeight qStar D) else 0
  let e : {t : ScoopTree | t.1.size = 2 * k + 1} ≃
      {t : PlaneTree | t.size = 2 * k + 1} :=
    ⟨fun t => ⟨t.1.1, t.2⟩, fun t => ⟨⟨t.1, by have ht : t.1.size = 2 * k + 1 := t.2; omega⟩, t.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  calc
    _ = ∑' M : Σ m, BoundaryMap m, v (scoopEquiv M) := by
      apply tsum_congr
      intro M
      have h := (scoopEquiv M).perimeter_glue
      rw [← scoopEquiv_symm_apply, Equiv.symm_apply_apply] at h
      have hp : M.2.perimeter = 2 * k ↔ (scoopEquiv M).1.1.size = 2 * k + 1 := by omega
      simp only [v, hp, ScoopLaw.fillingWeight_eq_scoopEquiv_weight]
    _ = ∑' D, v D := scoopEquiv.tsum_eq v
    _ = ∑' t : ScoopTree, ∑' D : ScoopFibre t, v D.1 :=
      (ENNReal.tsum_fiberwise v (fun D : ScoopData => D.1)).symm
    _ = ∑' t : ScoopTree, if t.1.size = 2 * k + 1 then blackFillingWeight qStar t.1 else 0 := by
      apply tsum_congr
      intro t
      by_cases ht : t.1.size = 2 * k + 1
      · rw [ite_eq_left ht, ← sum_scoopWeight, scoopedTreeWeight]
        apply tsum_congr
        intro D
        simp [v, D.2, ht]
      · simp [v, ht, show ∀ D : ScoopFibre t, D.1.1.1.size ≠ 2 * k + 1 by
          intro D
          simpa only [D.2] using ht]
    _ = ∑' t : {t : ScoopTree | t.1.size = 2 * k + 1}, blackFillingWeight qStar t.1.1 := by
      simpa only [Set.indicator, Set.mem_ofPred_eq] using
        (tsum_subtype {t : ScoopTree | t.1.size = 2 * k + 1}
          (fun t => blackFillingWeight qStar t.1)).symm
    _ = _ := e.tsum_eq (fun t => blackFillingWeight qStar t.1)

/-- Simple-boundary weights are finite at all positive full perimeters. -/
theorem fillingPartition_succ_ne_top (k : ℕ) : fillingPartition qStar (k + 1) ≠ ∞ := by
  by_cases he : Even (k + 1)
  · obtain ⟨j, hj⟩ := he
    rw [show k + 1 = 2 * j by omega]
    exact fillingPartition_even_ne_top (by omega)
  · rw [fillingPartition_eq_zero_of_odd qStar (k + 1) he]
    exact ENNReal.zero_ne_top

/-- Untilted reduced degree weights, with leaf weight one. -/
@[expose] def rawDegree : ℕ → ℝ≥0∞
  | 0 => 1
  | k + 1 => fillingPartition qStar (k + 1)

theorem weight_jsCollapse (t : PlaneTree) :
    PlaneTree.weight rawDegree (jsCollapseEven t) = blackFillingWeight qStar t := by
  let F : ℕ → ℝ≥0∞ := fun k => fillingPartition qStar (k + 1)
  let f : ℕ → ℝ≥0 := fun k => (F k).toNNReal
  have hf (k : ℕ) : (f k : ℝ≥0∞) = F k :=
    ENNReal.coe_toNNReal (fillingPartition_succ_ne_top k)
  have he : rawDegree = fun k => (jsReducedOffspring 1 1 f k : ℝ≥0∞) := by
    funext k
    cases k with
    | zero => simp [rawDegree, jsReducedOffspring]
    | succ k => simpa [rawDegree, jsReducedOffspring, F] using (hf k).symm
  rw [he, ← coe_twoTypeWeight_geometric_jsCollapseEven]
  rw [twoTypeWeight, parityWeights_fst_eq_prod_parityDegrees, ENNReal.coe_mul]
  rw [blackFillingWeight, (whiteBlackProducts_eq_parityWeights F t).2,
    (parityWeightsEN_eq_prod_parityDegrees F (fun _ => 1) t).2]
  simp only [coe_listProdScoopLaw, List.map_map, Function.comp_def]
  change ((parityDegrees t).1.map
      (fun k => ((geometricWeights 1 1 f .even k : ℝ≥0) : ℝ≥0∞))).prod *
    ((parityDegrees t).2.map (fun k => (f k : ℝ≥0∞))).prod =
      ((parityDegrees t).1.map (fun _ => (1 : ℝ≥0∞))).prod * ((parityDegrees t).2.map F).prod
  simp only [geometricWeights, one_pow, mul_one, ENNReal.coe_one, hf]


/-- The factor `ρ` per edge converts the disk fugacity to full perimeter. -/
@[expose] def perimeterTilt : ℝ≥0 := NNReal.sqrt (1 / 6)

theorem perimeterTilt_sq : perimeterTilt ^ 2 = 1 / 6 := NNReal.sq_sqrt _

theorem perimeterTilt_pos : 0 < perimeterTilt := by
  rw [perimeterTilt, NNReal.sqrt_pos]
  norm_num

/-- Candidate reduced offspring weights, before proving their normalization. -/
@[expose] def offspringWeight (k : ℕ) : ℝ≥0∞ :=
  (2 / 3 : ℝ≥0∞) * ((3 / 2 : ℝ≥0∞) * perimeterTilt) ^ k * rawDegree k

theorem offspringWeight_odd {k : ℕ} (hk : Odd k) : offspringWeight k = 0 := by
  cases k with
  | zero => simp at hk
  | succ k =>
    rw [offspringWeight, rawDegree, fillingPartition_eq_zero_of_odd _ _ (Nat.not_even_iff_odd.mpr hk), mul_zero]

theorem leafTilt_cancel : (2 / 3 : ℝ≥0∞) * (3 / 2) = 1 :=
  (ENNReal.div_mul_div_cancel (a := 2) (b := 3) (c := 2)
    (by norm_num) (by norm_num)).trans (ENNReal.div_self (by norm_num) (by norm_num))

theorem weight_offspringWeight (t : PlaneTree) :
    PlaneTree.weight offspringWeight t =
      (2 / 3 : ℝ≥0∞) * (perimeterTilt : ℝ≥0∞) ^ (t.size - 1) *
        PlaneTree.weight rawDegree t := by
  unfold offspringWeight
  rw [PlaneTree.weight_tilt, mul_pow]
  have hsize := PlaneTree.size_pos t
  have hp : (2 / 3 : ℝ≥0∞) ^ t.size = (2 / 3 : ℝ≥0∞) * (2 / 3 : ℝ≥0∞) ^ (t.size - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hp, mul_assoc (2 / 3 : ℝ≥0∞), ← mul_assoc ((2 / 3 : ℝ≥0∞) ^ _), ← mul_pow]
  rw [leafTilt_cancel, one_pow, one_mul]

/-- The finite-tree size cell for the candidate weights. -/
@[expose] def sizeMass (n : ℕ) : ℝ≥0∞ :=
  ∑' t : {t : PlaneTree | t.size = n}, PlaneTree.weight offspringWeight t.1

theorem sizeMass_odd (k : ℕ) :
    sizeMass (2 * k + 1) = ENNReal.ofReal (2 * RichierPartition.diskTerm k) := by
  let n := 2 * k + 1
  let e : {t : PlaneTree | t.size = n} ≃ {t : PlaneTree | t.size = n} :=
    jsCollapseEquiv.subtypeEquiv fun t => by
      change t.size = n ↔ (jsCollapseEven t).size = n
      simp only [size_jsCollapseEven]
  have hpow : (perimeterTilt : ℝ≥0∞) ^ (n - 1) = (1 / 6 : ℝ≥0∞) ^ k := by
    rw [show n - 1 = 2 * k by simp [n], pow_mul, ← ENNReal.coe_pow, perimeterTilt_sq]
    norm_num
  have hcell : scoopTreeCellMass qStar n =
      ric17FreePerimeterMeasure qStar 1 (perimeterEvent k) := by
    by_cases hk : k = 0
    · subst k
      have ht (t : PlaneTree) (h : t.size = 1) : t = PlaneTree.leaf := by
        cases t with
        | node ts =>
          cases ts with
          | nil => rfl
          | cons u us =>
            simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at h
            have := PlaneTree.size_pos u
            omega
      change (∑' t : {t : PlaneTree | t.size = 1}, blackFillingWeight qStar t.1) = _
      rw [tsum_eq_single (⟨PlaneTree.leaf, PlaneTree.size_leaf⟩ :
        {t : PlaneTree | t.size = 1}), ← weight_jsCollapse, richier_qStar_disk_partition_proof]
      swap
      · intro t hne
        exact (hne (Subtype.ext (ht t.1 t.2))).elim
      change PlaneTree.weight rawDegree (jsCollapseEven PlaneTree.leaf) = _
      rw [show jsCollapseEven PlaneTree.leaf = PlaneTree.leaf from rfl, PlaneTree.weight_leaf,
        rawDegree]
      norm_num
    · exact (diskMass_eq_scoopTreeCellMass hk).symm
  calc
    sizeMass n = ∑' t : {t : PlaneTree | t.size = n},
        PlaneTree.weight offspringWeight (jsCollapseEven t.1) :=
      (e.tsum_eq (fun t => PlaneTree.weight offspringWeight t.1)).symm
    _ = (2 / 3 : ℝ≥0∞) * (1 / 6 : ℝ≥0∞) ^ k * scoopTreeCellMass qStar n := by
      rw [scoopTreeCellMass, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro t
      rw [weight_offspringWeight, size_jsCollapseEven, show t.1.size = n from t.2, hpow,
        weight_jsCollapse]
    _ = _ := by
      rw [hcell, RichierPartition.diskMeasure_scale, mul_assoc (2 / 3 : ℝ≥0∞), ← mul_assoc ((1 / 6 : ℝ≥0∞) ^ k),
        ← mul_pow]
      have hcancel : (1 / 6 : ℝ≥0∞) * 6 = 1 :=
        ENNReal.div_mul_cancel (by norm_num) (by norm_num)
      rw [hcancel, one_pow, one_mul, tilted_diskMass]
      have h : ENNReal.ofReal (2 / 3) = (2 / 3 : ℝ≥0∞) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]
        norm_num
      rw [← h, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      congr 1
      unfold RichierPartition.diskCandidate
      ring

theorem sizeMass_even (k : ℕ) : sizeMass (2 * k) = 0 := by
  rw [sizeMass]
  apply ENNReal.tsum_eq_zero.mpr
  intro t
  by_contra ht
  have he : ∀ d ∈ t.1.degrees, Even d := by
    intro d hd
    by_contra hd'
    exact (PlaneTree.weight_ne_zero_iff _ _ |>.mp ht d hd)
      (offspringWeight_odd (Nat.not_even_iff_odd.mp hd'))
  have hsum : ∀ l : List ℕ, (∀ d ∈ l, Even d) → Even l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons d l ih =>
      intro h
      rw [List.sum_cons]
      exact (h d (by simp)).add (ih fun i hi => h i (by simp [hi]))
  obtain ⟨j, hj⟩ := hsum _ he
  have hs := t.1.sum_degrees_add_one
  have hn : t.1.size = 2 * k := t.2
  omega

end RichierProposition62

end CriticalCauchyCondensation

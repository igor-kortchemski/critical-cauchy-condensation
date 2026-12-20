module

public import CriticalCauchyCondensation.Proofs.RichierPartition.NonBridgeCells

/-! A common reindexing for the full and edge-truncated Tutte sums. -/

public section

noncomputable section

open BGW.RandomMaps MeasureTheory Set
open scoped ENNReal NNReal BigOperators

local instance cccTutteReindexMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation.RichierPartition

/-- A nonzero root deletion produces one merged disk or an ordered pair. -/
abbrev TuttePieces (n : ℕ) := (Σ j : ℕ, PositiveDisk (n + j + 1)) ⊕ BridgePair n

private def rootPartition {n : ℕ} (hn : 0 < n) :
    PositiveNonBridgeRoot n ⊕ PositiveBridge n ≃ PositiveDisk n where
  toFun p :=
    match p with
    | .inl A => ⟨some A.val, A.2.2.1, A.2.2.2⟩
    | .inr A => ⟨some A.val, A.2.2.1, A.2.2.2⟩
  invFun A := by
    classical
    rcases A with ⟨(_ | M), hp, hw⟩
    · exact (show False by change 0 = 2 * n at hp; omega).elim
    · exact if h : BridgeRoot M then .inr ⟨M, h, hp, hw⟩ else .inl ⟨M, h, hp, hw⟩
  left_inv := by
    classical
    rintro (A | A)
    · simp [A.2.1]
    · simp [A.2.1]
  right_inv := by
    classical
    rintro ⟨(_ | M), hp, hw⟩
    · change 0 = 2 * n at hp
      omega
    · by_cases h : BridgeRoot M <;> simp [h]

/-- Reindex the weighted perimeter cell by the two cases of root deletion. -/
def tutteReindex {n : ℕ} (hn : 0 < n) : TuttePieces n ≃ PositiveDisk n :=
  (Equiv.sumCongr
      ((Equiv.sigmaCongrRight (fun _ => (positiveNonBridgeDeleteEquiv hn).symm)).trans
        (nonBridgeStrataEquiv hn))
      (bridgeCellEquiv n)).trans (rootPartition hn)

private def diskCellWeight {n : ℕ} (M : PositiveDisk n) : ℝ≥0∞ :=
  (1 / 6 : ℝ≥0∞) ^ n * (optionalFillingWeight qStar M.val : ℝ≥0∞)

private def budgetMass (B : Set ℕ) (n : ℕ) : ℝ≥0∞ :=
  open Classical in
  ∑' M : PositiveDisk n, if mapEdges M.val ∈ B then diskCellWeight M else 0

private theorem budgetMass_eq_measure (B : Set ℕ) (n : ℕ) :
    budgetMass B n = ric17FreePerimeterMeasure qStar (1 / 6)
      (perimeterEvent n ∩ {M | mapEdges M ∈ B}) := by
  classical
  rw [ScoopLaw.ric17FreePerimeterMeasure_apply_tsum _ _ _ (by trivial)]
  let A : Set OptionalBoundaryMap :=
    {M | fullPerimeter M = 2 * n ∧ optionalFillingWeight qStar M ≠ 0}
  let w (M : OptionalBoundaryMap) := if mapEdges M ∈ B then
    (1 / 6 : ℝ≥0∞) ^ n * (optionalFillingWeight qStar M : ℝ≥0∞) else 0
  change (∑' M : A, w M.val) = _
  rw [tsum_subtype]
  apply tsum_congr
  intro M
  by_cases hp : fullPerimeter M = 2 * n
  · have hpm := (mem_perimeterEvent_iff M n).mpr hp
    have hw : ric17FreePerimeterWeight qStar (1 / 6) M =
        (1 / 6 : ℝ≥0∞) ^ n * (optionalFillingWeight qStar M : ℝ≥0∞) := by
      cases M with
      | none =>
        have hn := (none_mem_perimeterEvent n).mp hpm
        subst n
        simp [ric17FreePerimeterWeight, optionalFillingWeight]
      | some M =>
        have hm := (some_mem_perimeterEvent n M).mp hpm
        have hd : M.2.perimeter / 2 = n := by omega
        simp [hd, ric17FreePerimeterWeight, optionalFillingWeight]
    rw [hw]
    by_cases h0 : optionalFillingWeight qStar M = 0 <;>
      by_cases hB : mapEdges M ∈ B <;> simp [A, w, hp, h0, hpm, hB]
  · have hpm : M ∉ perimeterEvent n := fun h => hp ((mem_perimeterEvent_iff M n).mp h)
    simp [A, hp, hpm]

private theorem budgetMass_univ (n : ℕ) :
    budgetMass Set.univ n = ric17FreePerimeterMeasure qStar (1 / 6) (perimeterEvent n) := by
  rw [budgetMass_eq_measure]
  simp

private theorem budgetMass_Iic (N n : ℕ) :
    budgetMass (Set.Iic N) n = truncatedDiskMass N n := by
  rw [budgetMass_eq_measure, truncatedDiskMass, truncatedEvent]
  rfl

private theorem tutteReindex_nonBridge_val {n : ℕ} (hn : 0 < n)
    (j : ℕ) (M : PositiveDisk (n + j + 1)) :
    (tutteReindex hn (Sum.inl ⟨j, M⟩)).val =
      some ((positiveNonBridgeDeleteEquiv hn).symm M).val.val := by
  change some (nonBridgeStrataEquiv hn ⟨j, (positiveNonBridgeDeleteEquiv hn).symm M⟩).val = _
  rw [nonBridgeStrataEquiv_val]

private theorem tutteReindex_bridge_val {n : ℕ} (hn : 0 < n) (p : BridgePair n) :
    (tutteReindex hn (Sum.inr p)).val = some (bridgeCellEquiv n p).val := by rfl

private theorem diskTerm_ennreal (j : ℕ) :
    ENNReal.ofReal (diskTerm j) = (qStar (j + 2) : ℝ≥0∞) * 6 ^ (j + 1) := by
  rw [← qStar_scaled, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_pow (by norm_num)]
  simp

private theorem tutte_nonBridge_weight {n : ℕ} (hn : 0 < n)
    (j : ℕ) (M : PositiveDisk (n + j + 1)) :
    diskCellWeight (tutteReindex hn (Sum.inl ⟨j, M⟩)) =
      ENNReal.ofReal (diskTerm j) * diskCellWeight M := by
  let A : PositiveNonBridge n j := (positiveNonBridgeDeleteEquiv hn).symm M
  have hw := positiveNonBridgeDeleteEquiv_weight hn A
  change fillingWeight qStar A.val.val = _ at hw
  have hA : positiveNonBridgeDeleteEquiv hn A = M := (positiveNonBridgeDeleteEquiv hn).apply_symm_apply M
  rw [hA] at hw
  unfold diskCellWeight
  have hpow : (1 / 6 : ℝ≥0∞) ^ (n + j + 1) =
      (1 / 6 : ℝ≥0∞) ^ n * (1 / 6 : ℝ≥0∞) ^ (j + 1) := by
    rw [show n + j + 1 = n + (j + 1) by omega, pow_add]
  rw [tutteReindex_nonBridge_val, optionalFillingWeight, hw, ENNReal.coe_mul, diskTerm_ennreal, hpow]
  have hInv : (6 : ℝ≥0∞) ^ (j + 1) * (1 / 6 : ℝ≥0∞) ^ (j + 1) = 1 := by
    rw [← mul_pow, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  calc
    _ = (qStar (j + 2) : ℝ≥0∞) *
        ((6 ^ (j + 1) * (1 / 6 : ℝ≥0∞) ^ (j + 1)) *
          ((1 / 6 : ℝ≥0∞) ^ n * (optionalFillingWeight qStar M.val : ℝ≥0∞))) := by rw [hInv, one_mul]; ring
    _ = _ := by ring

private theorem tutte_bridge_weight {n : ℕ} (hn : 0 < n) (p : BridgePair n) :
    diskCellWeight (tutteReindex hn (Sum.inr p)) =
      (1 / 6 : ℝ≥0∞) * (diskCellWeight p.2.1 * diskCellWeight p.2.2) := by
  have hi := p.1.isLt
  have he : n = (p.1.val + (n - 1 - p.1.val)) + 1 := by omega
  unfold diskCellWeight
  rw [tutteReindex_bridge_val, optionalFillingWeight, bridgeCell_weight, ENNReal.coe_mul]
  have hpow : (1 / 6 : ℝ≥0∞) ^ n =
      ((1 / 6 : ℝ≥0∞) ^ p.1.val * (1 / 6 : ℝ≥0∞) ^ (n - 1 - p.1.val)) * (1 / 6) := by
    rw [← pow_add, ← pow_succ, ← he]
  nth_rw 1 [hpow]
  ring

private theorem tutte_nonBridge_edges {n : ℕ} (hn : 0 < n)
    (j : ℕ) (M : PositiveDisk (n + j + 1)) :
    mapEdges (tutteReindex hn (Sum.inl ⟨j, M⟩)).val = mapEdges M.val + 1 := by
  rw [tutteReindex_nonBridge_val]
  let A : PositiveNonBridge n j := (positiveNonBridgeDeleteEquiv hn).symm M
  have he := positiveNonBridgeDeleteEquiv_edges hn A
  have hA : positiveNonBridgeDeleteEquiv hn A = M := (positiveNonBridgeDeleteEquiv hn).apply_symm_apply M
  rw [hA] at he
  exact he.symm

private theorem tutte_bridge_edges {n : ℕ} (hn : 0 < n) (p : BridgePair n) :
    mapEdges (tutteReindex hn (Sum.inr p)).val =
      mapEdges p.2.1.val + mapEdges p.2.2.val + 1 := by
  rw [tutteReindex_bridge_val]
  exact bridgeCell_edges p

private noncomputable def pieceWeight (B : Set ℕ) (n : ℕ) : TuttePieces n → ℝ≥0∞ :=
  open Classical in
  Sum.elim
    (fun p => ENNReal.ofReal (diskTerm p.1) *
      (if mapEdges p.2.val ∈ B then diskCellWeight p.2 else 0))
    (fun p => (1 / 6 : ℝ≥0∞) *
      ((if mapEdges p.2.1.val ∈ B then diskCellWeight p.2.1 else 0) *
        (if mapEdges p.2.2.val ∈ B then diskCellWeight p.2.2 else 0)))

private theorem tsum_pieceWeight (B : Set ℕ) (n : ℕ) :
    (∑' P : TuttePieces n, pieceWeight B n P) = scaledTutteStep (budgetMass B) n := by
  classical
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  change ((∑' p : Σ j, PositiveDisk (n + j + 1),
    ENNReal.ofReal (diskTerm p.1) * (if mapEdges p.2.val ∈ B then diskCellWeight p.2 else 0)) +
    ∑' p : BridgePair n, (1 / 6 : ℝ≥0∞) *
      ((if mapEdges p.2.1.val ∈ B then diskCellWeight p.2.1 else 0) *
        (if mapEdges p.2.2.val ∈ B then diskCellWeight p.2.2 else 0))) = _
  rw [ENNReal.tsum_sigma', ENNReal.tsum_mul_left, ENNReal.tsum_sigma']
  unfold scaledTutteStep budgetMass
  congr 1
  · apply tsum_congr
    intro j
    change (∑' M : PositiveDisk (n + j + 1),
      ENNReal.ofReal (diskTerm j) *
        (if mapEdges M.val ∈ B then diskCellWeight M else 0)) = _
    rw [ENNReal.tsum_mul_left]
  · congr 1
    rw [tsum_fintype, Finset.sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right]

private theorem budgetMass_univ_tutte {n : ℕ} (hn : 0 < n) :
    budgetMass Set.univ n = scaledTutteStep (budgetMass Set.univ) n := by
  classical
  rw [← tsum_pieceWeight]
  change (∑' M : PositiveDisk n, _) = _
  rw [← (tutteReindex hn).tsum_eq]
  apply tsum_congr
  rintro (⟨j, M⟩ | p)
  · simpa only [pieceWeight, Sum.elim_inl, mem_univ, ite_true] using tutte_nonBridge_weight hn j M
  · simpa only [pieceWeight, Sum.elim_inr, mem_univ, ite_true] using tutte_bridge_weight hn p

private theorem budgetMass_Iic_tutte (N : ℕ) {n : ℕ} (hn : 0 < n) :
    budgetMass (Set.Iic (N + 1)) n ≤ scaledTutteStep (budgetMass (Set.Iic N)) n := by
  classical
  rw [← tsum_pieceWeight]
  change (∑' M : PositiveDisk n, _) ≤ _
  rw [← (tutteReindex hn).tsum_eq]
  apply ENNReal.tsum_le_tsum
  rintro (⟨j, M⟩ | p)
  · simp only [mem_Iic]
    change (if mapEdges (tutteReindex hn (Sum.inl ⟨j, M⟩)).val ≤ N + 1 then
      diskCellWeight (tutteReindex hn (Sum.inl ⟨j, M⟩)) else 0) ≤ _
    by_cases hM : mapEdges M.val ≤ N
    · have hp : mapEdges (tutteReindex hn (Sum.inl ⟨j, M⟩)).val ≤ N + 1 := by
        rw [tutte_nonBridge_edges]; omega
      simp only [pieceWeight, Sum.elim_inl, mem_Iic, ite_eq_left hp, ite_eq_left hM,
        tutte_nonBridge_weight hn]
      exact le_rfl
    · have hp : ¬ mapEdges (tutteReindex hn (Sum.inl ⟨j, M⟩)).val ≤ N + 1 := by
        rw [tutte_nonBridge_edges]; omega
      rw [ite_eq_right hp]
      exact zero_le
  · simp only [mem_Iic]
    change (if mapEdges (tutteReindex hn (Sum.inr p)).val ≤ N + 1 then
      diskCellWeight (tutteReindex hn (Sum.inr p)) else 0) ≤ _
    by_cases hp : mapEdges (tutteReindex hn (Sum.inr p)).val ≤ N + 1
    · have he := tutte_bridge_edges hn p
      have hL : mapEdges p.2.1.val ≤ N := by omega
      have hR : mapEdges p.2.2.val ≤ N := by omega
      simp only [pieceWeight, Sum.elim_inr, mem_Iic, ite_eq_left hp, ite_eq_left hL, ite_eq_left hR,
        tutte_bridge_weight hn]
      exact le_rfl
    · rw [ite_eq_right hp]
      exact zero_le

/-- Weighted Tutte recurrence for the scaled free-perimeter measure. -/
theorem actual_scaledTutte {n : ℕ} (hn : 0 < n) :
    scaledTutteStep (fun j => ric17FreePerimeterMeasure qStar (1 / 6) (perimeterEvent j)) n =
      ric17FreePerimeterMeasure qStar (1 / 6) (perimeterEvent n) := by
  simp_rw [← budgetMass_univ]
  exact (budgetMass_univ_tutte hn).symm

/-- Deletion uses one edge, leaving each disk within the previous budget. -/
theorem actual_truncatedTutte (N : ℕ) {n : ℕ} (hn : 0 < n) :
    truncatedDiskMass (N + 1) n ≤ scaledTutteStep (truncatedDiskMass N) n := by
  have hF : budgetMass (Set.Iic N) = truncatedDiskMass N :=
    funext (budgetMass_Iic N)
  simpa only [budgetMass_Iic, hF] using budgetMass_Iic_tutte N hn

end CriticalCauchyCondensation.RichierPartition

module

public import CriticalCauchyCondensation.Defs
public import CriticalCauchyCondensation.Proofs.RichierPartition.Recurrence
import Mathlib.MeasureTheory.Measure.Continuity

/-! Continuity from below and the Tutte upper bound for edge-truncated disk partitions. -/

public section

noncomputable section

open BGW.RandomMaps MeasureTheory Set
open scoped ENNReal NNReal BigOperators

local instance cccTruncationMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation.RichierPartition

/-- Number of edges, with zero edges for the vertex map. -/
@[expose] def mapEdges : OptionalBoundaryMap → ℕ
  | none => 0
  | some M => M.1

/-- A perimeter cell with an edge budget. -/
@[expose] def truncatedEvent (N n : ℕ) : Set OptionalBoundaryMap :=
  perimeterEvent n ∩ {M | mapEdges M ≤ N}

/-- The scaled disk partition restricted to maps with at most `N` edges. -/
@[expose] def truncatedDiskMass (N n : ℕ) : ℝ≥0∞ :=
  ric17FreePerimeterMeasure qStar (1 / 6) (truncatedEvent N n)

theorem truncatedDiskMass_zero_right (N : ℕ) : truncatedDiskMass N 0 = 1 := by
  classical
  have he : truncatedEvent N 0 = {none} := by
    ext M
    rw [truncatedEvent, perimeterEvent_zero]
    cases M <;> simp [mapEdges]
  rw [truncatedDiskMass, he, ric17FreePerimeterMeasure, Measure.sum_smul_dirac_singleton]
  rfl

theorem truncatedDiskMass_zero_left {n : ℕ} (hn : 0 < n) :
    truncatedDiskMass 0 n = 0 := by
  have he : truncatedEvent 0 n = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro (_ | ⟨m, M⟩) ⟨hp, he⟩
    · exact hn.ne' ((none_mem_perimeterEvent n).mp hp)
    · change m ≤ 0 at he
      have hzero : m = 0 := by omega
      subst m
      obtain ⟨R, _⟩ := BoundaryMap.ofRaw_surjective M
      exact Fin.elim0 R.rootDart
  rw [truncatedDiskMass, he, measure_empty]

/-- Every map has finite edge count, so its cell is exhausted by the truncations. -/
theorem iSup_truncatedDiskMass (n : ℕ) :
    (⨆ N : ℕ, truncatedDiskMass N n) =
      ric17FreePerimeterMeasure qStar (1 / 6) (perimeterEvent n) := by
  have hmon : Monotone (fun N => truncatedEvent N n) :=
    fun _ _ h _ hx => ⟨hx.1, le_trans hx.2 h⟩
  have hCover : (⋃ N, truncatedEvent N n) = perimeterEvent n := by
    ext M
    simp only [mem_iUnion, truncatedEvent, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨mapEdges M, h, le_rfl⟩⟩
  unfold truncatedDiskMass
  rw [← hmon.measure_iUnion, hCover]

/-- The factor left from a face of half-degree `j + 2` after rescaling. -/
theorem qStar_scaled (j : ℕ) :
    (qStar (j + 2) : ℝ) * 6 ^ (j + 1) = diskTerm j := by
  rw [qStar, ite_eq_left (by omega : 2 ≤ j + 2), show j + 2 - 1 = j + 1 by omega,
    show 2 * (j + 2) - 3 = 2 * j + 1 by omega, show 2 * (j + 2) - 1 = 2 * j + 3 by omega]
  push_cast
  unfold diskTerm
  push_cast
  have h₁ : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  have h₃ : (2 * (j : ℝ) + 3) ≠ 0 := by positivity
  have h₆ : (6 : ℝ) ^ (j + 1) ≠ 0 := by positivity
  field_simp

/-- One step of the scaled Tutte recurrence, with extended nonnegative coefficients. -/
@[expose] def scaledTutteStep (f : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  (∑' j : ℕ, ENNReal.ofReal (diskTerm j) * f (n + j + 1)) +
  (1 / 6 : ℝ≥0∞) * ∑ i ∈ Finset.range n, f i * f (n - 1 - i)

theorem scaledTutteStep_mono {f g : ℕ → ℝ≥0∞} (h : ∀ n, f n ≤ g n) (n : ℕ) :
    scaledTutteStep f n ≤ scaledTutteStep g n :=
  add_le_add (ENNReal.tsum_le_tsum fun j => mul_le_mul' le_rfl (h (n + j + 1)))
    (mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => mul_le_mul' (h i) (h (n - 1 - i))))

theorem scaledTutteStep_candidate {n : ℕ} (hn : 0 < n) :
    scaledTutteStep (fun k => ENNReal.ofReal (diskCandidate k)) n =
      ENNReal.ofReal (diskCandidate n) := by
  have hnonneg (k : ℕ) : 0 ≤ diskCandidate k := mul_nonneg (by norm_num) (diskTerm_nonneg k)
  have ht := diskCandidate_tutte.2 n hn
  have he : (∑' j : ℕ, diskTerm j * diskCandidate (n + j + 1)) +
      (1 / 6 : ℝ) * (∑ i ∈ Finset.range n, diskCandidate i * diskCandidate (n - 1 - i)) =
      diskCandidate n := by linarith [ht.tsum_eq]
  have hlin (j : ℕ) : 0 ≤ diskTerm j * diskCandidate (n + j + 1) :=
    mul_nonneg (diskTerm_nonneg _) (hnonneg _)
  have hquad (i : ℕ) : 0 ≤ diskCandidate i * diskCandidate (n - 1 - i) :=
    mul_nonneg (hnonneg _) (hnonneg _)
  have h := congrArg ENNReal.ofReal he
  rw [ENNReal.ofReal_add (tsum_nonneg hlin) (mul_nonneg (by norm_num) (Finset.sum_nonneg
    fun i _ => hquad i)), ENNReal.ofReal_tsum_of_nonneg hlin ht.summable,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 6),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hquad i)] at h
  simp_rw [ENNReal.ofReal_mul (diskTerm_nonneg _), ENNReal.ofReal_mul (hnonneg _),
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 6), ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat] at h
  exact h

/-- A root deletion that bounds each edge truncation by the previous Tutte step gives the
finite majorant for the full scaled partition. -/
theorem diskMass_le_candidate_of_truncatedStep
    (hstep : ∀ N n : ℕ, 0 < n →
      truncatedDiskMass (N + 1) n ≤ scaledTutteStep (truncatedDiskMass N) n) (n : ℕ) :
    ric17FreePerimeterMeasure qStar (1 / 6) (perimeterEvent n) ≤
      ENNReal.ofReal (diskCandidate n) := by
  rw [← iSup_truncatedDiskMass]
  apply iSup_le
  intro N
  induction N generalizing n with
  | zero =>
    by_cases hn : n = 0
    · subst n
      simp only [truncatedDiskMass_zero_right, diskCandidate_tutte.1, ENNReal.ofReal_one, le_rfl]
    · rw [truncatedDiskMass_zero_left (Nat.pos_of_ne_zero hn)]
      exact zero_le
  | succ N ih =>
    by_cases hn : n = 0
    · subst n
      simp only [truncatedDiskMass_zero_right, diskCandidate_tutte.1, ENNReal.ofReal_one, le_rfl]
    · have hp := Nat.pos_of_ne_zero hn
      calc
        _ ≤ scaledTutteStep (truncatedDiskMass N) n := hstep N n hp
        _ ≤ scaledTutteStep (fun k => ENNReal.ofReal (diskCandidate k)) n :=
          scaledTutteStep_mono ih n
        _ = _ := scaledTutteStep_candidate hp

/-- Rescaling between the untilted partition and the partition tilted by `1/6`. -/
theorem diskMeasure_scale (n : ℕ) :
    ric17FreePerimeterMeasure qStar 1 (perimeterEvent n) =
      (6 : ℝ≥0∞) ^ n * ric17FreePerimeterMeasure qStar (1 / 6) (perimeterEvent n) := by
  classical
  rw [ScoopLaw.ric17FreePerimeterMeasure_apply_tsum _ _ _ (by trivial),
    ScoopLaw.ric17FreePerimeterMeasure_apply_tsum _ _ _ (by trivial), ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro M
  by_cases hm : M ∈ perimeterEvent n
  · rw [ite_eq_left hm, ite_eq_left hm]
    cases M with
    | none =>
      have hn := (none_mem_perimeterEvent n).mp hm
      subst n
      simp [ric17FreePerimeterWeight]
    | some M =>
      have hp := (some_mem_perimeterEvent n M).mp hm
      have hs : M.2.perimeter / 2 = n := by omega
      simp only [ric17FreePerimeterWeight, hs, ENNReal.coe_one, one_pow, one_mul]
      rw [← mul_assoc, ← mul_pow]
      norm_num [ENNReal.coe_div', ENNReal.mul_inv_cancel]
  · rw [ite_eq_right hm, ite_eq_right hm, mul_zero]

end CriticalCauchyCondensation.RichierPartition

module

public import CriticalCauchyCondensation.Defs
public import CriticalCauchyCondensation.Proofs.RichierPartition.TutteReindex
import BGW.RandomMaps.ScoopBoltzmannTriangulationAuxSums

/-!
# Proof of Richier's formula for the partition function of Boltzmann maps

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
local instance cccRichierPartitionListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccRichierPartitionGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccRichierPartitionMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace RichierPartition

open scoped BigOperators

/-- The perimeter-zero cell consists of the vertex map with weight one. -/
theorem diskPartition_zero :
    ric17FreePerimeterMeasure qStar 1 (perimeterEvent 0) =
      ENNReal.ofReal ((3 / 4 : ℝ) * 6 ^ (0 : ℕ) / (((0 : ℝ) + 3 / 2) * (0 + 1 / 2))) := by
  classical
  rw [perimeterEvent_zero, ric17FreePerimeterMeasure, Measure.sum_smul_dirac_singleton]
  change 1 = ENNReal.ofReal _
  norm_num

/-- At positive perimeter the measure is the sum of the nonexternal face weights. -/
theorem diskPartition_eq_tsum {k : ℕ} (hk : k ≠ 0) :
    ric17FreePerimeterMeasure qStar 1 (perimeterEvent k) =
      ∑' M : (Σ m, BoundaryMap m),
        if M.2.perimeter = 2 * k then (fillingWeight qStar M : ℝ≥0∞) else 0 := by
  classical
  rw [ScoopLaw.ric17FreePerimeterMeasure_apply_tsum _ _ _ (by trivial),
    ScoopBoltzmannTriangulationAux.tsum_option]
  simp only [none_mem_perimeterEvent, hk, ↓reduceIte, zero_add, some_mem_perimeterEvent]
  apply tsum_congr
  intro M
  simp [ric17FreePerimeterWeight]

/-- The finite disk partition as a real number. -/
@[expose] def diskMass (n : ℕ) : ℝ :=
  (ric17FreePerimeterMeasure qStar 1 (perimeterEvent n)).toReal

/-- The disk partition divided by `6^n`. -/
@[expose] def scaledDiskMass (n : ℕ) : ℝ := diskMass n / 6 ^ n

theorem scaledDiskMass_zero : scaledDiskMass 0 = 1 := by
  rw [scaledDiskMass, diskMass, diskPartition_zero]
  norm_num

/-- Transfer the unscaled numerical equation for the actual map sum to Tutte's scaled equation. -/
theorem scaledDiskMass_tutte_of_unscaled
    (hrec : ∀ n : ℕ, 0 < n →
      HasSum (fun j : ℕ => (qStar (j + 2) : ℝ) * diskMass (n + j + 1))
        (diskMass n - ∑ i ∈ Finset.range n, diskMass i * diskMass (n - 1 - i))) :
    SatisfiesTutte scaledDiskMass := by
  refine ⟨scaledDiskMass_zero, fun n hn => ?_⟩
  have hsum := (hrec n hn).mul_left ((6 : ℝ) ^ n)⁻¹
  convert hsum using 1
  · ext j
    have hexp : n + j + 1 = n + (j + 1) := by omega
    unfold scaledDiskMass
    rw [← qStar_scaled j, hexp, pow_add]
    have h₆ : (6 : ℝ) ^ (j + 1) ≠ 0 := by positivity
    field_simp
    rw [pow_add, pow_succ]
    ring
  · have hscale :
        ((6 : ℝ) ^ n)⁻¹ * (∑ i ∈ Finset.range n, diskMass i * diskMass (n - 1 - i)) =
          (1 / 6 : ℝ) * ∑ i ∈ Finset.range n, scaledDiskMass i * scaledDiskMass (n - 1 - i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hpow : (6 : ℝ) ^ n = 6 ^ i * 6 ^ (n - 1 - i) * 6 := by
        rw [← pow_add, ← pow_succ]
        congr 1
        omega
      rw [hpow]
      simp only [scaledDiskMass]
      have h₁ : (6 : ℝ) ^ i ≠ 0 := by positivity
      have h₂ : (6 : ℝ) ^ (n - 1 - i) ≠ 0 := by positivity
      field_simp
    rw [mul_sub, hscale, scaledDiskMass, div_eq_mul_inv, mul_comm ((6 : ℝ) ^ n)⁻¹]

/-- Tutte's recurrence and a finite majorant suffice to identify the disk partition. -/
theorem diskPartition_of_tutte
    (hfinite : ∀ n, ric17FreePerimeterMeasure qStar 1 (perimeterEvent n) ≠ ∞)
    (hbound : ∀ n, scaledDiskMass n ≤ diskCandidate n)
    (hrec : SatisfiesTutte scaledDiskMass) (k : ℕ) :
    ric17FreePerimeterMeasure qStar 1 (perimeterEvent k) =
      ENNReal.ofReal ((3 / 4 : ℝ) * 6^k / (((k : ℝ) + 3/2) * ((k : ℝ) + 1/2))) := by
  have he := congrFun (eq_diskCandidate_of_tutte hrec
    (fun n => div_nonneg ENNReal.toReal_nonneg (by positivity)) hbound) k
  have he' : diskMass k = diskCandidate k * 6 ^ k :=
    (div_eq_iff (by positivity)).mp he
  rw [← ENNReal.ofReal_toReal (hfinite k)]
  change ENNReal.ofReal (diskMass k) = _
  rw [he']
  congr 1
  unfold diskCandidate diskTerm
  push_cast
  have h₁ : ((k : ℝ) + 1 / 2) ≠ 0 := by positivity
  have h₃ : ((k : ℝ) + 3 / 2) ≠ 0 := by positivity
  rw [show 2 * (k : ℝ) + 1 = 2 * ((k : ℝ) + 1 / 2) by ring,
    show 2 * (k : ℝ) + 3 = 2 * ((k : ℝ) + 3 / 2) by ring]
  field_simp
  ring

/-- The two weighted map-sum statements needed from the root-edge decomposition. -/
theorem diskPartition_of_scaledTutte
    (hstep : ∀ N n : ℕ, 0 < n →
      truncatedDiskMass (N + 1) n ≤ scaledTutteStep (truncatedDiskMass N) n)
    (hrec : ∀ n : ℕ, 0 < n →
      scaledTutteStep (fun j => ric17FreePerimeterMeasure qStar (1 / 6) (perimeterEvent j)) n =
        ric17FreePerimeterMeasure qStar (1 / 6) (perimeterEvent n)) (k : ℕ) :
    ric17FreePerimeterMeasure qStar 1 (perimeterEvent k) =
      ENNReal.ofReal ((3 / 4 : ℝ) * 6^k / (((k : ℝ) + 3/2) * ((k : ℝ) + 1/2))) := by
  let f : ℕ → ℝ≥0∞ := fun n => ric17FreePerimeterMeasure qStar (1 / 6) (perimeterEvent n)
  have hbound (n : ℕ) : f n ≤ ENNReal.ofReal (diskCandidate n) :=
    diskMass_le_candidate_of_truncatedStep hstep n
  have hfinite (n : ℕ) : f n ≠ ∞ :=
    ne_of_lt ((hbound n).trans_lt ENNReal.ofReal_lt_top)
  have hreal (n : ℕ) : scaledDiskMass n = (f n).toReal := by
    rw [scaledDiskMass, diskMass, diskMeasure_scale, ENNReal.toReal_mul, ENNReal.toReal_pow]
    change (6 : ℝ≥0∞).toReal ^ n * (f n).toReal / 6 ^ n = _
    rw [show (6 : ℝ≥0∞).toReal = 6 by norm_num]
    field_simp
  have hTutte : SatisfiesTutte scaledDiskMass := by
    refine ⟨scaledDiskMass_zero, fun n hn => ?_⟩
    let l : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (diskTerm j) * f (n + j + 1)
    let w : ℕ → ℝ≥0∞ := fun i => f i * f (n - 1 - i)
    have h := hrec n hn
    change (∑' j, l j) + (1 / 6 : ℝ≥0∞) * ∑ i ∈ Finset.range n, w i = f n at h
    have hlin : (∑' j, l j) ≠ ∞ := by
      intro he
      exact hfinite n (by rw [← h, he, top_add])
    have hquad : (∑ i ∈ Finset.range n, w i) ≠ ∞ :=
      ENNReal.sum_ne_top.mpr (fun i _ => ENNReal.mul_ne_top (hfinite _) (hfinite _))
    have ht := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add hlin (ENNReal.mul_ne_top (by norm_num) hquad),
      ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hlin), ENNReal.toReal_mul,
      ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top (hfinite _) (hfinite _))] at ht
    have hs := ENNReal.hasSum_toReal hlin
    simp only [l, ENNReal.toReal_mul, ENNReal.toReal_ofReal (diskTerm_nonneg _), ← hreal] at hs
    simp only [l, ENNReal.toReal_mul, ENNReal.toReal_ofReal (diskTerm_nonneg _), ← hreal] at ht
    norm_num at ht
    convert hs using 1
    linarith
  apply diskPartition_of_tutte _ _ hTutte k
  · intro n
    rw [diskMeasure_scale]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (hfinite n)
  · intro n
    rw [hreal]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by norm_num) (diskTerm_nonneg n)) (hbound n)

end RichierPartition

/-- Richier, Proposition 6.2. -/
theorem richier_qStar_disk_partition_proof (k : ℕ) :
    ric17FreePerimeterMeasure qStar 1 (perimeterEvent k) =
      ENNReal.ofReal ((3 / 4 : ℝ) * 6^k / (((k : ℝ) + 3/2) * ((k : ℝ) + 1/2))) :=
  RichierPartition.diskPartition_of_scaledTutte
    (fun N _ hn => RichierPartition.actual_truncatedTutte N hn)
    (fun _ hn => RichierPartition.actual_scaledTutte hn) k

end CriticalCauchyCondensation

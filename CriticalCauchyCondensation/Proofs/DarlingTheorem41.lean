module

public import CriticalCauchyCondensation.Defs
import CriticalCauchyCondensation.Proofs.CauchyFunctionalLimit
import all BGW.LocallyFinite.NongenericHeightAuxRenewal
import BGW.StableTrees.IndexOne.LadderTimes
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccDarlingTheorem41ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccDarlingTheorem41GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccDarlingTheorem41MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}

variable [IsProbabilityMeasure ν]

namespace DarlingTheorem41

-- Use the same first-epoch event and deterministic split of the product law as BGW's
-- renewal argument for the total number of records.
open BGW.LocallyFinite.NongenericHeight

local instance walkProbability (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (walkLaw ν) := by
  unfold walkLaw
  infer_instance

-- The finite-epoch characterization also used for Lemma 11.
private theorem epoch_succ_eq (ω : Increments) (i j : ℕ) :
    T ω (i + 1) = j ↔ ∃ k : ℕ, T ω i = k ∧ k < j ∧ W ω k ≤ W ω j ∧
      ∀ l, k < l → l < j → W ω l < W ω k := by
  let S : Set ℕ∞ := {x | ∃ k l : ℕ, (k : ℕ∞) = T ω i ∧ (l : ℕ∞) = x ∧
    k < l ∧ W ω k ≤ W ω l}
  change sInf S = (j : ℕ∞) ↔ _
  constructor
  · intro hj
    have hne : S.Nonempty := by
      rcases S.eq_empty_or_nonempty with hS | hS
      · simp [hS] at hj
      · exact hS
    have hmem : (j : ℕ∞) ∈ S := hj ▸ csInf_mem hne
    obtain ⟨k, l, hk, hl, hkl, hW⟩ := hmem
    have hlj : l = j := ENat.natCast_inj.mp hl
    subst l
    refine ⟨k, hk.symm, hkl, hW, fun l hkl' hlj' => ?_⟩
    by_contra! hW'
    have hle := sInf_le (show (l : ℕ∞) ∈ S from ⟨k, l, hk, rfl, hkl', hW'⟩)
    rw [hj, ENat.natCast_le_natCast] at hle
    exact hlj'.not_ge hle
  · rintro ⟨k, hk, hkj, hW, hbetween⟩
    refine le_antisymm (sInf_le (show (j : ℕ∞) ∈ S from ⟨k, j, hk.symm, rfl, hkj, hW⟩))
      (le_sInf ?_)
    rintro x ⟨k', l, hk', rfl, hkl, hWl⟩
    have hkk' : k' = k := ENat.natCast_inj.mp (hk'.trans hk)
    subst k'
    exact ENat.natCast_le_natCast.mpr
      (le_of_not_gt fun hlj => (not_lt_of_ge hWl) (hbetween l hkl hlj))

private theorem first_epoch (ω : Increments) (j : ℕ) :
    T ω 1 = (j + 1 : ℕ) ↔ ω ∈ firstWeak j := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, epoch_succ_eq]
  have hz : W ω 0 = 0 := by simp [walkPath]
  have hzero (k : ℕ) : (0 : ℕ∞) = k ↔ k = 0 := by
    rw [← ENat.natCast_zero, ENat.natCast_inj, eq_comm]
  simp only [T, hzero, exists_eq_left, Nat.zero_lt_succ, true_and, hz]
  change (0 ≤ W ω (j + 1) ∧ ∀ l, 0 < l → l < j + 1 → W ω l < 0) ↔ _
  apply and_congr_right
  intro _
  constructor
  · intro h k hk
    exact h (k + 1) (by omega) (by omega)
  · intro h l hl hlj
    have he : l - 1 + 1 = l := by omega
    simpa only [he] using h (l - 1) (by omega)

private theorem exists_first_epoch {ω : Increments} {i m : ℕ}
    (h : T ω (i + 1) = m) : ∃ j, j < m ∧ ω ∈ firstWeak j := by
  induction i generalizing m with
  | zero =>
      obtain ⟨k, _, hkm, _, _⟩ := (epoch_succ_eq ω 0 m).mp h
      have hm : m - 1 + 1 = m := by omega
      exact ⟨m - 1, by omega, (first_epoch ω _).mp (by rwa [hm])⟩
  | succ i ih =>
      obtain ⟨k, hk, hkm, _, _⟩ := (epoch_succ_eq ω (i + 1) m).mp h
      obtain ⟨j, hj, hjω⟩ := ih hk
      exact ⟨j, hj.trans hkm, hjω⟩

private theorem restart_epoch {ω : Increments} {j : ℕ} (hj : ω ∈ firstWeak j)
    (i m : ℕ) :
    T ω (i + 1) = m ↔ ∃ k : ℕ, m = j + 1 + k ∧ T (shiftWalk (j + 1) ω) i = k := by
  let d := j + 1
  let σ := shiftWalk d ω
  change T ω (i + 1) = m ↔ ∃ k : ℕ, m = d + k ∧ T σ i = k
  have hw (u : ℕ) : W ω (d + u) = W ω d + W σ u := walkPath_shiftWalk ω d u
  induction i generalizing m with
  | zero =>
      have hd : T ω 1 = d := (first_epoch ω j).mpr hj
      rw [hd]
      simp [T, eq_comm]
  | succ i ih =>
      rw [epoch_succ_eq]
      constructor
      · rintro ⟨k, hk, hkm, hW, hbefore⟩
        obtain ⟨l, rfl, hl⟩ := (ih k).mp hk
        have hm : m = d + (m - d) := by omega
        refine ⟨m - d, hm, (epoch_succ_eq σ i (m - d)).mpr
          ⟨l, hl, by omega, ?_, ?_⟩⟩
        · rw [hm, hw, hw] at hW
          exact (add_le_add_iff_left _).mp hW
        · intro u hlu hum
          have hb := hbefore (d + u) (by omega) (by omega)
          rw [hw, hw] at hb
          exact (add_lt_add_iff_left _).mp hb
      · rintro ⟨m', rfl, hm'⟩
        obtain ⟨l, hl, hlm, hW, hbefore⟩ := (epoch_succ_eq σ i m').mp hm'
        refine ⟨d + l, (ih _).mpr ⟨l, rfl, hl⟩, by omega, ?_, ?_⟩
        · rw [hw, hw]
          exact (add_le_add_iff_left _).mpr hW
        · intro u hlu hum
          have hu : u = d + (u - d) := by omega
          rw [hu, hw, hw]
          exact (add_lt_add_iff_left _).mpr (hbefore (u - d) (by omega) (by omega))

private def epochAtom (i j : ℕ) : Set Increments := {ω | T ω i = j}

private theorem epochAtom_succ (i m : ℕ) :
    epochAtom (i + 1) m =
      ⋃ j : ℕ, if j < m then firstWeak j ∩ shiftWalk (j + 1) ⁻¹' epochAtom i (m - (j + 1))
        else ∅ := by
  classical
  ext ω
  constructor
  · intro h
    obtain ⟨j, hjm, hj⟩ := exists_first_epoch h
    obtain ⟨k, hk, htime⟩ := (restart_epoch hj i m).mp h
    refine mem_iUnion.mpr ⟨j, ?_⟩
    simpa [hjm, epochAtom, show m - (j + 1) = k by omega] using (And.intro hj htime)
  · intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    split_ifs at hj with hjm
    · exact (restart_epoch hj.1 i m).mpr ⟨_, by omega, hj.2⟩
    · exact hj.elim

private theorem measurableSet_epochAtom (i m : ℕ) : MeasurableSet (epochAtom i m) := by
  induction i generalizing m with
  | zero =>
      simpa only [epochAtom, T] using MeasurableSet.const ((0 : ℕ∞) = m)
  | succ i ih =>
      rw [epochAtom_succ]
      apply MeasurableSet.iUnion
      intro j
      split_ifs
      · exact (measurableSet_firstWeak j).inter ((ih _).preimage (measurable_shiftWalk j.succ))
      · exact MeasurableSet.empty

private theorem firstWeak_disjoint : Pairwise fun i j => Disjoint (firstWeak i) (firstWeak j) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro ω hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (hj.2 i h).not_ge hi.1
  · exact (hi.2 j h).not_ge hj.1

private def epochBound (i m : ℕ) : Set Increments :=
  {ω | T ω i ≤ (m : ℕ∞)}

private theorem epochBound_iff (ω : Increments) (i m : ℕ) :
    ω ∈ epochBound i m ↔ ∃ k ≤ m, T ω i = (k : ℕ∞) := by
  constructor
  · intro h
    change T ω i ≤ (m : ℕ∞) at h
    have ht : T ω i ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top m) h
    refine ⟨(T ω i).toNat, ?_, (ENat.natCast_toNat ht).symm⟩
    exact ENat.natCast_le_natCast.mp ((ENat.natCast_toNat ht).le.trans h)
  · rintro ⟨k, hk, he⟩
    exact he.le.trans (ENat.natCast_le_natCast.mpr hk)

private theorem measurableSet_epochBound (i m : ℕ) :
    MeasurableSet (epochBound i m) := by
  have he : epochBound i m = ⋃ k ∈ Finset.range (m + 1), epochAtom i k := by
    ext ω
    simp only [epochBound_iff, mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, epochAtom, mem_ofPred_eq, exists_prop]
  rw [he]
  exact Finset.measurableSet_biUnion _ fun k _ => measurableSet_epochAtom i k

private theorem epochBound_succ (i m : ℕ) :
    epochBound (i + 1) m = ⋃ j ∈ Finset.range m,
      firstWeak j ∩ shiftWalk (j + 1) ⁻¹' epochBound i (m - (j + 1)) := by
  ext ω
  simp only [epochBound_iff, mem_iUnion, Finset.mem_range, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨k, hk, htime⟩
    obtain ⟨j, hjk, hj⟩ := exists_first_epoch htime
    obtain ⟨l, hl, hshift⟩ := (restart_epoch hj i k).mp htime
    exact ⟨j, hjk.trans_le hk, hj, ⟨l, by omega, hshift⟩⟩
  · rintro ⟨j, hjm, hj, l, hl, hshift⟩
    exact ⟨j + 1 + l, by omega, (restart_epoch hj i _).mpr ⟨l, rfl, hshift⟩⟩

private def epochCDF (ν : Measure ℤ) (i m : ℕ) : ℝ :=
  (walkLaw ν).real (epochBound i m)

private def firstMass (ν : Measure ℤ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => (walkLaw ν).real (firstWeak j)

private theorem epochCDF_succ (i m : ℕ) :
    epochCDF ν (i + 1) m =
      ∑ k ∈ Finset.range (m + 1), firstMass ν k * epochCDF ν i (m - k) := by
  rw [epochCDF, epochBound_succ, measureReal_biUnion_finset
    (fun j _ k _ hjk => (firstWeak_disjoint hjk).mono inter_subset_left inter_subset_left)
    (fun j _ => (measurableSet_firstWeak j).inter
      ((measurableSet_epochBound _ _).preimage (measurable_shiftWalk _)))
    (fun _ _ => measure_ne_top _ _),
    Finset.sum_range_succ']
  simp only [firstMass, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  simp only [measureReal_def, epochCDF, walkLaw]
  rw [firstWeak_inter_shift ν _ _ (measurableSet_epochBound _ _), ENNReal.toReal_mul]

private theorem epochCDF_one (m : ℕ) : epochCDF ν 1 m = 1 - weakLadderTail ν m := by
  let E : Set Increments := {ω | ∀ k < m, W ω (k + 1) < 0}
  have he : epochBound 1 m = Eᶜ := by
    classical
    ext ω
    rw [epochBound_iff]
    constructor
    · rintro ⟨k, hk, htime⟩ hneg
      obtain ⟨j, hjk, hj⟩ := exists_first_epoch htime
      exact (hneg j (hjk.trans_le hk)).not_ge hj.1
    · intro h
      have hex : ∃ k, k < m ∧ 0 ≤ W ω (k + 1) := by
        simpa [E, not_lt] using h
      have hj : ω ∈ firstWeak (Nat.find hex) :=
        ⟨(Nat.find_spec hex).2, fun k hk =>
          lt_of_not_ge fun hW => Nat.find_min hex hk ⟨hk.trans (Nat.find_spec hex).1, hW⟩⟩
      exact ⟨Nat.find hex + 1, (Nat.find_spec hex).1, (first_epoch ω _).mpr hj⟩
  rw [epochCDF, he]
  exact probReal_compl_eq_one_sub (measurableSet_weakLadderTail m)

private theorem summable_weighted {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k ∧ f k ≤ 1)
    {s : ℝ} (hs : s ∈ Ico 0 1) : Summable (fun k => ‖f k * s ^ k‖) := by
  apply (summable_geometric_of_lt_one hs.1 hs.2).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro k
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf k).1 (pow_nonneg hs.1 _))]
  exact mul_le_of_le_one_left (pow_nonneg hs.1 _) (hf k).2

private def geometricCDF (ν : Measure ℤ) (i : ℕ) (s : ℝ) : ℝ :=
  (1 - s) * ∑' m : ℕ, epochCDF ν i m * s ^ m

private theorem geometricCDF_zero {s : ℝ} (hs : s ∈ Ico 0 1) :
    geometricCDF ν 0 s = 1 := by
  have he (m : ℕ) : epochBound 0 m = univ := by ext ω; simp [epochBound, T]
  simp only [geometricCDF, epochCDF, he, probReal_univ, one_mul]
  rw [tsum_geometric_of_lt_one hs.1 hs.2, mul_inv_cancel₀ (sub_pos.mpr hs.2).ne']

private theorem geometricCDF_succ (i : ℕ) {s : ℝ} (hs : s ∈ Ico 0 1) :
    geometricCDF ν (i + 1) s =
      (∑' k : ℕ, firstMass ν k * s ^ k) * geometricCDF ν i s := by
  have hF (k : ℕ) : 0 ≤ firstMass ν k ∧ firstMass ν k ≤ 1 := by
    cases k <;> simp only [firstMass]
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hg (k : ℕ) : 0 ≤ epochCDF ν i k ∧ epochCDF ν i k ≤ 1 :=
    ⟨measureReal_nonneg, measureReal_le_one⟩
  rw [geometricCDF, geometricCDF, mul_left_comm,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (summable_weighted hF hs)
      (summable_weighted hg hs)]
  congr 1
  apply tsum_congr
  intro m
  rw [epochCDF_succ, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k + (m - k) = m := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  rw [show s ^ m = s ^ k * s ^ (m - k) by rw [← pow_add, hkm]]
  ring

private theorem geometricCDF_ladder (i : ℕ) (y : ℝ) :
    geometricCDF ν i (generatingBase y) = (1 - (cauchyLambda ν y)⁻¹) ^ i := by
  let s := generatingBase y
  have hs : s ∈ Ico 0 1 := generatingBase_mem_Ico y
  have hseries : (∑' k : ℕ, firstMass ν k * s ^ k) = geometricCDF ν 1 s := by
    rw [show (1 : ℕ) = 0 + 1 by rfl, geometricCDF_succ 0 hs, geometricCDF_zero hs, mul_one]
  have hbase : geometricCDF ν 1 s = 1 - (cauchyLambda ν y)⁻¹ := by
    unfold geometricCDF
    have he (m : ℕ) : epochCDF ν 1 m * s ^ m = s ^ m - weakLadderTail ν m * s ^ m := by
      rw [epochCDF_one, sub_mul, one_mul]
    simp only [he]
    rw [((summable_geometric_of_lt_one hs.1 hs.2).tsum_sub
      (summable_weighted (fun k => ⟨measureReal_nonneg, measureReal_le_one⟩ :
        ∀ k, 0 ≤ weakLadderTail ν k ∧ weakLadderTail ν k ≤ 1) hs).of_norm),
      tsum_geometric_of_lt_one hs.1 hs.2, (weakLadderGenerating_eq ν hs).tsum_eq, Real.exp_neg]
    change (1 - s) * ((1 - s)⁻¹ - (1 - s)⁻¹ * (cauchyLambda ν y)⁻¹) = _
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hs.2).ne', one_mul]
  change geometricCDF ν i s = _
  induction i with
  | zero => rw [geometricCDF_zero hs, pow_zero]
  | succ i ih => rw [geometricCDF_succ i hs, hseries, hbase, ih, pow_succ, mul_comm]

-- A geometric observation time falls above m with probability s^(m+1).
private theorem geometricCDF_bounds (i m : ℕ) {s : ℝ} (hs : s ∈ Ico 0 1) :
    epochCDF ν i m * s ^ (m + 1) ≤ geometricCDF ν i s ∧
      geometricCDF ν i s ≤ epochCDF ν i m + s ^ (m + 1) := by
  let F := epochCDF ν i
  have hF (k : ℕ) : 0 ≤ F k ∧ F k ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hmono : Monotone F := fun _ _ hle =>
    measureReal_mono (fun _ h => h.trans (ENat.natCast_le_natCast.mpr hle)) (measure_ne_top _ _)
  have hg := summable_geometric_of_lt_one hs.1 hs.2
  have hf := (summable_weighted hF hs).of_norm
  have hshift := (summable_nat_add_iff (m + 1)).mpr hf
  let A := ∑ k ∈ Finset.range (m + 1), F k * s ^ k
  let B := ∑' k : ℕ, F (k + (m + 1)) * s ^ (k + (m + 1))
  have hQ : geometricCDF ν i s = (1 - s) * (A + B) := by
    exact congrArg ((1 - s) * ·) (hf.sum_add_tsum_nat_add (m + 1)).symm
  have hnorm : (1 - s) * (∑' k : ℕ, s ^ k) = 1 := by
    rw [tsum_geometric_of_lt_one hs.1 hs.2, mul_inv_cancel₀ (sub_pos.mpr hs.2).ne']
  have hnormShift : (1 - s) * (∑' k : ℕ, s ^ (k + (m + 1))) = s ^ (m + 1) := by
    simp only [pow_add, tsum_mul_right, ← mul_assoc, hnorm, one_mul]
  have hgShift := (summable_nat_add_iff (m + 1)).mpr hg
  have hBlow : F m * s ^ (m + 1) ≤ (1 - s) * B := by
    calc
      F m * s ^ (m + 1) =
          (1 - s) * ∑' k : ℕ, F m * s ^ (k + (m + 1)) := by
        rw [tsum_mul_left, mul_left_comm, hnormShift]
      _ ≤ (1 - s) * B := mul_le_mul_of_nonneg_left
        ((hgShift.mul_left (F m)).tsum_le_tsum (fun k =>
          mul_le_mul_of_nonneg_right (hmono (by omega)) (pow_nonneg hs.1 _)) hshift)
        (sub_nonneg.mpr hs.2.le)
  have hBhigh : (1 - s) * B ≤ s ^ (m + 1) := by
    rw [← hnormShift]
    exact mul_le_mul_of_nonneg_left
      (hshift.tsum_le_tsum (fun k => mul_le_of_le_one_left (pow_nonneg hs.1 _) (hF _).2)
        hgShift) (sub_nonneg.mpr hs.2.le)
  have hA₀ : 0 ≤ A := Finset.sum_nonneg fun k _ => mul_nonneg (hF k).1 (pow_nonneg hs.1 _)
  have hA : (1 - s) * A ≤ F m := by
    calc
      (1 - s) * A ≤ (1 - s) * ∑ k ∈ Finset.range (m + 1), F m * s ^ k :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_right (hmono (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
            (pow_nonneg hs.1 _)) (sub_nonneg.mpr hs.2.le)
      _ ≤ (1 - s) * ∑' k : ℕ, F m * s ^ k :=
        mul_le_mul_of_nonneg_left ((hg.mul_left (F m)).sum_le_tsum _
          (fun k _ => mul_nonneg (hF m).1 (pow_nonneg hs.1 _))) (sub_nonneg.mpr hs.2.le)
      _ = F m := by rw [tsum_mul_left, mul_left_comm, hnorm, mul_one]
  rw [hQ, mul_add]
  exact ⟨hBlow.trans (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hs.2.le) hA₀)),
    add_le_add hA hBhigh⟩

private theorem geometric_weight_limit {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => generatingBase ((m n : ℝ) / c) ^ (m n + 1))
      atTop (𝓝 (Real.exp (-c))) := by
  have hmc : Tendsto (fun n => (m n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm)
  have hb : Tendsto (fun n => 1 + (-c) / (m n : ℝ)) atTop (𝓝 1) := by
    simpa only [div_eq_mul_inv, mul_zero, add_zero] using (hmc.const_mul (-c)).const_add 1
  have hp := ((Real.tendsto_one_add_div_pow_exp (-c)).comp hm).mul hb
  simp only [mul_one, Function.comp_def] at hp
  apply hp.congr'
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hm).eventually_ge_atTop c] with n hn
  have hy : 1 ≤ (m n : ℝ) / c := (le_div_iff₀ hc).mpr (by simpa using hn)
  rw [generatingBase, max_eq_right hy, inv_div, pow_succ, neg_div, sub_eq_add_neg]

private theorem epochCDF_limit {m : ℕ → ℕ} {x : ℝ}
    (hm : Tendsto m atTop atTop) (hΛ : SlowlyVarying (cauchyLambda ν))
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * (cauchyLambda ν (m n))⁻¹)
      atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => epochCDF ν n (m n)) atTop (𝓝 (Real.exp (-x))) := by
  let y (c : ℝ) (n : ℕ) := (m n : ℝ) / c
  have hQ (c : ℝ) (hc : 0 < c) :
      Tendsto (fun n : ℕ => geometricCDF ν n (generatingBase (y c n)))
        atTop (𝓝 (Real.exp (-x))) := by
    have hr := (hΛ c⁻¹ (inv_pos.mpr hc)).comp (tendsto_natCast_atTop_atTop.comp hm)
    have hprod := hscale.div hr one_ne_zero
    simp only [div_one] at hprod
    have he : Tendsto (fun n : ℕ => (n : ℝ) * (cauchyLambda ν (y c n))⁻¹)
        atTop (𝓝 x) := hprod.congr fun n => by
      change ((n : ℝ) * (cauchyLambda ν (m n))⁻¹) /
        (cauchyLambda ν (c⁻¹ * (m n : ℝ)) / cauchyLambda ν (m n)) =
        (n : ℝ) * (cauchyLambda ν (y c n))⁻¹
      rw [show c⁻¹ * (m n : ℝ) = y c n by
        change c⁻¹ * (m n : ℝ) = (m n : ℝ) / c
        rw [div_eq_mul_inv, mul_comm]]
      field_simp [(cauchyLambda_pos ν _).ne']
    have hp := Real.tendsto_one_add_pow_exp_of_tendsto
      (show Tendsto (fun n : ℕ => (n : ℝ) * -(cauchyLambda ν (y c n))⁻¹)
        atTop (𝓝 (-x)) by simpa only [mul_neg] using he.neg)
    exact hp.congr fun n => by rw [geometricCDF_ladder, sub_eq_add_neg]
  apply tendsto_order.2
  constructor
  · intro l hl
    obtain ⟨c, hc, hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const
        (sub_pos.mpr hl))).exists
    have hp := (hQ c hc).sub (geometric_weight_limit hm hc)
    filter_upwards [hp.eventually_const_lt (show l < Real.exp (-x) - Real.exp (-c) by linarith)]
      with n hn
    have hb := (geometricCDF_bounds (ν := ν) n (m n) (generatingBase_mem_Ico (y c n))).2
    exact hn.trans_le (sub_le_iff_le_add.mpr hb)
  · intro u hu
    have hcont : ContinuousAt (fun c : ℝ => Real.exp (-x) / Real.exp (-c)) 0 :=
      continuousAt_const.div (Real.continuous_exp.continuousAt.comp continuous_neg.continuousAt)
        (Real.exp_ne_zero _)
    have hsmall : ∀ᶠ c : ℝ in 𝓝[>] 0, Real.exp (-x) / Real.exp (-c) < u :=
      nhdsWithin_le_nhds (hcont.tendsto.eventually_lt_const (by simpa using hu))
    let _ : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
    have hpos : ∀ᶠ c : ℝ in 𝓝[>] 0, c ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    have hpair : ∀ᶠ c : ℝ in 𝓝[>] 0,
        c ∈ Ioi (0 : ℝ) ∧ Real.exp (-x) / Real.exp (-c) < u := hpos.and hsmall
    obtain ⟨c, hc, hcu⟩ := hpair.exists
    have hc' : 0 < c := hc
    let B (n : ℕ) := generatingBase (y c n) ^ (m n + 1)
    have hB : Tendsto B atTop (𝓝 (Real.exp (-c))) := geometric_weight_limit hm hc'
    have hquot := (hQ c hc').div hB (Real.exp_ne_zero _)
    filter_upwards [hquot.eventually_lt_const hcu,
      hB.eventually_const_lt (Real.exp_pos (-c))] with n hn hnB
    have hb := (geometricCDF_bounds (ν := ν) n (m n) (generatingBase_mem_Ico (y c n))).1
    exact ((le_div_iff₀ hnB).mpr hb).trans_lt hn

-- The cutoff is the predecessor of the first index strictly below the target tail.
private theorem exists_cutoff {r : ℕ → ℝ} (hr : Antitone r) (hrpos : ∀ k, 0 < r k)
    (hrzero : Tendsto r atTop (𝓝 0))
    (hratio : Tendsto (fun k : ℕ => r (k + 1) / r k) atTop (𝓝 1))
    {x : ℝ} (hx : 0 < x) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      Tendsto (fun n : ℕ => (n : ℝ) * r (m n)) atTop (𝓝 x) ∧
      ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, x ≤ (n : ℝ) * r k ↔ k ≤ m n := by
  classical
  have hex (n : ℕ) : ∃ k : ℕ, (n : ℝ) * r k < x := by
    have h := hrzero.const_mul (n : ℝ)
    rw [mul_zero] at h
    exact (h.eventually_lt_const hx).exists
  let m (n : ℕ) := Nat.find (hex n) - 1
  have hlarge (k : ℕ) : ∀ᶠ n : ℕ in atTop, x ≤ (n : ℝ) * r k := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) * r k) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (hrpos k)
    exact ht.eventually_ge_atTop x
  have hmin (n k : ℕ) (hk : k < Nat.find (hex n)) : x ≤ (n : ℝ) * r k :=
    le_of_not_gt (Nat.find_min (hex n) hk)
  have htop : Tendsto m atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [hlarge k] with n hn
    have hfind : k < Nat.find (hex n) := by
      by_contra! h
      exact hn.not_gt ((mul_le_mul_of_nonneg_left (hr h) (Nat.cast_nonneg n)).trans_lt
        (Nat.find_spec (hex n)))
    exact Nat.le_sub_one_of_lt hfind
  have hcut : ∀ᶠ n : ℕ in atTop,
      x ≤ (n : ℝ) * r (m n) ∧ (n : ℝ) * r (m n + 1) < x := by
    filter_upwards [hlarge 0] with n hn
    have hfind : 0 < Nat.find (hex n) := by
      by_contra! h
      exact hn.not_gt (by simpa only [Nat.le_zero.mp h] using Nat.find_spec (hex n))
    have he : m n + 1 = Nat.find (hex n) := by dsimp [m]; omega
    exact ⟨hmin n _ (by omega), by rw [he]; exact Nat.find_spec (hex n)⟩
  refine ⟨m, htop, ?_, ?_⟩
  · have hquot := tendsto_const_nhds.div (hratio.comp htop) one_ne_zero (a := x)
    simp only [div_one] at hquot
    apply tendsto_order.2
    refine ⟨fun l hl => hcut.mono (fun _ hn => hl.trans_le hn.1), ?_⟩
    intro u hu
    filter_upwards [hcut, hquot.eventually_lt_const hu] with n hn hupper
    have hp : 0 < r (m n + 1) / r (m n) := div_pos (hrpos _) (hrpos _)
    apply lt_trans _ hupper
    apply (lt_div_iff₀ hp).mpr
    calc
      (n : ℝ) * r (m n) * (r (m n + 1) / r (m n)) = (n : ℝ) * r (m n + 1) := by
        field_simp [(hrpos (m n)).ne']
      _ < x := hn.2
  · filter_upwards [hcut] with n hn k
    constructor
    · intro hk
      by_contra! h
      exact hk.not_gt ((mul_le_mul_of_nonneg_left (hr h) (Nat.cast_nonneg n)).trans_lt hn.2)
    · intro hk
      exact hn.1.trans (mul_le_mul_of_nonneg_left (hr hk) (Nat.cast_nonneg n))

end DarlingTheorem41

open DarlingTheorem41

/-- Darling, Theorem 4.1. -/
theorem darling_theorem41_cauchy_ladder_proof (hν : HX ν L) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => (walkLaw ν).real {ω |
      x ≤ n * (if T ω n = ⊤ then 0 else weakLadderTail ν (T ω n).toNat)})
      atTop (𝓝 (Real.exp (-x))) := by
  have hstep := CauchyFunctionalLimit.indexOneStepLaw hν
  have ha : IsNorming ν (canonicalA ν) := tendsto_mul_tail_tailQuantile ν hstep
  have hΛ := slowlyVarying_cauchyLambda hstep hν.centered hν.slow.pos hν.slow.measurable
    hν.slow.variation hν.tail ha
  have hW := cauchy_firstLadder_tail_asymp hstep hν.centered hν.slow.pos hν.slow.measurable
    hν.slow.variation hν.tail ha
  have hpos : ∀ k : ℕ, 0 < weakLadderTail ν k := by
    have hev : ∀ᶠ n : ℕ in atTop, 0 < weakLadderTail ν n := by
      filter_upwards [hW.eventually_const_lt zero_lt_one] with n hn
      exact pos_of_mul_pos_left hn (cauchyLambda_pos ν n).le
    intro k
    obtain ⟨j, hj, hjk⟩ := (hev.and (eventually_ge_atTop k)).exists
    exact hj.trans_le (antitone_weakLadderTail ν hjk)
  have hΛinv := tendsto_inv_atTop_zero.comp
    ((tendsto_cauchyLambda_atTop hstep hν.centered).comp tendsto_natCast_atTop_atTop)
  have hzero : Tendsto (weakLadderTail ν) atTop (𝓝 0) := by
    have h := hW.mul hΛinv
    rw [mul_zero] at h
    exact h.congr fun n => mul_inv_cancel_right₀ (cauchyLambda_pos ν n).ne' _
  have hsucc : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have h := (tendsto_natCast_div_add_atTop (𝕜 := ℝ) 1).inv₀ one_ne_zero
    simpa only [inv_div, inv_one, Nat.cast_add, Nat.cast_one] using h
  have hscaleSucc : Tendsto (fun n : ℕ =>
      cauchyLambda ν (n + 1 : ℕ) / cauchyLambda ν n) atTop (𝓝 1) := by
    have h := BGW.StableTrees.Attraction.TailTransfer.slow_ratio_tendsto
      (monotone_cauchyLambda ν).measurable (fun y _ => (cauchyLambda_pos ν y).le)
      hΛ one_pos tendsto_natCast_atTop_atTop hsucc
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  have hratio : Tendsto (fun n : ℕ => weakLadderTail ν (n + 1) / weakLadderTail ν n)
      atTop (𝓝 1) := by
    have h := (((hW.comp (tendsto_add_atTop_nat 1)).div hW one_ne_zero).div
      hscaleSucc one_ne_zero)
    simp only [div_one] at h
    apply h.congr
    intro n
    change (weakLadderTail ν (n + 1) * cauchyLambda ν (n + 1 : ℕ) /
      (weakLadderTail ν n * cauchyLambda ν n)) /
      (cauchyLambda ν (n + 1 : ℕ) / cauchyLambda ν n) = _
    field_simp [(hpos n).ne', (cauchyLambda_pos ν n).ne', (cauchyLambda_pos ν _).ne']
  obtain ⟨m, hm, hcut, hevent⟩ :=
    exists_cutoff (antitone_weakLadderTail ν) hpos hzero hratio hx
  have hscale : Tendsto (fun n : ℕ => (n : ℝ) * (cauchyLambda ν (m n))⁻¹)
      atTop (𝓝 x) := by
    have ht := hcut.div (hW.comp hm) one_ne_zero
    rw [div_one] at ht
    apply ht.congr
    intro n
    change (n : ℝ) * weakLadderTail ν (m n) /
      (weakLadderTail ν (m n) * cauchyLambda ν (m n)) = _
    field_simp [(hpos (m n)).ne', (cauchyLambda_pos ν (m n)).ne']
  apply (epochCDF_limit hm hΛ hscale).congr'
  filter_upwards [hevent] with n hn
  unfold epochCDF
  congr 1
  ext ω
  by_cases ht : T ω n = ⊤
  · simp [epochBound, ht, hx.not_ge]
  · have he := ENat.natCast_toNat ht
    simp only [epochBound, mem_ofPred_eq, ht, ite_false, hn]
    rw [← ENat.natCast_le_natCast, he]

end CriticalCauchyCondensation

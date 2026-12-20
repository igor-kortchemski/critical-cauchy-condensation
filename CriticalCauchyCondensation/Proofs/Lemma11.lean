module

public import CriticalCauchyCondensation.Defs

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccLemma11ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccLemma11GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccLemma11MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

/-- At a finite successor epoch, the walk first reaches the preceding epoch's level. -/
private theorem successor_epoch_iff (ω : Increments) (i j : ℕ) :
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
    have hmem' : (l : ℕ∞) ∈ S := ⟨k, l, hk, rfl, hkl', hW'⟩
    have hle := sInf_le hmem'
    rw [hj, ENat.natCast_le_natCast] at hle
    exact (Nat.not_le_of_lt hlj') hle
  · rintro ⟨k, hk, hkj, hW, hbetween⟩
    have hmem : (j : ℕ∞) ∈ S := ⟨k, j, hk.symm, rfl, hkj, hW⟩
    refine le_antisymm (sInf_le hmem) (le_sInf ?_)
    rintro x ⟨k', l, hk', rfl, hkl, hWl⟩
    have hkk' : k' = k := ENat.natCast_inj.mp (hk'.trans hk)
    subst k'
    exact ENat.natCast_le_natCast.mpr
      (le_of_not_gt fun hlj => (not_lt_of_ge hWl) (hbetween l hkl hlj))

private theorem epoch_is_record (ω : Increments) (i : ℕ) {j : ℕ}
    (hj : T ω i = j) : ∀ l ≤ j, W ω l ≤ W ω j := by
  induction i generalizing j with
  | zero =>
      have hj0 : j = 0 := ENat.natCast_inj.mp (by simpa only [T, Nat.cast_zero] using hj.symm)
      subst j
      intro l hl
      rw [Nat.le_zero.mp hl]
  | succ i ih =>
      obtain ⟨k, hk, _, hW, hbetween⟩ := (successor_epoch_iff ω i j).mp hj
      intro l hl
      rcases eq_or_lt_of_le hl with rfl | hlj
      · exact le_rfl
      · by_cases hlk : l ≤ k
        · exact (ih hk l hlk).trans hW
        · exact (hbetween l (Nat.lt_of_not_ge hlk) hlj).le.trans hW

private theorem record_is_epoch (ω : Increments) (j : ℕ)
    (hj : ∀ l ≤ j, W ω l ≤ W ω j) : ∃ i : ℕ, T ω i = j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
      cases j with
      | zero => exact ⟨0, rfl⟩
      | succ n =>
          let k := I n ω
          have hlast : isWeakLadderTime n k ω := (lastWeakLadder_mem n ω).2
          have hkn : k < n + 1 := Nat.lt_succ_of_le hlast.1
          obtain ⟨i, hi⟩ := ih k hkn hlast.2.1
          refine ⟨i + 1, (successor_epoch_iff ω i (n + 1)).mpr
            ⟨k, hi, hkn, hj k hkn.le, fun l hkl hln => ?_⟩⟩
          exact hlast.2.2 l (Nat.le_of_lt_succ hln) hkl

-- The statement retains `hν`. This identity holds for any probability law on ℤ.
set_option linter.unusedVariables false in
/-- Lemma 11 (`lem:In`). -/
theorem lemma11_last_ladder_proof (hν : HX ν L) {j n : ℕ} (hj : j ≤ n) :
    (walkLaw ν).real {ω | I n ω = j} =
      (walkLaw ν).real {ω | ∃ i : ℕ, T ω i = j} * weakLadderTail ν (n - j) ∧
    (walkLaw ν).real {ω | ∃ i : ℕ, T ω i = j} = entranceTail ν j := by
  have hevents : {ω | ∃ i : ℕ, T ω i = j} = {ω | I j ω = j} := by
    ext ω
    change (∃ i : ℕ, T ω i = j) ↔ I j ω = j
    rw [lastWeakLadder_eq_iff]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨le_rfl, epoch_is_record ω i hi, fun _ hl hjl => (hjl.not_ge hl).elim⟩
    · intro h
      exact record_is_epoch ω j h.2.1
  have hmass : (walkLaw ν).real {ω | ∃ i : ℕ, T ω i = j} = entranceTail ν j := by
    rw [hevents]
    simpa [walkLaw, entranceTail] using
      (lastWeakLadder_law ν (n := j) (j := j) le_rfl)
  refine ⟨?_, hmass⟩
  rw [hmass]
  exact lastWeakLadder_law ν hj

end CriticalCauchyCondensation

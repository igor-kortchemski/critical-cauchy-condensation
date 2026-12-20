module

public import CriticalCauchyCondensation.Proofs.Corollary25.Transfer

/-! Reversal inputs for Corollary 25. -/

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccCorollary25ReverseListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccCorollary25ReverseGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccCorollary25ReverseMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation
namespace Corollary25

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

private theorem measurable_uniqueForcedJump (n : ℕ) :
    MeasurableSet (uniqueForcedJump n) := by
  have he : uniqueForcedJump n =
      ⋂ i : Fin (n - 1), {ω | ω i < -1 - W ω (n - 1)} := by
    ext ω
    simp [uniqueForcedJump, Fin.forall_iff]
  rw [he]
  exact MeasurableSet.iInter fun i =>
    measurableSet_lt (measurable_pi_apply i.val) (measurable_const.sub (measurable_walkPath _))

/-- On the forced-jump event, replacing `Vz` by the reversed last-ladder index is negligible. -/
theorem vz_hatI_dist_le (hν : HXLoc ν L) {n : ℕ} (hn : 0 < n) (A : Set ℕ) :
    dist ((walkLaw ν).real {ω | Vz n ω ∈ A})
      ((walkLaw ν).real {ω | hatI n ω ∈ A}) ≤
      (walkLaw ν).real (uniqueForcedJump n)ᶜ := by
  let P := walkLaw ν
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_walkLaw_proof
  have hE : MeasurableSet (uniqueForcedJump n) := measurable_uniqueForcedJump n
  have hparts : P.real ({ω | Vz n ω ∈ A} ∩ uniqueForcedJump n) =
      P.real ({ω | hatI n ω ∈ A} ∩ uniqueForcedJump n) := by
    apply measureReal_congr
    filter_upwards [] with ω
    by_cases hω : ω ∈ uniqueForcedJump n
    · have hv := (corollary22_reversed_prefix_proof hν hn hω).1
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hω, and_true]
      rw [hv]
    · simp [hω]
  have hdist := BGW.LocallyFinite.NongenericAttachedIndependence.abs_measureReal_sub_le
    P P (D := {ω | Vz n ω ∈ A}) (E := {ω | hatI n ω ∈ A})
    (U := uniqueForcedJump n) (V := uniqueForcedJump n) hE hE hparts rfl
  rw [Real.dist_eq]
  have hcomp : 1 - P.real (uniqueForcedJump n) = P.real (uniqueForcedJump n)ᶜ := by
    rw [measureReal_compl hE, probReal_univ]
  simpa only [hcomp] using hdist

/-- Reversal of a finite prefix, leaving the independent suffix fixed. -/
private def reversePrefix (m : ℕ) (ω : Increments) : Increments :=
  fun i => if i < m then ω (m - 1 - i) else ω i

private theorem reversePrefix_apply {m : ℕ} (ω : Increments) {i : ℕ} (hi : i < m) :
    reversePrefix m ω i = ω (m - 1 - i) := by
  simp [reversePrefix, hi]

private theorem walkPath_reversePrefix {m : ℕ} (ω : Increments) {k : ℕ} (hk : k ≤ m) :
    W (reversePrefix m ω) k = W (reverseIncrements m ω) k := by
  apply Finset.sum_congr rfl
  intro i hi
  have him : i < m := by have := Finset.mem_range.mp hi; omega
  simp [reversePrefix, reverseIncrements, him]

private theorem lastWeakLadder_congr {m : ℕ} {ω ξ : Increments}
    (h : ∀ k ≤ m, W ω k = W ξ k) : I m ω = I m ξ := by
  classical
  change ∀ k ≤ m, walkPath ω k = walkPath ξ k at h
  unfold I lastWeakLadder
  apply congrArg (fun p : ℕ → Prop => Nat.findGreatest p m)
  funext j
  apply propext
  unfold isWeakLadderTime
  constructor <;> rintro ⟨hj, hbefore, hafter⟩ <;> refine ⟨hj, ?_, ?_⟩
  · intro k hk
    rw [← h k (hk.trans hj), ← h j hj]
    exact hbefore k hk
  · intro k hk hjk
    rw [← h k hk, ← h j hj]
    exact hafter k hk hjk
  · intro k hk
    rw [h k (hk.trans hj), h j hj]
    exact hbefore k hk
  · intro k hk hjk
    rw [h k hk, h j hj]
    exact hafter k hk hjk

private theorem reversePrefix_injective {m : ℕ} :
    Function.Injective (reversePrefix m) := by
  intro ω ξ h
  funext i
  by_cases hi : i < m
  · have hc := congrFun h (m - 1 - i)
    rw [reversePrefix_apply _ (by omega), reversePrefix_apply _ (by omega)] at hc
    simpa only [show m - 1 - (m - 1 - i) = i by omega] using hc
  · have hc := congrFun h i
    simpa only [reversePrefix, hi, ↓reduceIte] using hc

private theorem measurable_reversePrefix (m : ℕ) : Measurable (reversePrefix m) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i < m
  · simp only [reversePrefix, hi, ↓reduceIte]
    exact measurable_pi_apply _
  · simp only [reversePrefix, hi, ↓reduceIte]
    exact measurable_pi_apply _

private theorem map_reversePrefix {m : ℕ} :
    (walkLaw ν).map (reversePrefix m) = walkLaw ν := by
  let f : ℕ → ℕ := fun i => if i < m then m - 1 - i else i
  have hf : Function.Injective f := by
    intro i j hij
    dsimp [f] at hij
    split_ifs at hij <;> omega
  unfold walkLaw
  calc
    _ = (Measure.infinitePi fun _ : ℕ => ν).map (fun ω i => ω (f i)) := by
      congr 1
      funext ω i
      by_cases hi : i < m <;> simp [reversePrefix, f, hi]
    _ = _ := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ν) hf

private theorem hatI_eq_reversePrefix {n : ℕ} (ω : Increments) :
    hatI n ω = I (n - 1) (reversePrefix (n - 1) ω) := by
  symm
  apply lastWeakLadder_congr
  intro k hk
  exact walkPath_reversePrefix ω hk

/-- The reversed last-ladder index at time `n` has the law of the ordinary one at time `n-1`. -/
theorem map_hatI {n : ℕ} (hn : 1 < n) :
    (walkLaw ν).map (hatI n) = (walkLaw ν).map (I (n - 1)) := by
  have hm : 0 < n - 1 := by omega
  have heq : (hatI n) = (I (n - 1)) ∘ reversePrefix (n - 1) := by
    funext ω
    exact hatI_eq_reversePrefix ω
  rw [heq, ← Measure.map_map (measurable_lastWeakLadder _) (measurable_reversePrefix _),
    map_reversePrefix]

/-- Event form of `map_hatI`, used without introducing a scalar index measure. -/
theorem real_hatI_event {n : ℕ} (hn : 1 < n) (A : Set ℕ) :
    (walkLaw ν).real {ω | hatI n ω ∈ A} = (walkLaw ν).real {ω | I (n - 1) ω ∈ A} := by
  have hI : Measurable (I (n - 1)) := measurable_lastWeakLadder _
  have hrev : Measurable (reverseIncrements (n - 1)) := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i < n - 1
    · simp only [reverseIncrements, hi, ↓reduceIte]
      exact measurable_pi_apply _
    · simp only [reverseIncrements, hi, ↓reduceIte]
      exact measurable_const
  have hhat : Measurable (hatI n) := hI.comp hrev
  have hleft : (walkLaw ν).real {ω | hatI n ω ∈ A} =
      ((walkLaw ν).map (hatI n)).real A := by
    rw [Measure.real, Measure.real, Measure.map_apply hhat MeasurableSet.of_discrete]
    rfl
  have hright : (walkLaw ν).real {ω | I (n - 1) ω ∈ A} =
      ((walkLaw ν).map (I (n - 1))).real A := by
    rw [Measure.real, Measure.real, Measure.map_apply hI MeasurableSet.of_discrete]
    rfl
  rw [hleft, hright, map_hatI hn]

end Corollary25
end CriticalCauchyCondensation

module

public import CriticalCauchyCondensation.Defs

/-!
# Proof of the measurability lemmas

The corresponding statement in `CriticalCauchyCondensation.Statements` is proved by
the theorem of this module.
-/

@[expose] public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccMeasurabilityListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccMeasurabilityGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccMeasurabilityMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}

/-- Extend a finite integer prefix by zero. -/
private def extendPrefix {n : ℕ} (x : Fin n → ℤ) : Increments :=
  fun j => if h : j < n then x ⟨j, h⟩ else 0

private theorem extendPrefix_apply {n : ℕ} (ω : Increments) {j : ℕ} (hj : j < n) :
    extendPrefix (fun i : Fin n => ω i) j = ω j := by
  simp [extendPrefix, hj]

/-- A map depending only on a fixed finite prefix is measurable. -/
private theorem measurable_of_prefix {α : Type*} [MeasurableSpace α] {n : ℕ}
    (f : Increments → α)
    (h : ∀ ω, f (extendPrefix (fun i : Fin n => ω i)) = f ω) : Measurable f := by
  have hf : f = (fun x : Fin n → ℤ => f (extendPrefix x)) ∘
      (fun ω (i : Fin n) => ω i) := by
    funext ω
    exact (h ω).symm
  rw [hf]
  exact (measurable_of_countable _).comp (by fun_prop)

private theorem firstMaxJump_prefix (n : ℕ) (ω : Increments) :
    firstMaxJump n (extendPrefix (fun i : Fin n => ω i)) = firstMaxJump n ω := by
  unfold firstMaxJump
  apply congrArg sInf
  ext j
  simp only [Set.mem_ofPred_eq]
  by_cases hj : j < n
  · simp only [hj, true_and]
    constructor
    · intro h i hi
      rw [← extendPrefix_apply ω hj, ← extendPrefix_apply ω hi]
      exact h i hi
    · intro h i hi
      rw [extendPrefix_apply ω hj, extendPrefix_apply ω hi]
      exact h i hi
  · simp [hj]

private theorem measurable_forcedBridge (n : ℕ) : Measurable (forcedBridge n) := by
  apply measurable_of_prefix (n := n) (f := forcedBridge n)
  intro ω
  by_cases hn : n = 0
  · simp [forcedBridge, hn]
  · have hW : W (extendPrefix (fun i : Fin n => ω i)) (n - 1) = W ω (n - 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact extendPrefix_apply ω (by
        have hi' := Finset.mem_range.mp hi
        omega)
    simp only [forcedBridge, hn, ite_false]
    rw [hW]
    congr 1
    apply congrArg List.ofFn
    funext i
    exact extendPrefix_apply ω (by omega)

theorem Measurability.measurable_zIncrements (n : ℕ) : Measurable (zIncrements n) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_of_countable fun x : List ℤ => x[i]?.getD 0).comp
    ((measurable_of_countable fun x : List ℤ => x.rotate (vervaatIndex x)).comp
      (measurable_forcedBridge n))

/-- Measurability of the stopped word in Proposition 8 (`prop:GWRW`). -/
theorem measurable_stoppedWord_proof : Measurable stoppedWord := by
  have hm : Measurable (fun p : Increments × ℕ =>
      List.ofFn (fun j : Fin (p.2 + 1) => W p.1 j)) := by
    apply measurable_from_prod_countable_left
    intro n
    have heq : (fun ω : Increments => List.ofFn (fun j : Fin (n + 1) => W ω j)) =
        (fun x : Fin (n + 1) → ℤ => List.ofFn x) ∘
          (fun ω (j : Fin (n + 1)) => W ω j) := rfl
    rw [heq]
    exact (measurable_of_countable _).comp
      (measurable_pi_iff.mpr fun j => measurable_walkPath (j : ℕ))
  exact hm.comp
    (measurable_id.prodMk ((measurable_of_countable ENat.toNat).comp measurable_walkHitting))

/-- Measurability of the Łukasiewicz word in Proposition 8 (`prop:GWRW`). -/
theorem measurable_treeWord_proof : Measurable treeWord := by
  exact measurable_from_top

/-- Measurability of the walk positions, used in Theorem 27 (`thm:dTVtail`). -/
theorem measurable_W_proof : Measurable W := by
  exact measurable_walkPath_fun

/-- Measurability of the deleted bridge in Proposition 20 (`prop:dTV1`). -/
theorem measurable_deleteMax_proof (n : ℕ) : Measurable (deleteMax n) := by
  apply measurable_of_prefix (n := n) (f := deleteMax n)
  intro ω
  funext i
  simp only [deleteMax, firstMaxJump_prefix]
  split_ifs <;> apply extendPrefix_apply <;> omega

/-- Measurability of the excursion positions in Theorem 21 (`thm:dTVLoc`). -/
theorem measurable_Z_proof (n : ℕ) : Measurable (fun ω (i : Fin (n + 1)) => Z n ω i) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_walkPath i).comp (Measurability.measurable_zIncrements n)

variable [IsProbabilityMeasure ν]

/-- The walk law is a probability measure. -/
theorem isProbabilityMeasure_walkLaw_proof : IsProbabilityMeasure (walkLaw ν) := by
  change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => ν))
  infer_instance

/-- The BGW law on finite plane trees is a probability measure for a critical law. -/
theorem isProbabilityMeasure_treeLaw_proof (_hc : IsCritical μ) (_hμ1 : μ 1 ≠ 1) :
    IsProbabilityMeasure (treeLaw μ) := by
  unfold treeLaw
  infer_instance

/-- The three-block law of Theorem 27 is a probability measure. -/
theorem isProbabilityMeasure_νn_proof (_hν : HX ν L) (_ha : IsNorming ν a) (n : ℕ) :
    IsProbabilityMeasure (νn ν a n) := by
  change IsProbabilityMeasure ((cauchyThreeBlockLaw ν a n).toMeasure.map W)
  infer_instance

end CriticalCauchyCondensation

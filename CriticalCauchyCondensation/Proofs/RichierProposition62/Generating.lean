module

public import CriticalCauchyCondensation.Proofs.RichierProposition62.Scoop
import BGW.RandomMaps.ScoopBoltzmannTriangulationAuxSums
import BGW.Tree.Tilting
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccGeneratingListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccGeneratingGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccGeneratingMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace RichierProposition62

open BGW.PlaneTree
open scoped Classical BigOperators

/-- The generating series of total tree size at nonnegative arguments. -/
@[expose] def treeSeries (s : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' t : PlaneTree, PlaneTree.weight offspringWeight t * s ^ t.size

theorem treeSeries_eq_disk (s : ℝ≥0∞) :
    treeSeries s = ∑' k : ℕ, ENNReal.ofReal (2 * RichierPartition.diskTerm k) * s ^ (2 * k + 1) := by
  let f : ℕ → ℝ≥0∞ := fun n => sizeMass n * s ^ n
  calc
    treeSeries s = ∑' n : ℕ, ∑' t : {t : PlaneTree | t.size = n},
        PlaneTree.weight offspringWeight t.1 * s ^ t.1.size :=
      (ENNReal.tsum_fiberwise _ PlaneTree.size).symm
    _ = ∑' n, f n := by
      apply tsum_congr
      intro n
      rw [show f n = sizeMass n * s ^ n from rfl, sizeMass, ← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro t
      rw [show t.1.size = n from t.2]
    _ = ∑' k : ℕ, f (2 * k + 1) := by
      symm
      apply (show Function.Injective (fun k : ℕ => 2 * k + 1) by
        intro x y h
        change 2 * x + 1 = 2 * y + 1 at h
        omega).tsum_eq
      intro n hn
      have ho : Odd n := by
        by_contra ho
        obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp ho
        have hzero : f n = 0 := by
          simp [f, show n = 2 * k by omega, sizeMass_even]
        exact hn hzero
      obtain ⟨k, hk⟩ := ho
      exact ⟨k, hk.symm⟩
    _ = _ := by simp only [f, sizeMass_odd]

private def treeRootEquiv : PlaneTree ≃ (Σ k : ℕ, Fin k → PlaneTree) :=
  PlaneTree.equivChildren.trans List.equivSigmaTuple

/-- Root decomposition, before any normalization assumption on the offspring weights. -/
theorem treeSeries_root (s : ℝ≥0∞) :
    treeSeries s = s * ∑' k : ℕ, offspringWeight k * treeSeries s ^ k := by
  let p : ℕ → ℝ≥0∞ := fun k => s * offspringWeight k
  have hw (t : PlaneTree) :
      PlaneTree.weight p t = PlaneTree.weight offspringWeight t * s ^ t.size := by
    simpa [p, mul_comm, mul_left_comm, mul_assoc] using
      PlaneTree.weight_tilt offspringWeight s 1 t
  change (∑' t : PlaneTree, PlaneTree.weight offspringWeight t * s ^ t.size) = _
  simp only [← hw]
  rw [← treeRootEquiv.symm.tsum_eq (PlaneTree.weight p), ENNReal.tsum_sigma',
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  have he (f : Fin k → PlaneTree) : treeRootEquiv.symm ⟨k, f⟩ =
      PlaneTree.node (List.ofFn f) := rfl
  simp only [he, PlaneTree.weight_node_ofFn, ENNReal.tsum_mul_left]
  rw [ScoopBoltzmannTriangulationAux.tsum_pi_prod (M := fun _ : Fin k => PlaneTree),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold treeSeries
  simp only [← hw]
  exact mul_assoc _ _ _

theorem treeSeries_one : treeSeries 1 = 1 := by
  rw [treeSeries_eq_disk]
  have h := RichierPartition.hasSum_diskTerm.mul_left (2 : ℝ)
  norm_num at h
  simp only [one_pow, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k => mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (RichierPartition.diskTerm_nonneg k))
    h.summable, h.tsum_eq, ENNReal.ofReal_one]

theorem tsum_offspringWeight : ∑' k : ℕ, offspringWeight k = 1 := by
  simpa only [treeSeries_one, one_pow, mul_one, one_mul] using (treeSeries_root 1).symm

/-- The normalized single-type offspring law from Proposition 6.2. -/
@[expose] def offspringPMF : PMF ℕ :=
  ⟨offspringWeight, ENNReal.summable.hasSum_iff.mpr tsum_offspringWeight⟩

theorem offspringPMF_apply (k : ℕ) : offspringPMF k = offspringWeight k := rfl

theorem finite_ae :
    ∀ᵐ τ ∂(BGW.LocallyFinite.bienaymeLaw offspringPMF.toMeasure),
      BGW.LocallyFinite.FiniteVertices τ := by
  change {τ | BGW.LocallyFinite.FiniteVertices τ} ∈
    ae (BGW.LocallyFinite.bienaymeLaw offspringPMF.toMeasure)
  rw [mem_ae_iff_prob_eq_one BGW.LocallyFinite.measurableSet_finiteVertices,
    BGW.LocallyFinite.bienaymeLaw_finiteVertices]
  simpa only [treeSeries, one_pow, mul_one, PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton _), offspringPMF_apply] using treeSeries_one

end RichierProposition62

end CriticalCauchyCondensation

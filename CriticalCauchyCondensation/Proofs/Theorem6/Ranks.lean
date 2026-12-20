module

public import CriticalCauchyCondensation.Defs
import all BGW.Skorokhod.Jump
import all BGW.Skorokhod.Basic

@[expose] public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccTheorem6RanksListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTheorem6RanksGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTheorem6RanksMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Theorem6

def rankSet {S : Type*} (v : S → ℝ) (i : ℕ) : Set ℝ :=
  {x | 0 < x ∧ ∃ e : Fin (i + 1) ↪ S, ∀ j, x ≤ v (e j)}

/-- The zero-padded decreasing order statistics of indexed real values. -/
def rank {S : Type*} (v : S → ℝ) (i : ℕ) : ℝ :=
  sSup (rankSet v i)

theorem rank_nonneg {S : Type*} (v : S → ℝ) (i : ℕ) : 0 ≤ rank v i :=
  Real.sSup_nonneg fun _ hx => hx.1.le

private theorem rankSet_bdd {S : Type*} {v : S → ℝ} (hv : BddAbove (range v))
    (i : ℕ) : BddAbove (rankSet v i) := by
  obtain ⟨B, hB⟩ := hv
  refine ⟨B, ?_⟩
  rintro x ⟨_, e, he⟩
  exact (he 0).trans (hB (mem_range_self (e 0)))

theorem le_rank {S : Type*} {v : S → ℝ} (hv : BddAbove (range v))
    {i : ℕ} {x : ℝ} (hx : 0 < x) (e : Fin (i + 1) ↪ S)
    (he : ∀ j, x ≤ v (e j)) : x ≤ rank v i :=
  le_csSup (rankSet_bdd hv i) ⟨hx, e, he⟩

theorem rank_le {S : Type*} {v : S → ℝ} {i : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x > 0, (∃ e : Fin (i + 1) ↪ S, ∀ j, x ≤ v (e j)) → x ≤ B) :
    rank v i ≤ B := by
  by_cases hn : (rankSet v i).Nonempty
  · exact csSup_le hn fun x hx => h x hx.1 hx.2
  · rw [rank, Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty]
    exact hB

theorem rank_le_add_of_embedding {S U : Type*} {v : S → ℝ} {w : U → ℝ}
    (hw : BddAbove (range w)) (i : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (e : S ↪ U) (h : ∀ j, v j ≤ w (e j) + δ) :
    rank v i ≤ rank w i + δ := by
  apply rank_le (add_nonneg (rank_nonneg w i) hδ)
  rintro x _ ⟨f, hf⟩
  by_cases hx : x ≤ δ
  · linarith [rank_nonneg w i]
  · have hl := le_rank hw (sub_pos.mpr (lt_of_not_ge hx)) (f.trans e) (fun j => by
      change x - δ ≤ w (e (f j))
      linarith [hf j, h (f j)])
    linarith

theorem rank_eq_of_equiv {S U : Type*} {v : S → ℝ} {w : U → ℝ}
    (i : ℕ) (e : S ≃ U) (h : ∀ j, v j = w (e j)) : rank v i = rank w i := by
  unfold rank
  congr 1
  ext x
  constructor
  · rintro ⟨hx, f, hf⟩
    exact ⟨hx, f.trans e.toEmbedding, fun j => (hf j).trans_eq (h (f j))⟩
  · rintro ⟨hx, f, hf⟩
    exact ⟨hx, f.trans e.symm.toEmbedding, fun j => by simpa [h] using hf j⟩

def jumpSize {R : ℝ} (f : D R ℝ) (t : Icc (0 : ℝ) R) : ℝ :=
  f t - Function.leftLim f t

theorem bddAbove_jumpSize {R : ℝ} (f : D R ℝ) : BddAbove (range (jumpSize f)) := by
  obtain ⟨B, hB⟩ := bddAbove_absJump f
  exact ⟨B, fun _ ⟨t, ht⟩ => ht ▸ (le_abs_self _).trans (hB (mem_range_self t))⟩

def jumpRank {R : ℝ} (i : ℕ) (f : D R ℝ) : ℝ := rank (jumpSize f) i

private theorem jumpSize_le_timeChange {R : ℝ} (f g : D R ℝ) (σ : TimeChange R)
    (t : Icc (0 : ℝ) R) :
    jumpSize f t ≤ jumpSize g (σ t) + 2 * (⨆ s, dist (f s) (g (σ s))) := by
  let G := BGW.Skorokhod.reparam g σ
  have hval : dist (f t) (G t) ≤ ⨆ s, dist (f s) (g (σ s)) :=
    le_ciSup (bddAbove_range_dist f g σ) t
  have hlim := dist_leftLim_le_iSup_dist f G t
  change dist (Function.leftLim f t) (Function.leftLim (g ∘ σ) t) ≤
    ⨆ s, dist (f s) (g (σ s)) at hlim
  rw [leftLim_comp_timeChange] at hlim
  change dist (f t) (g (σ t)) ≤ _ at hval
  simp only [jumpSize, Real.dist_eq] at *
  linarith [le_abs_self (f t - g (σ t)),
    neg_abs_le (Function.leftLim f t - Function.leftLim g (σ t))]

theorem lipschitz_jumpRank {R : ℝ} (i : ℕ) :
    LipschitzWith 2 (jumpRank (R := R) i) := by
  apply LipschitzWith.of_le_add_mul 2
  intro f g
  rw [dist_eq_j1Dist, ← sub_le_iff_le_add', j1Dist]
  simp only [NNReal.coe_ofNat]
  rw [Real.mul_iInf_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  refine le_ciInf fun σ => ?_
  have hd : 0 ≤ ⨆ s, dist (f s) (g (σ s)) := Real.iSup_nonneg fun _ => dist_nonneg
  have h := rank_le_add_of_embedding (bddAbove_jumpSize g) i
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd) σ.toEquiv.toEmbedding
    (jumpSize_le_timeChange f g σ)
  change jumpRank i f ≤ jumpRank i g + _ at h
  have hcost : (⨆ s, dist (f s) (g (σ s))) ≤ j1Cost f g σ := le_max_right _ _
  change jumpRank i f - jumpRank i g ≤ 2 * j1Cost f g σ
  linarith

end Theorem6
end CriticalCauchyCondensation

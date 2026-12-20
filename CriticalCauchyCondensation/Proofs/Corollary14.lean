module

public import CriticalCauchyCondensation.Defs
public import CriticalCauchyCondensation.Proofs.CauchyFunctionalLimit
public import BGW.StableTrees.IndexOne.LadderTimes

/-!
# Proof of Corollary 14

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
local instance cccCorollary14ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccCorollary14GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccCorollary14MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

/-- Corollary 14 (`cor:utile`). -/
theorem corollary14_ladder_uniform_proof (hν : HX ν L) (x : ℕ → ℝ) (hx : ∀ n, 0 < x n)
    (hsub : Tendsto (fun n : ℕ => x n / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ =>
      (Finset.Icc 1 ⌊x n⌋₊).sup
        (fun j => ⟨|weakLadderTail ν (n - j) / weakLadderTail ν n - 1|, abs_nonneg _⟩ :
          ℕ → ℝ≥0))
      atTop (𝓝 0) := by
  have hs : IsIndexOneStepLaw ν := CauchyFunctionalLimit.indexOneStepLaw hν
  let a := canonicalA ν
  have ha : IsNorming ν a := tendsto_mul_tail_tailQuantile ν hs
  have hshift := cauchy_firstLadder_shift_ratio hs hν.centered hν.slow.pos
    hν.slow.measurable hν.slow.variation hν.tail ha hsub
  apply NNReal.tendsto_coe.1
  rw [tendsto_order]
  constructor
  · intro ε hε
    exact Eventually.of_forall fun n => hε.trans_le (NNReal.coe_nonneg _)
  · intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    filter_upwards [hshift (ε / 2) hε2,
      hsub.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
      eventually_gt_atTop (0 : ℕ)] with n hn hxn hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hxn' : x n ≤ n := by
      have := (div_lt_iff₀ hn0').1 hxn
      linarith
    have hsup : (Finset.Icc 1 ⌊x n⌋₊).sup
        (fun j => ⟨|weakLadderTail ν (n - j) / weakLadderTail ν n - 1|, abs_nonneg _⟩ :
          ℕ → ℝ≥0) ≤ ⟨ε / 2, hε2.le⟩ := by
      apply Finset.sup_le
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have hjx : (j : ℝ) ≤ x n := by
        calc
          (j : ℝ) ≤ (⌊x n⌋₊ : ℝ) := by exact_mod_cast hj'.2
          _ ≤ x n := Nat.floor_le (hx n).le
      have hjn : j ≤ n := by exact_mod_cast hjx.trans hxn'
      exact (hn j hj'.1 hjx hjn).le
    have hsup' : (((Finset.Icc 1 ⌊x n⌋₊).sup
        (fun j => ⟨|weakLadderTail ν (n - j) / weakLadderTail ν n - 1|, abs_nonneg _⟩ :
          ℕ → ℝ≥0) : ℝ≥0) : ℝ) ≤ ε / 2 := hsup
    exact hsup'.trans_lt (half_lt_self hε)

/-- Corollary 14 (`cor:utile`). -/
theorem corollary14_entrance_ratio_proof (hν : HX ν L) (x : ℕ → ℝ) (hx : ∀ n, 0 < x n)
    (hsub : Tendsto (fun n : ℕ => x n / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => entranceTail ν n / survivalTail ν ⌈x n⌉₊) atTop (𝓝 0) := by
  have _hx0 : 0 < x 0 := hx 0
  have hs : IsIndexOneStepLaw ν := CauchyFunctionalLimit.indexOneStepLaw hν
  let a := canonicalA ν
  have ha : IsNorming ν a := tendsto_mul_tail_tailQuantile ν hs
  simpa only [entranceTail] using
    cauchy_entrance_ratio_zero hs hν.centered hν.slow.pos hν.slow.measurable
      hν.slow.variation hν.tail ha hsub

/-- Corollary 14 (`cor:utile`). -/
theorem corollary14_big_jump_factor_proof (hν : HX ν L) (ha : IsNorming ν a) :
    Asymptotic atTop (fun n => rightTail ν |b ν a n|)
      (fun n => survivalTail ν n * weakLadderTail ν n) := by
  have hs : IsIndexOneStepLaw ν := CauchyFunctionalLimit.indexOneStepLaw hν
  simpa only [Asymptotic, b] using
    cauchy_bigJump_factor_asymp hs hν.centered hν.slow.pos hν.slow.measurable
      hν.slow.variation hν.tail ha

end CriticalCauchyCondensation

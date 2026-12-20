module

public import CriticalCauchyCondensation.Defs
import CriticalCauchyCondensation.Proofs.Examples

/-!
# Statements of Examples 19 and 28

The offspring law has local tail `μ(n) ~ c / (n² ln(n)²)`. Example 19 gives the orders of
magnitude of the norming `a_n`, the centering `b_n`, the jump tail at `|b_n|`, `P(ζ ≥ n)` and
`P(T₁ > n)`; Example 28 gives the law of the big-jump time `I_n` on the logarithmic scale.
-/

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Probability.RandomWalk
open BGW.StableTrees BGW.StableTrees.IndexOne
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {c : ℝ} {a : ℕ → ℝ}

/-- The hypothesis of Examples 19 and 28: `μ` is critical and `μ(n) ~ c / (n² ln(n)²)` with
`c > 0`. -/
structure LogSquaredLocal (μ : PMF ℕ) (c : ℝ) : Prop where
  critical : IsCritical μ
  pos : 0 < c
  localMass : Asymptotic atTop (fun n : ℕ => (μ n).toReal)
    (fun n => c / ((n : ℝ) ^ 2 * Real.log n ^ 2))

/-- Example 19 (`ex:1`). The paper prints `P(|X| ≥ b_n)`, read here with `|b_n|` since
`b_n < 0`, and the constants `1 / (c² n)` and `c² / ln(n)` for the last two estimates;
Lemma 17 gives `1 / (c n)` and `c / ln(n)`. -/
theorem example19_orders (hμ : LogSquaredLocal μ c) (ha : IsNorming (stepLaw μ) a) :
    Asymptotic atTop a (fun n => c * n / Real.log n ^ 2) ∧
    Asymptotic atTop (b (stepLaw μ) a) (fun n => -(c * n / Real.log n)) ∧
    Asymptotic atTop (fun n => (stepLaw μ).real {z : ℤ | |b (stepLaw μ) a n| ≤ |(z : ℝ)|})
      (fun n => 1 / (n * Real.log n)) ∧
    Asymptotic atTop (survivalTail (stepLaw μ)) (fun n => 1 / (c * n)) ∧
    Asymptotic atTop (weakLadderTail (stepLaw μ)) (fun n => c / Real.log n) := by
  exact example19_orders_proof ⟨hμ.critical, hμ.pos, hμ.localMass⟩ ha

/-- Example 28. `ln(I_n) / ln(n)` converges in distribution to the uniform law on `[0, 1]`,
where `I_n` is the last weak ladder time of the free walk through time `n`; `I_n` has the law of
the time of the big jump of `Z^(n)` in the paper's wording (the jump is the increment from
`I_n` to `I_n + 1`). When `I_n ∈ {0, 1}` the quantity is
`0`, an event of vanishing probability. -/
theorem example28_log_ladder (hμ : LogSquaredLocal μ c) :
    Weakly (fun n => (walkLaw (stepLaw μ)).map (fun ω => Real.log (I n ω) / Real.log n))
      (volume.restrict (Icc (0 : ℝ) 1)) := by
  exact example28_log_ladder_proof ⟨hμ.critical, hμ.pos, hμ.localMass⟩

end CriticalCauchyCondensation

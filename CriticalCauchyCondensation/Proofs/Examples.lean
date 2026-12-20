module

public import CriticalCauchyCondensation.Proofs.Examples.Analysis
public import CriticalCauchyCondensation.Proofs.Examples.Ladder

/-!
# Proofs of Examples 19 and 28
-/

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Probability.RandomWalk
open BGW.StableTrees BGW.StableTrees.IndexOne
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {c : ℝ} {a : ℕ → ℝ}

/-- Example 19 (`ex:1`). -/
theorem example19_orders_proof (hμ : Examples.LogSquaredHyp μ c) (ha : IsNorming (stepLaw μ) a) :
    Asymptotic atTop a (fun n => c * n / Real.log n ^ 2) ∧
    Asymptotic atTop (b (stepLaw μ) a) (fun n => -(c * n / Real.log n)) ∧
    Asymptotic atTop (fun n => (stepLaw μ).real {z : ℤ | |b (stepLaw μ) a n| ≤ |(z : ℝ)|})
      (fun n => 1 / (n * Real.log n)) ∧
    Asymptotic atTop (survivalTail (stepLaw μ)) (fun n => 1 / (c * n)) ∧
    Asymptotic atTop (weakLadderTail (stepLaw μ)) (fun n => c / Real.log n) :=
  Examples.orders_logSquared hμ ha

/-- Example 28. -/
theorem example28_log_ladder_proof (hμ : Examples.LogSquaredHyp μ c) :
    Weakly (fun n => (walkLaw (stepLaw μ)).map (fun ω => Real.log (I n ω) / Real.log n))
      (volume.restrict (Icc (0 : ℝ) 1)) :=
  Examples.weak_log_ladder hμ

end CriticalCauchyCondensation

module

public import CriticalCauchyCondensation.Public.Defs
import CriticalCauchyCondensation.Proofs.PublicStatements

/-!
# Public statements for condensation in critical Cauchy BGW trees

Statements of Theorems 1–6 and Corollary 34 of I. Kortchemski and L. Richier,
arXiv:1804.10183v3 (numbering follows that version). The file has nine statements, since
Theorems 1 and 5 are each split in two. The tree limits use BGW trees conditioned on having
exactly n or at least n vertices. The map limit uses the free-perimeter Boltzmann law
conditioned on perimeter at least 2k.

Deliberate deviations from the printed paper:
* Theorem 1 (maximal degree): the limit of (Δ − |bₙ|)/aₙ is −C₁ − (1 − γ_E), where the paper
  prints C₁; γ_E is Euler's constant.
* Theorem 5 is stated in two forms: with Λ normalized by P(S₁ < 0, …, Sₙ < 0) ∼ 1/Λ(n), and
  with the hypothesis that Λ is a slowly varying function for which the local statement of
  Theorem 2 holds.
* Corollary 34: the face weights are q*ₖ = ¼ · 6^{1−k} · Γ(k − 3/2) / Γ(k + 1/2) · 1_{k ≥ 2}
  (the paper's printed Γ(k + 5/2) is a misprint); the Boltzmann law is the free-perimeter law
  with external-face fugacity 1/6 per half-perimeter; and the boundary carries the intrinsic
  metric of the graph of external-face edges (the scoop graph, with pinch points identified).

Lean conventions: division by zero is 0, and conditioning on an event of zero or infinite mass
gives the zero measure. Every statement is an eventual limit, so such junk values at finitely
many n do not matter.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalCauchyCondensation.Public

variable {μ : PMF ℕ} {L : ℝ → ℝ} {a : ℕ → ℝ}

/-- Theorem 1 (`thm:loop-local`), maximal degree. Under `treeExact μ n`, `(Δ − |bₙ|) / aₙ`
converges weakly to `−C₁ − (1 − γ_E)`, where `Δ` is the maximal out-degree, `C₁ ∼ ρ` and `γ_E`
is Euler's constant. The paper prints `C₁` as the limit; the term `1 − γ_E` is a correction. The
law `ρ` of `C₁` is unique (`IsCauchyOneLaw`). -/
theorem theorem1_max_degree (hμ : HμLoc μ L) (ha : IsNorming (stepLaw μ) a) :
    ∃ ρ : Measure ℝ, IsCauchyOneLaw ρ ∧
      Weakly
        (fun n => (treeExact μ n).map (fun t => ((maxDegree t : ℝ) - |b (stepLaw μ) a n|) / a n))
        (maxFluctuationLaw ρ) := by exact theorem1_max_degree_proof hμ ha

/-- Theorem 1 (`thm:loop-local`), looptree. Under `treeExact μ n`, the looptree with distances
multiplied by `1 / |bₙ|` converges weakly, in the Gromov–Hausdorff sense, to the circle of
circumference `1`. Circumference `1` is the right normalization, because the cycle of a vertex of
degree `Δ` has about `Δ` vertices. -/
theorem theorem1_looptree (hμ : HμLoc μ L) (ha : IsNorming (stepLaw μ) a) :
    Weakly (fun n => (treeExact μ n).map (scaledLoop (1 / |b (stepLaw μ) a n|)))
      (Measure.dirac (circleGH 1)) := by exact theorem1_looptree_proof hμ ha

/-- Theorem 2 (`thm:height-local`). There is a slowly varying `Λ → ∞` such that, under
`treeExact μ n`, the depth of the first vertex of maximal degree divided by `Λ(n)` converges
weakly to the rate-one exponential law. -/
theorem theorem2_height (hμ : HμLoc μ L) :
    ∃ Λ : ℝ → ℝ, Slow Λ ∧ Tendsto Λ atTop atTop ∧
      Weakly (fun n => (treeExact μ n).map (fun t => (maxDegreeDepth t : ℝ) / Λ n)) expOne := by exact theorem2_height_proof hμ

/-- Theorem 3 (`thm:degrees-local`). Under `treeExact μ n`, the vector `degreeVector` (the
maximal degree over `|bₙ|` and the next `k` ranked degrees over `aₙ`) converges weakly to
`localDegreeLimit k`. -/
theorem theorem3_degrees (hμ : HμLoc μ L) (ha : IsNorming (stepLaw μ) a) (k : ℕ) :
    Weakly (fun n => (treeExact μ n).map (degreeVector a (stepLaw μ) n k))
      (localDegreeLimit k) := by exact theorem3_degrees_proof hμ ha k

/-- Theorem 4 (`thm:loop-tail`). Under `treeAtLeast μ n`, the looptree with distances multiplied
by `1 / |bₙ|` converges weakly, in the Gromov–Hausdorff sense, to the law of the circle of
circumference `J`, where `P(J ≥ x) = 1 / x` for `x ≥ 1`. -/
theorem theorem4_looptree (hμ : Hμ μ L) (ha : IsNorming (stepLaw μ) a) :
    Weakly (fun n => (treeAtLeast μ n).map (scaledLoop (1 / |b (stepLaw μ) a n|)))
      (JLaw.map circleGH) := by exact theorem4_looptree_proof hμ ha

/-- Theorem 5 (`thm:height-tail`), first form. The slowly varying function `Λ` is normalized by
`P(S₁ < 0, …, Sₙ < 0) ∼ 1 / Λ(n)` (`weakLadderTail`). Under `treeAtLeast μ n`, the depth of the
first vertex of maximal degree divided by `Λ(n)` converges weakly to the rate-one exponential
law. The paper only requires `Λ` to be the scale of Theorem 2; that reading is
`theorem5_height_with_local_scale`. -/
theorem theorem5_height (hμ : Hμ μ L) {Λ : ℝ → ℝ} (hΛ : Slow Λ)
    (hscale : Asymptotic atTop (weakLadderTail (stepLaw μ)) (fun n => 1 / Λ n)) :
    Weakly (fun n => (treeAtLeast μ n).map (fun t => (maxDegreeDepth t : ℝ) / Λ n)) expOne := by exact theorem5_height_proof hμ hΛ hscale

/-- Theorem 5 (`thm:height-tail`), second form, read literally. Here `Λ` is any slowly varying
function for which the local statement (the conclusion of Theorem 2) holds for `treeExact μ n`;
this is assumed under `Hμ` only, not `HμLoc`. If `treeExact μ n` is the zero measure for
infinitely many `n` (for example when `μ` has arithmetic support), `hlocal` is false and the
statement is vacuous. -/
theorem theorem5_height_with_local_scale (hμ : Hμ μ L) {Λ : ℝ → ℝ} (hΛ : Slow Λ)
    (hlocal : Weakly (fun n => (treeExact μ n).map (fun t => (maxDegreeDepth t : ℝ) / Λ n)) expOne) :
    Weakly (fun n => (treeAtLeast μ n).map (fun t => (maxDegreeDepth t : ℝ) / Λ n)) expOne := by exact theorem5_height_with_local_scale_proof hμ hΛ hlocal

/-- Theorem 6 (`thm:degrees-tail`). Under `treeAtLeast μ n`, the vector `degreeVector` (the
maximal degree over `|bₙ|` and the next `k` ranked degrees over `aₙ`) converges weakly to
`tailDegreeLimit k`. -/
theorem theorem6_degrees (hμ : Hμ μ L) (ha : IsNorming (stepLaw μ) a) (k : ℕ) :
    Weakly (fun n => (treeAtLeast μ n).map (degreeVector a (stepLaw μ) n k))
      (tailDegreeLimit k) := by exact theorem6_degrees_proof hμ ha k

/-- Corollary 34 (`cor:ScalingNonGeneric`). There is a slowly varying `L* → ∞` such that the
intrinsic boundary metric (`boundary`) of a map drawn from `mapAtLeast k`, with distances
multiplied by `L*(k) / k`, converges weakly, in the Gromov–Hausdorff sense, to the law of the
circle of circumference `J`, where `P(J ≥ x) = 1 / x` for `x ≥ 1`. The conventions for `qStar`,
`mapAtLeast` and `boundary` differ from the printed text as described there. -/
theorem corollary34_boundary :
    ∃ Lstar : ℝ → ℝ, Slow Lstar ∧ Tendsto Lstar atTop atTop ∧
      Weakly (fun k : ℕ => (mapAtLeast k).map (fun M => scaleGH (Lstar k / k) (boundary M)))
        (JLaw.map circleGH) := by exact corollary34_boundary_proof

end CriticalCauchyCondensation.Public

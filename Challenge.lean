module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.List.Lex
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.MetricSpace.GromovHausdorff

/-!
# Condensation in critical Cauchy Bienaymé–Galton–Watson trees

Statements of Theorems 1–6 and Corollary 34 of I. Kortchemski and L. Richier,
arXiv:1804.10183v3 (numbering follows that version). The file has nine statements, since
Theorems 1 and 5 are each split in two. The tree limits use BGW trees conditioned on having
exactly n or at least n vertices. The map limit uses the free-perimeter Boltzmann law
conditioned on perimeter at least 2k. This file depends only on Mathlib.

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

@[expose] public section

noncomputable section

open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
-- Classical decidability is used by some definitions below (for example `firstMaxVertex`).
open Classical

namespace CriticalCauchyCondensation.Public

/-! ## Offspring and limit laws -/

/-- Ratio asymptotics along a specified filter: `f i / g i → 1`. Division by zero is `0` in
Lean, so `g i = 0` makes the ratio `0`; only the behaviour along the filter matters. -/
def Asymptotic {ι : Type*} (l : Filter ι) (f g : ι → ℝ) : Prop :=
  Tendsto (fun i => f i / g i) l (𝓝 1)

/-- A measurable function, positive on `(0, ∞)` and slowly varying at infinity. -/
structure Slow (L : ℝ → ℝ) : Prop where
  pos : ∀ x > 0, 0 < L x
  measurable : Measurable L
  variation : ∀ c : ℝ, 0 < c → Tendsto (fun x : ℝ => L (c * x) / L x) atTop (𝓝 1)

/-- The offspring mean is one: `∑ j · μ(j) = 1`. -/
def IsCritical (μ : PMF ℕ) : Prop :=
  ∑' j : ℕ, (j : ℝ≥0∞) * μ j = 1

/-- Criticality and the tail asymptotics `μ[n, ∞) ∼ L(n) / n` (eq:hypmu). The paper's
non-degeneracy assumptions `μ(0) > 0` and `μ(0) + μ(1) < 1` are not assumed here: they follow
from mean one together with `L > 0`. -/
structure Hμ (μ : PMF ℕ) (L : ℝ → ℝ) : Prop where
  critical : IsCritical μ
  slow : Slow L
  tail : Asymptotic atTop (fun n : ℕ => μ.toMeasure.real (Ici n))
    (fun n => L n / n)

/-- Criticality and the local mass asymptotics `μ(n) ∼ L(n) / n²` (eq:hypmustar). As for `Hμ`,
non-degeneracy of `μ` follows. -/
structure HμLoc (μ : PMF ℕ) (L : ℝ → ℝ) : Prop where
  critical : IsCritical μ
  slow : Slow L
  localMass : Asymptotic atTop (fun n : ℕ => (μ n).toReal)
    (fun n => L n / (n : ℝ)^2)

/-- The increment law of the associated random walk: the law of `k − 1` when `k ∼ μ`, that is
the number of children minus one. -/
def stepLaw (μ : PMF ℕ) : Measure ℤ :=
  μ.toMeasure.map (fun k : ℕ => (k : ℤ) - 1)

/-- The closed-tail normalization `n · ν[aₙ, ∞) → 1` for the walk increments (the first half
of eq:defanbn). The sequence `a` is a hypothesis of the theorems, not a fixed sequence. -/
def IsNorming (ν : Measure ℤ) (a : ℕ → ℝ) : Prop :=
  Tendsto (fun n : ℕ => (n : ℝ) * ν.real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1)

/-- The truncated centering `bₙ = n · ∫ z · 1{|z| ≤ aₙ} dν(z)` of eq:defanbn. It is `0` if
`n = 0` or `aₙ < 0`. The theorems use `|bₙ|`. -/
def b (ν : Measure ℤ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  n * ∫ z : ℤ, (if |(z : ℝ)| ≤ a n then (z : ℝ) else 0) ∂ν

/-- The probability `P(S₁ < 0, …, Sₙ < 0)` that all of the first n partial sums of a walk with
step law `ν` are strictly negative. This is `P(T > n)`, where `T = inf {j ≥ 1 : Sⱼ ≥ 0}` is the
first weak ascending ladder epoch. The paper writes `P(T ≥ n)`; the index shift does not matter
asymptotically because `Λ` is slowly varying. The value at `n = 0` is `1`. -/
def weakLadderTail (ν : Measure ℤ) (n : ℕ) : ℝ :=
  (Measure.pi (fun _ : Fin n => ν)).real
    {ω | ∀ k : Fin n, (∑ j : Fin n, if j ≤ k then ω j else 0) < 0}

/-- Weak convergence against bounded continuous real functions. The measures are not required
to be probability measures; the integrals are Bochner integrals. -/
def Weakly {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (laws : ℕ → Measure E) (limit : Measure E) : Prop :=
  ∀ f : BoundedContinuousFunction E ℝ,
    Tendsto (fun n => ∫ x, f x ∂laws n) atTop (𝓝 (∫ x, f x ∂limit))

/-- The spectrally positive index-one stable law C₁, specified by its Laplace transform
`E[e^{−s C₁}] = e^{s ln s}` for `s > 0`. This transform determines the law, so `ρ` is unique. -/
def IsCauchyOneLaw (ρ : Measure ℝ) : Prop :=
  IsProbabilityMeasure ρ ∧ ∀ s : ℝ, 0 < s →
    Integrable (fun x => Real.exp (-(s * x))) ρ ∧
      (∫ x, Real.exp (-(s * x)) ∂ρ) = Real.exp (s * Real.log s)

/-- The pushforward of `ρ` under `x ↦ −x − (1 − γ_E)`: the law of `−C₁ − (1 − γ_E)` when
`C₁ ∼ ρ`. The shift by Euler's constant `γ_E` corrects the paper's Theorem 1. -/
def maxFluctuationLaw (ρ : Measure ℝ) : Measure ℝ :=
  ρ.map (fun x => -x - (1 - Real.eulerMascheroniConstant))

/-- The rate-one exponential law. -/
abbrev expOne : Measure ℝ := expMeasure 1

/-- The Pareto law with density `x⁻²` on `[1, ∞)`, that is with upper tail `1 / x` for `x ≥ 1`. -/
abbrev JLaw : Measure ℝ := paretoMeasure 1 1

/-! ## Finite plane trees -/

/-- A finite rooted plane tree as a set of vertex addresses. Appending i selects the child
with zero-based index i. The root is present, and every address has its parent and all its
earlier siblings in the tree. -/
structure PlaneTree where
  vertices : Finset (List ℕ)
  root_mem : [] ∈ vertices
  parent_mem : ∀ p i, p ++ [i] ∈ vertices → p ∈ vertices
  earlier_mem : ∀ p i j, p ++ [i] ∈ vertices → j < i → p ++ [j] ∈ vertices

/-- The discrete σ-algebra on the countable type `PlaneTree`. -/
instance planeTreeMeasurableSpace : MeasurableSpace PlaneTree := ⊤

/-- The one-vertex tree. -/
def leaf : PlaneTree :=
  ⟨{[]}, Finset.mem_singleton_self _, by simp, by simp⟩

/-- The number of vertices. -/
def size (t : PlaneTree) : ℕ := t.vertices.card

/-- The number of children of the address `p`, for `p` in the tree. The value is `0` for
addresses outside the tree. -/
def outDegree (t : PlaneTree) (p : List ℕ) : ℕ :=
  (t.vertices.filter (fun v => ∃ i : ℕ, v = p ++ [i])).card

/-- The largest out-degree. -/
def maxDegree (t : PlaneTree) : ℕ :=
  t.vertices.sup (outDegree t)

/-- The `i`-th largest out-degree (0-based, so index `0` is the maximum), counted with
multiplicity and extended by zeros. -/
def rankedDegree (t : PlaneTree) (i : ℕ) : ℕ :=
  (((t.vertices.toList.map (outDegree t)).mergeSort (· ≥ ·))[i]?).getD 0

/-- The first vertex of maximum out-degree in depth-first order, which is lexicographic
order on addresses. -/
def firstMaxVertex (t : PlaneTree) : List ℕ :=
  (((t.vertices.filter (fun v => outDegree t v = maxDegree t)).toList.mergeSort
    (fun u v => decide (u = v ∨ List.Lex (· < ·) u v))).head?).getD []

/-- The depth of the first vertex of maximum out-degree. -/
def maxDegreeDepth (t : PlaneTree) : ℕ := (firstMaxVertex t).length

/-- The BGW mass of each finite tree is the product of its offspring probabilities
(eq:def_GW). For critical `μ ≠ δ₁` this is a probability measure on finite trees. -/
def treeLaw (μ : PMF ℕ) : Measure PlaneTree :=
  Measure.sum fun t : PlaneTree => (∏ v ∈ t.vertices, μ (outDegree t v)) • Measure.dirac t

/-- The BGW law conditioned to have exactly `n` vertices. Conditioning on a null event gives the
zero measure; this happens for infinitely many `n` when `μ` has arithmetic support. -/
def treeExact (μ : PMF ℕ) (n : ℕ) : Measure PlaneTree :=
  (treeLaw μ)[|{t | size t = n}]

/-- The BGW law conditioned to have at least `n` vertices. The one-vertex tree is a junk-value
fallback for a null event; it differs from `treeExact`, which gives the zero measure there, and
it is not used under `Hμ`, where the event has positive mass. -/
def treeAtLeast (μ : PMF ℕ) (n : ℕ) : Measure PlaneTree :=
  let event := {t : PlaneTree | n ≤ size t}
  if treeLaw μ event = 0 then Measure.dirac leaf else (treeLaw μ)[|event]

/-- The maximal out-degree and the next `k` ranked out-degrees in their respective
normalizations. Write `Δ(0) ≥ Δ(1) ≥ …` for the out-degrees in decreasing order, counted with
multiplicity. The first coordinate is `Δ(0) / |bₙ|`, and coordinate `i : Fin k` (0-based) is
`Δ(i + 1) / aₙ`. -/
def degreeVector (a : ℕ → ℝ) (ν : Measure ℤ) (n k : ℕ) (t : PlaneTree) :
    ℝ × (Fin k → ℝ) :=
  ((maxDegree t : ℝ) / |b ν a n|, fun i => (rankedDegree t (i.val + 1) : ℝ) / a n)

/-- Ranked Poisson atoms for intensity `dt dx / x²` on a time interval of length `r`. Entry `i`
(0-based) is `r / Γ_{i+1}`, where `Γ_{i+1} = e₀ + … + eᵢ`. When `e` is a vector of i.i.d.
rate-one exponential variables, the `Γ_j` are the successive arrival times of a unit-rate Poisson
process and the entries are the `k` largest atoms in decreasing order. Division by zero is `0`
(on a null set). -/
def rankedAtoms (k : ℕ) (r : ℝ) (e : Fin k → ℝ) : Fin k → ℝ :=
  fun i => r / ∑ j : Fin k, if j ≤ i then e j else 0

/-- The limit law in Theorem 3: the law of `(1, rankedAtoms k 1 e)` for `e` a vector of i.i.d.
rate-one exponential variables, that is the first coordinate `1` followed by the ranked atoms
on `[0, 1]`. -/
def localDegreeLimit (k : ℕ) : Measure (ℝ × (Fin k → ℝ)) :=
  (Measure.pi (fun _ : Fin k => expOne)).map (fun e => ((1 : ℝ), rankedAtoms k 1 e))

/-- The limit law in Theorem 6: the law of `(J, rankedAtoms k J e)`, where `J` has law `JLaw`
and `e` is an independent vector of i.i.d. rate-one exponential variables, that is `J` followed
by the ranked atoms on `[0, J]`. -/
def tailDegreeLimit (k : ℕ) : Measure (ℝ × (Fin k → ℝ)) :=
  (JLaw.prod (Measure.pi (fun _ : Fin k => expOne))).map
    (fun z => (z.1, rankedAtoms k z.1 z.2))

/-! ## Gromov–Hausdorff geometry -/

/-- The Borel σ-algebra on `GHSpace`. The instance is scoped: restating the theorems requires
`open scoped CriticalCauchyCondensation.Public`. -/
scoped instance ghMeasurableSpace : MeasurableSpace GHSpace := borel GHSpace

/-- The graph distance of a connected graph gives a metric on its vertices.
Adapted from the random-trees-lean library. -/
@[instance_reducible]
def graphMetric {V : Type} (G : SimpleGraph V) (hG : G.Connected) : MetricSpace V where
  dist u v := (G.dist u v : ℝ)
  dist_self u := by rw [G.dist_self, Nat.cast_zero]
  dist_comm u v := congrArg (fun n : ℕ => (n : ℝ)) (G.dist_comm (u := u) (v := v))
  dist_triangle u v w := by exact_mod_cast hG.dist_triangle (u := u) (v := v) (w := w)
  eq_of_dist_eq_zero h := hG.dist_eq_zero_iff.mp (by exact_mod_cast h)

/-- The GH class of a finite connected graph with its shortest-path metric. -/
def graphGH {V : Type} [Finite V] (G : SimpleGraph V) (hG : G.Connected) : GHSpace :=
  letI : MetricSpace V := graphMetric G hG
  let : Nonempty V := hG.nonempty
  toGHSpace V

/-- Distances scaled by a positive constant, with the original topology.
Adapted from the random-trees-lean library. -/
@[instance_reducible]
def scaledMetric {X : Type} [MetricSpace X] (c : ℝ) (hc : 0 < c) : MetricSpace X :=
  MetricSpace.ofDistTopology (fun x y : X => c * dist x y)
    (fun x => by rw [dist_self, mul_zero])
    (fun x y => congrArg (c * ·) (dist_comm x y))
    (fun x y z => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (dist_triangle x y z) hc.le)
    (by
      intro s
      rw [Metric.isOpen_iff]
      constructor
      · intro hs x hx
        obtain ⟨ε, hε, hb⟩ := hs x hx
        refine ⟨c * ε, mul_pos hc hε, fun y hy => hb ?_⟩
        rw [Metric.mem_ball, dist_comm y x]
        exact (mul_lt_mul_iff_right₀ hc).mp hy
      · intro hs x hx
        obtain ⟨ε, hε, hb⟩ := hs x hx
        refine ⟨ε / c, div_pos hε hc, fun y hy => hb y ?_⟩
        rw [Metric.mem_ball, dist_comm y x] at hy
        exact (mul_comm c (dist x y)).symm ▸ (lt_div_iff₀ hc).mp hy)
    (fun x y h => dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc.ne'))

/-- Rescale all distances in a GH class by `c`. Nonpositive scales give a singleton; in
particular `1 / |bₙ|` with `bₙ = 0` is `0` in Lean and gives a point, which matters only for
small `n`. -/
def scaleGH (c : ℝ) (g : GHSpace) : GHSpace :=
  if hc : 0 < c then
    @toGHSpace g.Rep (scaledMetric c hc) (inferInstance : CompactSpace g.Rep) inferInstance
  else toGHSpace PUnit.{1}

/-- The geodesic circle of circumference `r` (so `circleGH 1` has circumference `1`), totalized
to a point for `r ≤ 0`. -/
def circleGH (r : ℝ) : GHSpace :=
  if hr : 0 < r then
    letI : Fact (0 < r) := ⟨hr⟩
    toGHSpace (AddCircle r)
  else toGHSpace PUnit.{1}

/-- The vertex-carrier looptree. Each vertex forms a cycle with its children in order. -/
def loopGraph (t : PlaneTree) : SimpleGraph {v // v ∈ t.vertices} :=
  SimpleGraph.fromRel fun x y =>
    (∃ p i, x.val = p ++ [i] ∧ y.val = p ++ [i + 1]) ∨
    y.val = x.val ++ [0] ∨
    (0 < outDegree t x.val ∧ y.val = x.val ++ [outDegree t x.val - 1])

/-- The looptree is connected. -/
theorem loopGraph_connected (t : PlaneTree) : (loopGraph t).Connected := by
  let root : {v // v ∈ t.vertices} := ⟨[], t.root_mem⟩
  have reach (p : List ℕ) (hp : p ∈ t.vertices) :
      (loopGraph t).Reachable root ⟨p, hp⟩ := by
    induction p using List.reverseRecOn with
    | nil => exact SimpleGraph.Reachable.refl _
    | append_singleton p i ih =>
      have parent := ih (t.parent_mem p i hp)
      induction i with
      | zero =>
        apply parent.trans (SimpleGraph.Adj.reachable _)
        exact ⟨by simp, Or.inl (Or.inr (Or.inl rfl))⟩
      | succ i ihChild =>
        have hi := t.earlier_mem p (i + 1) i hp (Nat.lt_succ_self i)
        apply (ihChild hi (ih (t.parent_mem p i hi))).trans (SimpleGraph.Adj.reachable _)
        exact ⟨fun h => by simpa using congrArg Subtype.val h,
          Or.inl (Or.inl ⟨p, i, rfl, rfl⟩)⟩
  let : Nonempty {v // v ∈ t.vertices} := ⟨root⟩
  exact ⟨fun x y => (reach x.val x.property).symm.trans (reach y.val y.property)⟩

/-- The looptree with its shortest-path distance multiplied by `c` (a point if `c ≤ 0`). -/
def scaledLoop (c : ℝ) (t : PlaneTree) : GHSpace :=
  scaleGH c (graphGH (loopGraph t) (loopGraph_connected t))

/-! ## Rooted planar maps and the external boundary -/

/-- The set of cycles of a permutation. -/
abbrev Cycles {D : Type} (σ : Equiv.Perm D) := Quotient (Equiv.Perm.SameCycle.setoid σ)

/-- The cycle containing a dart. -/
def cycleOf {D : Type} (σ : Equiv.Perm D) (d : D) : Cycles σ := Quotient.mk _ d

/-- A rooted connected rotation system of genus zero on the darts `Fin (2 * m)`, so `m` is the
number of edges. The permutation `edge` pairs opposite darts and `vertex` rotates darts around
their common origin. The cycles of `vertex` are the vertices and the cycles of `edge.trans vertex`
are the faces; `genus_zero` is Euler's formula. `RootedMap 0` is empty (there is no root dart),
which is why `BoundaryMap` adds a point for the one-vertex map. -/
structure RootedMap (m : ℕ) where
  edge : Equiv.Perm (Fin (2 * m))
  vertex : Equiv.Perm (Fin (2 * m))
  root : Fin (2 * m)
  edge_involutive : ∀ d, edge (edge d) = d
  edge_fixedPointFree : ∀ d, edge d ≠ d
  connected : ∀ d e, ∃ word : List (Equiv.Perm (Fin (2 * m))),
    (∀ g ∈ word, g = edge ∨ g = edge.symm ∨ g = vertex ∨ g = vertex.symm) ∧
      word.foldl (fun x g => g x) d = e
  genus_zero : Nat.card (Cycles vertex) + Nat.card (Cycles (edge.trans vertex)) = m + 2

namespace RootedMap

variable {m : ℕ}

/-- Root-preserving dart relabeling commuting with the two rotations. -/
def Isomorphic (R S : RootedMap m) : Prop :=
  ∃ e : Fin (2 * m) ≃ Fin (2 * m), e R.root = S.root ∧
    (∀ d, e (R.edge d) = S.edge (e d)) ∧ (∀ d, e (R.vertex d) = S.vertex (e d))

/-- The isomorphism classes of rooted rotation systems with m edges. -/
def isoSetoid (m : ℕ) : Setoid (RootedMap m) where
  r := Isomorphic
  iseqv := by
    constructor
    · intro R
      exact ⟨Equiv.refl _, rfl, fun _ => rfl, fun _ => rfl⟩
    · rintro R S ⟨e, hr, he, hv⟩
      refine ⟨e.symm, e.symm_apply_eq.mpr hr.symm, ?_, ?_⟩
      · intro d
        apply e.injective
        simpa only [e.apply_symm_apply] using (he (e.symm d)).symm
      · intro d
        apply e.injective
        simpa only [e.apply_symm_apply] using (hv (e.symm d)).symm
    · rintro R S T ⟨e, hre, he, hve⟩ ⟨f, hrf, hf, hvf⟩
      refine ⟨e.trans f, ?_, ?_, ?_⟩
      · rw [Equiv.trans_apply, hre, hrf]
      · intro d
        rw [Equiv.trans_apply, he, hf, Equiv.trans_apply]
      · intro d
        rw [Equiv.trans_apply, hve, hvf, Equiv.trans_apply]

/-- The face permutation `d ↦ vertex (edge d)` takes a dart to its successor on the face to its
left. This fixes the orientation convention: `vertex` rotates darts clockwise around their
origin. With the opposite convention, left and right (here and in `externalFace`) are exchanged,
which gives the mirror image of every map. -/
def face (R : RootedMap m) : Equiv.Perm (Fin (2 * m)) := R.edge.trans R.vertex

/-- The face containing the reverse dart `edge root` of the root dart. With the convention of
`face`, it is the face to the right of the oriented root. -/
def externalFace (R : RootedMap m) : Cycles R.face := cycleOf R.face (R.edge R.root)

/-- Face degree counts its darts with multiplicity along the boundary walk. -/
def faceDegree (R : RootedMap m) (f : Cycles R.face) : ℕ :=
  Nat.card {d // cycleOf R.face d = f}

/-- Exterior vertices (vertices incident to the external face), identified by their
vertex-rotation cycles. A vertex visited several times by the boundary walk is a single point,
so pinch points are identified. -/
abbrev ExteriorVertex (R : RootedMap m) :=
  {v : Cycles R.vertex // ∃ d, cycleOf R.face d = R.externalFace ∧ cycleOf R.vertex d = v}

/-- The external-face edges on exterior vertices, with loops and multiplicities removed. -/
def boundaryGraph (R : RootedMap m) : SimpleGraph R.ExteriorVertex :=
  SimpleGraph.fromRel fun x y => ∃ d,
    cycleOf R.face d = R.externalFace ∧
    cycleOf R.vertex d = x.val ∧ cycleOf R.vertex (R.edge d) = y.val

/-- The vertex from which an external dart originates. -/
def exteriorOf (R : RootedMap m) (d : Fin (2 * m))
    (hd : cycleOf R.face d = R.externalFace) : R.ExteriorVertex :=
  ⟨cycleOf R.vertex d, ⟨d, hd, rfl⟩⟩

/-- Traversing the external face visits every exterior vertex in a single walk. -/
theorem boundaryGraph_connected (R : RootedMap m) : R.boundaryGraph.Connected := by
  let r := R.edge R.root
  let atPow (n : ℕ) : R.ExteriorVertex :=
    R.exteriorOf ((R.face ^ n) r)
      (Quotient.sound ((Equiv.Perm.SameCycle.refl R.face r).pow_left))
  let : Nonempty R.ExteriorVertex := ⟨atPow 0⟩
  have reach (n : ℕ) : R.boundaryGraph.Reachable (atPow 0) (atPow n) := by
    induction n with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ n ih =>
      apply ih.trans
      by_cases h : atPow n = atPow (n + 1)
      · rw [← h]
      · apply SimpleGraph.Adj.reachable
        refine ⟨h, Or.inl ⟨(R.face ^ n) r, ?_, rfl, ?_⟩⟩
        · exact Quotient.sound ((Equiv.Perm.SameCycle.refl R.face r).pow_left)
        · change cycleOf R.vertex (R.edge ((R.face ^ n) r)) =
            cycleOf R.vertex ((R.face ^ (n + 1)) r)
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact Quotient.sound ((Equiv.Perm.SameCycle.refl R.vertex _).apply_right)
  have reachVertex (v : R.ExteriorVertex) : R.boundaryGraph.Reachable (atPow 0) v := by
    obtain ⟨d, hd, hv⟩ := v.property
    have hcycle : R.face.SameCycle d r := Quotient.exact hd
    obtain ⟨n, hn⟩ := hcycle.symm.exists_nat_pow_eq
    have he : atPow n = v := Subtype.ext (by
      change cycleOf R.vertex ((R.face ^ n) r) = v.val
      rw [hn, hv])
    exact he ▸ reach n
  exact ⟨fun u v => (reachVertex u).symm.trans (reachVertex v)⟩

/-- The boundary of a map as a metric space: the exterior vertices with the intrinsic
shortest-path distance of the graph of external-face edges (the scoop graph reading of the
boundary). It is not the distance induced from the map. -/
def boundaryGH (R : RootedMap m) : GHSpace :=
  graphGH R.boundaryGraph R.boundaryGraph_connected

end RootedMap

/-- Maps up to rooted isomorphism, with `m` edges (`2 * m` darts). The extra point `none`
represents the map with one vertex and no darts, whose perimeter is zero; it is not a
`RootedMap 0`, since that type is empty. -/
abbrev BoundaryMap := Option (Σ m, Quotient (RootedMap.isoSetoid m))

/-- The discrete σ-algebra on the countable type `BoundaryMap`. -/
instance boundaryMapMeasurableSpace : MeasurableSpace BoundaryMap := ⊤

/-- The face weights `q*ₖ = ¼ · 6^{1−k} · Γ(k − 3/2) / Γ(k + 1/2) · 1_{k ≥ 2}` of eqn:Qstar,
written as `6^{1−k} / ((2k − 3)(2k − 1))` for `k ≥ 2` and `0` otherwise. A face of degree `2k`
has weight `q*ₖ`. The paper's printed `Γ(k + 5/2)` is a misprint. -/
def qStar (k : ℕ) : ℝ≥0 :=
  if 2 ≤ k then 1 / (6 ^ (k - 1) * ((2 * k - 3 : ℕ) : ℝ≥0) * ((2 * k - 1 : ℕ) : ℝ≥0)) else 0

/-- Perimeter in darts, that is the degree of the external face, with the one-vertex map having
perimeter zero. It does not depend on the representative `M.out`. -/
def perimeter : BoundaryMap → ℕ
  | none => 0
  | some ⟨_, M⟩ => M.out.faceDegree M.out.externalFace

/-- The Boltzmann weight excludes the external face and applies fugacity `r` per unit of
half-perimeter. An internal face of degree `2j` has weight `q j`, and an odd internal face has
weight zero. The division of the external degree by `2` in ℕ is exact: if all internal faces are
even, so is the external face, because the face degrees add up to the number of darts. The
one-vertex map has weight `1 = r⁰`. Renaming darts preserves the boundary and all face
degrees. -/
def freePerimeterWeight (q : ℕ → ℝ≥0) (r : ℝ≥0) : BoundaryMap → ℝ≥0∞
  | none => 1
  | some ⟨_, M⟩ =>
    let R := M.out
    letI : Fintype (Cycles R.face) := Fintype.ofFinite _
    (r : ℝ≥0∞) ^ (R.faceDegree R.externalFace / 2) *
      ∏ f ∈ Finset.univ.erase R.externalFace,
        if Even (R.faceDegree f) then (q (R.faceDegree f / 2) : ℝ≥0∞) else 0

/-- The unnormalized free-perimeter Boltzmann measure with face weights `q` and external-face
fugacity `r`. -/
def freePerimeterMeasure (q : ℕ → ℝ≥0) (r : ℝ≥0) : Measure BoundaryMap :=
  Measure.sum fun M : BoundaryMap => freePerimeterWeight q r M • Measure.dirac M

/-- The free-perimeter Boltzmann law with face weights `qStar` and external-face fugacity `1/6`
per half-perimeter, conditioned on perimeter at least `2 * k`. For `k = 0` the event contains
every map, including the one-vertex map. The paper's text (unit weight on the external face) is
replaced by fugacity `1/6`, since unit weight does not give a normalizable law. Conditioning on
an event of zero or infinite mass would give the zero measure. -/
def mapAtLeast (k : ℕ) : Measure BoundaryMap :=
  (freePerimeterMeasure qStar (1 / 6))[|{M | 2 * k ≤ perimeter M}]

/-- The metric boundary of a map as a GH class, with the intrinsic metric of `boundaryGH`. The
one-vertex map gives a singleton. The value does not depend on the representative chosen by
`Quotient.out`. -/
def boundary : BoundaryMap → GHSpace
  | none => toGHSpace PUnit.{1}
  | some ⟨_, M⟩ => M.out.boundaryGH

end CriticalCauchyCondensation.Public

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
        (maxFluctuationLaw ρ) := by sorry

/-- Theorem 1 (`thm:loop-local`), looptree. Under `treeExact μ n`, the looptree with distances
multiplied by `1 / |bₙ|` converges weakly, in the Gromov–Hausdorff sense, to the circle of
circumference `1`. Circumference `1` is the right normalization, because the cycle of a vertex of
degree `Δ` has about `Δ` vertices. -/
theorem theorem1_looptree (hμ : HμLoc μ L) (ha : IsNorming (stepLaw μ) a) :
    Weakly (fun n => (treeExact μ n).map (scaledLoop (1 / |b (stepLaw μ) a n|)))
      (Measure.dirac (circleGH 1)) := by sorry

/-- Theorem 2 (`thm:height-local`). There is a slowly varying `Λ → ∞` such that, under
`treeExact μ n`, the depth of the first vertex of maximal degree divided by `Λ(n)` converges
weakly to the rate-one exponential law. -/
theorem theorem2_height (hμ : HμLoc μ L) :
    ∃ Λ : ℝ → ℝ, Slow Λ ∧ Tendsto Λ atTop atTop ∧
      Weakly (fun n => (treeExact μ n).map (fun t => (maxDegreeDepth t : ℝ) / Λ n)) expOne := by sorry

/-- Theorem 3 (`thm:degrees-local`). Under `treeExact μ n`, the vector `degreeVector` (the
maximal degree over `|bₙ|` and the next `k` ranked degrees over `aₙ`) converges weakly to
`localDegreeLimit k`. -/
theorem theorem3_degrees (hμ : HμLoc μ L) (ha : IsNorming (stepLaw μ) a) (k : ℕ) :
    Weakly (fun n => (treeExact μ n).map (degreeVector a (stepLaw μ) n k))
      (localDegreeLimit k) := by sorry

/-- Theorem 4 (`thm:loop-tail`). Under `treeAtLeast μ n`, the looptree with distances multiplied
by `1 / |bₙ|` converges weakly, in the Gromov–Hausdorff sense, to the law of the circle of
circumference `J`, where `P(J ≥ x) = 1 / x` for `x ≥ 1`. -/
theorem theorem4_looptree (hμ : Hμ μ L) (ha : IsNorming (stepLaw μ) a) :
    Weakly (fun n => (treeAtLeast μ n).map (scaledLoop (1 / |b (stepLaw μ) a n|)))
      (JLaw.map circleGH) := by sorry

/-- Theorem 5 (`thm:height-tail`), first form. The slowly varying function `Λ` is normalized by
`P(S₁ < 0, …, Sₙ < 0) ∼ 1 / Λ(n)` (`weakLadderTail`). Under `treeAtLeast μ n`, the depth of the
first vertex of maximal degree divided by `Λ(n)` converges weakly to the rate-one exponential
law. The paper only requires `Λ` to be the scale of Theorem 2; that reading is
`theorem5_height_with_local_scale`. -/
theorem theorem5_height (hμ : Hμ μ L) {Λ : ℝ → ℝ} (hΛ : Slow Λ)
    (hscale : Asymptotic atTop (weakLadderTail (stepLaw μ)) (fun n => 1 / Λ n)) :
    Weakly (fun n => (treeAtLeast μ n).map (fun t => (maxDegreeDepth t : ℝ) / Λ n)) expOne := by sorry

/-- Theorem 5 (`thm:height-tail`), second form, read literally. Here `Λ` is any slowly varying
function for which the local statement (the conclusion of Theorem 2) holds for `treeExact μ n`;
this is assumed under `Hμ` only, not `HμLoc`. If `treeExact μ n` is the zero measure for
infinitely many `n` (for example when `μ` has arithmetic support), `hlocal` is false and the
statement is vacuous. -/
theorem theorem5_height_with_local_scale (hμ : Hμ μ L) {Λ : ℝ → ℝ} (hΛ : Slow Λ)
    (hlocal : Weakly (fun n => (treeExact μ n).map (fun t => (maxDegreeDepth t : ℝ) / Λ n)) expOne) :
    Weakly (fun n => (treeAtLeast μ n).map (fun t => (maxDegreeDepth t : ℝ) / Λ n)) expOne := by sorry

/-- Theorem 6 (`thm:degrees-tail`). Under `treeAtLeast μ n`, the vector `degreeVector` (the
maximal degree over `|bₙ|` and the next `k` ranked degrees over `aₙ`) converges weakly to
`tailDegreeLimit k`. -/
theorem theorem6_degrees (hμ : Hμ μ L) (ha : IsNorming (stepLaw μ) a) (k : ℕ) :
    Weakly (fun n => (treeAtLeast μ n).map (degreeVector a (stepLaw μ) n k))
      (tailDegreeLimit k) := by sorry

/-- Corollary 34 (`cor:ScalingNonGeneric`). There is a slowly varying `L* → ∞` such that the
intrinsic boundary metric (`boundary`) of a map drawn from `mapAtLeast k`, with distances
multiplied by `L*(k) / k`, converges weakly, in the Gromov–Hausdorff sense, to the law of the
circle of circumference `J`, where `P(J ≥ x) = 1 / x` for `x ≥ 1`. The conventions for `qStar`,
`mapAtLeast` and `boundary` differ from the printed text as described there. -/
theorem corollary34_boundary :
    ∃ Lstar : ℝ → ℝ, Slow Lstar ∧ Tendsto Lstar atTop atTop ∧
      Weakly (fun k : ℕ => (mapAtLeast k).map (fun M => scaleGH (Lstar k / k) (boundary M)))
        (JLaw.map circleGH) := by sorry

end CriticalCauchyCondensation.Public

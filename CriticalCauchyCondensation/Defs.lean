module

public import BGW.LocallyFinite.NongenericHeight
public import BGW.LocallyFinite.NongenericHeightAuxRenewal
public import BGW.Looptrees.CircleLimit
public import BGW.Probability.PoissonRandomMeasure
public import BGW.RandomMaps.ScoopLawAuxFree
public import BGW.Skorokhod.DLocBasic
public import BGW.Skorokhod.VervaatStep
public import BGW.StableTrees.IndexOne.Limit
public import BGW.StableTrees.IndexOne.MeanderTV
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Topology.Algebra.Order.Floor

@[expose] public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.MetricMeasure
open BGW.Probability.RandomWalk BGW.RandomMaps BGW.Skorokhod BGW.StableTrees
open BGW.StableTrees.IndexOne Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance : MeasurableSpace GHSpace := borel GHSpace
local instance : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

/-- Ratio asymptotics along a specified filter. -/
def Asymptotic {ι : Type*} (l : Filter ι) (f g : ι → ℝ) : Prop :=
  Tendsto (fun i => f i / g i) l (𝓝 1)

/-- A positive, measurable slowly varying function. -/
structure Slow (L : ℝ → ℝ) : Prop where
  pos : ∀ x > 0, 0 < L x
  measurable : Measurable L
  variation : SlowlyVarying L

/-- `eq:hypmu`, with the slowly varying function retained as a parameter. -/
structure Hμ (μ : PMF ℕ) (L : ℝ → ℝ) : Prop where
  critical : IsCritical μ
  slow : Slow L
  tail : Asymptotic atTop (fun n : ℕ => μ.toMeasure.real (Ici n))
    (fun n => L n / n)

/-- `eq:hypmustar`, with the slowly varying function retained as a parameter. -/
structure HμLoc (μ : PMF ℕ) (L : ℝ → ℝ) : Prop where
  critical : IsCritical μ
  slow : Slow L
  localMass : Asymptotic atTop (fun n : ℕ => (μ n).toReal) (fun n => L n / (n : ℝ)^2)

/-- The integer increment hypothesis `eq:hypX`. -/
structure HX (ν : Measure ℤ) (L : ℝ → ℝ) : Prop where
  skipFree : ν (Iio (-1)) = 0
  integrable : Integrable (fun z : ℤ => (z : ℝ)) ν
  centered : (∫ z, (z : ℝ) ∂ν) = 0
  slow : Slow L
  tail : Asymptotic atTop (rightTail ν) (fun x => L x / x)

/-- The local increment hypothesis `eq:hypXstar`. -/
structure HXLoc (ν : Measure ℤ) (L : ℝ → ℝ) : Prop where
  skipFree : ν (Iio (-1)) = 0
  integrable : Integrable (fun z : ℤ => (z : ℝ)) ν
  centered : (∫ z, (z : ℝ) ∂ν) = 0
  slow : Slow L
  localMass : Asymptotic atTop (fun k : ℕ => ν.real {(k : ℤ)})
    (fun k => L k / (k : ℝ)^2)

/-- The paper allows any norming with the specified closed-tail normalization. -/
def IsNorming (ν : Measure ℤ) (a : ℕ → ℝ) : Prop :=
  Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)

abbrev canonicalA := BGW.StableTrees.Attraction.tailQuantile
abbrev b := truncCentering
abbrev ellStar := indexOneIntegratedTail

/-- Weak convergence tested against bounded continuous functions. -/
def Weakly {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (laws : ℕ → Measure E) (limit : Measure E) : Prop :=
  ∀ f : BoundedContinuousFunction E ℝ,
    Tendsto (fun n => ∫ x, f x ∂laws n) atTop (𝓝 (∫ x, f x ∂limit))

/-- Convergence in probability to zero, expressed for the laws of the individual variables. -/
def InProbabilityZero {Ω : Type*} [MeasurableSpace Ω]
    (laws : ℕ → Measure Ω) (observables : ℕ → Ω → ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun n => (laws n).real {ω | ε < |observables n ω|}) atTop (𝓝 0)

/-- The Pareto law with upper tail `1 / x` on `x ≥ 1`. -/
abbrev JLaw : Measure ℝ := paretoMeasure 1 1

abbrev expOne : Measure ℝ := expMeasure 1

/-- The fluctuation law with the paper's maximum-degree statistic and truncated centering. -/
def maxFluctuationLaw : Measure ℝ :=
  (stableLawOne : Measure ℝ).map (fun x => -x - (1 - Real.eulerMascheroniConstant))

/-- The BGW law on finite plane trees, using the existing finite decoder. -/
def treeLaw (μ : PMF ℕ) : Measure PlaneTree :=
  (BGW.LocallyFinite.bienaymeLaw μ.toMeasure).map finiteTreeOrLeaf

/-- The exact-size conditioned tree law. -/
abbrev treeExact (μ : PMF ℕ) (n : ℕ) : Measure PlaneTree :=
  BGW.LocallyFinite.sizeConditionedPlaneTreeLaw μ.toMeasure n

/-- The at-least-size conditioned tree law. -/
abbrev treeAtLeast (μ : PMF ℕ) (n : ℕ) : Measure PlaneTree :=
  (tailPlaneTreeLaw μ n : Measure PlaneTree)

abbrev Δ := PlaneTree.maxDegree
abbrev Hstar := PlaneTree.maxDegreeDepth

/-- Zero-based depth-first index of the first vertex of maximum out-degree. -/
def Ustar (t : PlaneTree) : ℕ := t.vertices.idxOf t.maxDegreeVertex

/-- Out-degrees in decreasing order, including multiplicities. -/
def rankedDegree (t : PlaneTree) (i : ℕ) : ℕ :=
  (t.degrees.mergeSort (· ≥ ·))[i]?.getD 0

def degreeVector (a : ℕ → ℝ) (ν : Measure ℤ) (n k : ℕ) (t : PlaneTree) :
    ℝ × (Fin k → ℝ) :=
  ((Δ t : ℝ) / |b ν a n|, fun i => (rankedDegree t (i.val + 1) : ℝ) / a n)

/-- Reciprocals of the successive arrival times of a unit-rate Poisson process.
Multiplying by the horizon gives the ranked atoms on that horizon for intensity `dt dx/x²`. -/
def rankedAtoms (k : ℕ) (r : ℝ) (e : Fin k → ℝ) : Fin k → ℝ :=
  fun i => r / ∑ j : Fin k, if j ≤ i then e j else 0

def localDegreeLimit (k : ℕ) : Measure (ℝ × (Fin k → ℝ)) :=
  (Measure.pi (fun _ : Fin k => expOne)).map (fun e => ((1 : ℝ), rankedAtoms k 1 e))

def tailDegreeLimit (k : ℕ) : Measure (ℝ × (Fin k → ℝ)) :=
  (JLaw.prod (Measure.pi (fun _ : Fin k => expOne))).map
    (fun z => (z.1, rankedAtoms k z.1 z.2))

/-- The vertex-carrier looptree of the paper. -/
abbrev Loop := LoopPrimePoint

abbrev S₁ : GHSpace := circleGH 1

/-- Multiply all distances in a compact metric space by a positive scale. -/
def scaleGH (c : ℝ) (g : GHSpace) : GHSpace :=
  if hc : 0 < c then toGHSpace (ScaledMetric (⟨c, hc⟩ : Ioi (0 : ℝ)) g.Rep)
  else toGHSpace PUnit.{1}

def scaledLoop (c : ℝ) (t : PlaneTree) : GHSpace :=
  scaleGH c (toGHSpace (Loop t))

abbrev Increments := ℕ → ℤ

/-- The independent increment sequence, with coordinate zero denoting the first jump. -/
def walkLaw (ν : Measure ℤ) : Measure Increments := Measure.infinitePi (fun _ : ℕ => ν)

abbrev W := walkPath
abbrev ζ := walkHitting
abbrev I := lastWeakLadder

/-- The number of weak records through time `n`, including time zero. -/
def H (n : ℕ) (ω : Increments) : ℕ :=
  BGW.LocallyFinite.NongenericHeight.recordCount ω n + 1

/-- The weak ladder epochs with value infinity when the next record never occurs. -/
def T (ω : Increments) : ℕ → ℕ∞
  | 0 => 0
  | i + 1 => sInf {j | ∃ k l : ℕ, (k : ℕ∞) = T ω i ∧ (l : ℕ∞) = j ∧
      k < l ∧ W ω k ≤ W ω l}

/-- The real mass of `ζ > n`. -/
def entranceTail (ν : Measure ℤ) (n : ℕ) : ℝ := survivalTail ν (n + 1)

/-- The choice of ladder scale fixed in the tree applications, extended at zero. -/
def ladderScale (ν : Measure ℤ) (x : ℝ) : ℝ :=
  1 / weakLadderTail ν (⌊x⌋₊ - 1)

/-- The stopped prefix, including the first negative position. -/
def stoppedWord (ω : Increments) : List ℤ :=
  List.ofFn (fun j : Fin ((ζ ω).toNat + 1) => W ω j)

def treeWord (t : PlaneTree) : List ℤ :=
  List.ofFn (fun j : Fin (t.size + 1) => t.lukasiewicz j)

/-- The tree path keeps the endpoint at the first hit and is zero at later steps. -/
def treePosition (t : PlaneTree) (j : ℕ) : ℤ :=
  if j ≤ t.size then t.lukasiewicz j else 0

def bridgeLaw (ν : Measure ℤ) (n : ℕ) : Measure Increments :=
  (walkLaw ν)[|{ω | W ω n = -1}]

def excursionLaw (ν : Measure ℤ) (n : ℕ) : Measure Increments :=
  (walkLaw ν)[|{ω | ζ ω = n}]

def meanderLaw (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) : Measure Increments :=
  (conditionedPathLaw ν n).toMeasure

open Classical in
/-- The first largest increment among the first `n` increments, in zero-based indexing. -/
def firstMaxJump (n : ℕ) (ω : Increments) : ℕ :=
  sInf {j | j < n ∧ ∀ i < n, ω i ≤ ω j}

def deleteMax (n : ℕ) (ω : Increments) : Fin (n - 1) → ℤ :=
  fun i => ω (if i.val < firstMaxJump n ω then i.val else i.val + 1)

/-- The word obtained by appending the jump that puts the endpoint at `-1`. -/
def forcedBridge (n : ℕ) (ω : Increments) : List ℤ :=
  if n = 0 then [] else (List.ofFn (fun i : Fin (n - 1) => ω i)) ++ [-1 - W ω (n - 1)]

/-- Increments of the Vervaat rotation of the forced bridge. -/
def zIncrements (n : ℕ) (ω : Increments) : Increments :=
  fun i => ((forcedBridge n ω).rotate (vervaatIndex (forcedBridge n ω)))[i]?.getD 0

abbrev Z (n : ℕ) (ω : Increments) := W (zIncrements n ω)

def reverseIncrements (m : ℕ) (ω : Increments) : Increments :=
  fun i => if i < m then ω (m - 1 - i) else 0

abbrev hatW (n : ℕ) (ω : Increments) := W (reverseIncrements (n - 1) ω)
abbrev hatI (n : ℕ) (ω : Increments) := I (n - 1) (reverseIncrements (n - 1) ω)
abbrev Vz (n : ℕ) (ω : Increments) := firstMaxJump n (zIncrements n ω)

def uniqueForcedJump (n : ℕ) : Set Increments :=
  {ω | ∀ i < n - 1, ω i < -1 - W ω (n - 1)}

abbrev threeBlockLaw (ν : Measure ℤ) [IsProbabilityMeasure ν] (a : ℕ → ℝ) (n : ℕ) :
    Measure Increments := (cauchyThreeBlockLaw ν a n).toMeasure

/-- Law `ν_n` of the positions of the three-block walk. -/
def νn (ν : Measure ℤ) [IsProbabilityMeasure ν] (a : ℕ → ℝ) (n : ℕ) :
    Measure (ℕ → ℤ) := (threeBlockLaw ν a n).map W

/-- The infinite-path cylinder determined by the good prefix in Lemma 29. -/
def G (ν : Measure ℤ) (a : ℕ → ℝ) (x : ℕ → ℕ) (n : ℕ) : Set (ℕ → ℤ) :=
  {w | (∀ i ≤ n, 0 ≤ w i) ∧ ∃! i : ℕ,
    0 < i ∧ i ≤ min (x n) n ∧ |b ν a n| ≤ (w i - w (i - 1) : ℤ)}

private theorem isCadlag_floor_comp {E : Type*} [LinearOrder E] [TopologicalSpace E]
    (u : E → ℝ) (hu : Continuous u) (hm : StrictMono u) (v : ℤ → ℝ) :
    IsCadlag (fun t => v ⌊u t⌋) := by
  constructor
  · intro t
    have ht : Tendsto u (𝓝[>] t) (𝓝[≥] (u t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with s hs using (hm hs).le⟩
    exact (tendsto_pure_nhds v ⌊u t⌋).comp ((tendsto_floor_right_pure_floor (u t)).comp ht)
  · intro t
    have ht : Tendsto u (𝓝[<] t) (𝓝[<] (u t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with s hs using hm hs⟩
    exact ⟨v (⌈u t⌉ - 1), (tendsto_pure_nhds v _).comp
      ((tendsto_floor_left_pure_ceil_sub_one (u t)).comp ht)⟩

/-- Embed the integer path on the translated half-line, with physical time `t - origin`. -/
def sampledPath (origin : ℝ) (n : ℕ) (v : ℤ → ℝ) : DLoc :=
  ⟨fun t => v ⌊(n : ℝ) * ((t : ℝ) - origin)⌋, by
    by_cases hn : n = 0
    · subst n
      simp only [Nat.cast_zero, zero_mul, Int.floor_zero]
      exact IsCadlag.const
    · have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      apply isCadlag_floor_comp
      · fun_prop
      · intro s t h
        exact mul_lt_mul_of_pos_left (sub_lt_sub_right (show (s : ℝ) < t from h) _) hp⟩

/-- The signed extension of a walk, sampled at speed `n` and divided by `B`. -/
def walkPathD (n : ℕ) (B : ℝ) (w : ℕ → ℤ) : DLoc :=
  sampledPath 1 n (fun j => if j < 0 then 0 else (w j.toNat : ℝ) / B)

/-- A unit-speed descending path with a jump to `r` at physical time zero.
The stopped version models the tree or the killed walk. -/
def descent (stop : Bool) (r : ℝ) : DLoc :=
  ⟨fun t => (if (1 : ℝ) ≤ t then 1 else 0) *
      (if stop then max (r - ((t : ℝ) - 1)) 0 else r - ((t : ℝ) - 1)), by
    have hstep : IsCadlag (fun t : ℝ≥0 => if (1 : ℝ) ≤ t then (1 : ℝ) else 0) := by
      convert isCadlag_floor_comp (fun t : ℝ≥0 => (t : ℝ)) NNReal.continuous_coe
        (fun _ _ h => h) (fun j => if (1 : ℤ) ≤ j then (1 : ℝ) else 0) using 1
      funext t
      have h : (1 : ℤ) ≤ ⌊(t : ℝ)⌋ ↔ (1 : ℝ) ≤ t := by
        simpa using (Int.le_floor (z := 1) (a := (t : ℝ)))
      simp only [h]
    apply hstep.mul
    cases stop <;> apply Continuous.isCadlag <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    all_goals fun_prop⟩

/-- The centered sample path on nonnegative time, with the truncation centering. -/
def centeredWalkD (n : ℕ) (a c : ℝ) (ω : Increments) : DLoc :=
  let step := sampledPath 0 n (fun j => (W ω j.toNat : ℝ) / a)
  ⟨fun t => step.val t - (c / a) * (t : ℝ),
    step.property.sub (by fun_prop : Continuous (fun t : ℝ≥0 => (c / a) * (t : ℝ))).isCadlag⟩

/-- Stable increments in the convention of the truncation centering. -/
def cauchyIncrement (t : ℝ) : Measure ℝ :=
  (stableLawOne : Measure ℝ).map
    (fun z => t * z + t * Real.log t + t * (1 - Real.eulerMascheroniConstant))

/-- The càdlàg Lévy process law specified by independent stationary Cauchy increments. -/
def IsCauchyProcess (P : Measure DLoc) : Prop :=
  IsProbabilityMeasure P ∧ P.map (DLoc.eval 0) = Measure.dirac 0 ∧
  ∀ (k : ℕ) (t : Fin (k + 1) → ℝ≥0), Monotone t →
    let inc := fun (i : Fin k) (f : DLoc) =>
      DLoc.eval (t i.succ) f - DLoc.eval (t i.castSucc) f
    iIndepFun inc P ∧ ∀ i, P.map (inc i) =
      cauchyIncrement ((t i.succ : ℝ) - (t i.castSucc : ℝ))

/-- Weak convergence on the translated half-line, jointly with the lifetime.
The cofinal horizons are continuous times of both possible limit paths. -/
def JointTailLimit {Ω : Type*} [MeasurableSpace Ω] (laws : ℕ → Measure Ω)
    (path : ℕ → Ω → DLoc) (lifetime : ℕ → Ω → ℝ) (stop : Bool) : Prop :=
  ∀ m : ℕ, let horizon : ℝ≥0 := (m : ℝ≥0) + 2
    Weakly
      (fun n => (laws n).map (fun ω => ((path n ω).restrict horizon, lifetime n ω)))
      (JLaw.map (fun r => ((descent stop r).restrict horizon, r)))

/-- The intensity of the Poisson atoms used in the degree limits. -/
def atomIntensity (r : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Icc 0 r)).prod
    ((volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (1 / x^2)))

/-- The jump of a local path, evaluated at a positive time. -/
def pathJump (f : DLoc) (t : ℝ≥0) : ℝ := f.val t - Function.leftLim f.val t

/-- The counting measure of positive jumps through the given horizon. -/
def jumpAtoms (r : ℝ≥0) (f : DLoc) : Measure (ℝ × ℝ) :=
  Measure.sum (fun t : {t : ℝ≥0 // 0 < t ∧ t ≤ r ∧ 0 < pathJump f t} =>
    Measure.dirac ((t.val : ℝ), pathJump f t.val))

/-- Rank by the Poisson count of atoms with second coordinate at least the threshold. -/
def atomRank (ξ : Measure (ℝ × ℝ)) (i : ℕ) : ℝ :=
  sSup {x | 0 < x ∧ ((i + 1 : ℕ) : ℝ≥0∞) ≤ ξ (univ ×ˢ Ici x)}

/-- The face weight of `eqn:Qstar`, corrected: `q*_k = (1/4) 6^(1-k) Γ(k-3/2)/Γ(k+1/2)`
for `k ≥ 2`, that is `6^(1-k) / ((2k-3)(2k-1))`, and `0` otherwise. The paper prints the
denominator `Γ(k+5/2)`, which gives a subcritical sequence; the corrected one is the critical
weight sequence whose disk partition function the proof of Corollary 34 uses. -/
def qStar (k : ℕ) : ℝ≥0 :=
  if 2 ≤ k then 1 / (6 ^ (k - 1) * ((2 * k - 3 : ℕ) : ℝ≥0) * ((2 * k - 1 : ℕ) : ℝ≥0)) else 0

/-- The free-perimeter Boltzmann map, conditioned to have perimeter at least `2*k`. -/
def mapAtLeast (k : ℕ) : Measure OptionalBoundaryMap :=
  (ric17FreePerimeterMeasure qStar (1 / 6))[|atLeastPerimeterEvent k]

abbrev boundary := scoopGH

end CriticalCauchyCondensation

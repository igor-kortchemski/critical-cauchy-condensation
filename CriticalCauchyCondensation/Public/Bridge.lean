module

public import CriticalCauchyCondensation.Public.Defs
public import CriticalCauchyCondensation.Defs
import BGW.StableTrees.IndexOne.Existence
import CriticalCauchyCondensation.Proofs.Bridge.Trees
import CriticalCauchyCondensation.Proofs.Bridge.Maps

/-! # Transport between the internal and public encodings -/

public section

noncomputable section

open Filter GromovHausdorff MeasureTheory
open scoped ENNReal NNReal Topology
open scoped CriticalCauchyCondensation.Public

attribute [local instance] _root_.planeTreeMeasurableSpace
local instance : MeasurableSpace BGW.RandomMaps.OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation.Public.Bridge

open BGW.StableTrees.IndexOne

theorem asymptotic_iff {ι : Type*} (l : Filter ι) (f g : ι → ℝ) :
    Public.Asymptotic l f g ↔ CriticalCauchyCondensation.Asymptotic l f g := Iff.rfl

theorem weakly_iff {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (laws : ℕ → Measure E) (limit : Measure E) :
    Public.Weakly laws limit ↔ CriticalCauchyCondensation.Weakly laws limit := Iff.rfl

theorem slow_iff (L : ℝ → ℝ) :
    Public.Slow L ↔ CriticalCauchyCondensation.Slow L := by
  constructor
  · intro h
    exact ⟨h.pos, h.measurable, h.variation⟩
  · intro h
    exact ⟨h.pos, h.measurable, h.variation⟩

theorem offspring_hypotheses (μ : PMF ℕ) (L : ℝ → ℝ) :
    (Public.Hμ μ L ↔ CriticalCauchyCondensation.Hμ μ L) ∧
    (Public.HμLoc μ L ↔ CriticalCauchyCondensation.HμLoc μ L) := by
  constructor <;> constructor <;> intro h
  · exact ⟨h.critical, (slow_iff L).mp h.slow, h.tail⟩
  · exact ⟨h.critical, (slow_iff L).mpr h.slow, h.tail⟩
  · exact ⟨h.critical, (slow_iff L).mp h.slow, h.localMass⟩
  · exact ⟨h.critical, (slow_iff L).mpr h.slow, h.localMass⟩

theorem offspring_nondegenerate {μ : PMF ℕ} {L : ℝ → ℝ}
    (h : Public.Hμ μ L ∨ Public.HμLoc μ L) : μ 1 ≠ 1 := by exact BridgeProofs.offspring_nondegenerate_proof h

theorem stepLaw_eq (μ : PMF ℕ) : Public.stepLaw μ = BGW.StableTrees.stepLaw μ := rfl

theorem norming_and_centering (ν : Measure ℤ) (a : ℕ → ℝ) :
    (Public.IsNorming ν a ↔ CriticalCauchyCondensation.IsNorming ν a) ∧
    Public.b ν a = CriticalCauchyCondensation.b ν a := ⟨Iff.rfl, rfl⟩

/-- The finite increment vector has the corresponding marginal law of the infinite walk. -/
theorem weakLadderTail_eq (μ : PMF ℕ) :
    Public.weakLadderTail (Public.stepLaw μ) =
      BGW.Probability.RandomWalk.weakLadderTail (BGW.StableTrees.stepLaw μ) := by exact BridgeProofs.weakLadderTail_eq_proof μ

/-- The internal chosen stable law witnesses the public existential in Theorem 1
(`thm:loop-local`) and gives the same fluctuation law. -/
theorem fluctuation_law :
    Public.IsCauchyOneLaw (stableLawOne : Measure ℝ) ∧
      Public.maxFluctuationLaw (stableLawOne : Measure ℝ) =
        CriticalCauchyCondensation.maxFluctuationLaw :=
  ⟨isStableOneLaw_stableLawOne, rfl⟩

/-- The exponential, Pareto, and finite-dimensional rank limits use the same distributions. -/
theorem elementary_limit_laws :
    Public.expOne = CriticalCauchyCondensation.expOne ∧
    Public.JLaw = CriticalCauchyCondensation.JLaw ∧
    Public.localDegreeLimit = CriticalCauchyCondensation.localDegreeLimit ∧
    Public.rankedAtoms = CriticalCauchyCondensation.rankedAtoms ∧
    Public.tailDegreeLimit = CriticalCauchyCondensation.tailDegreeLimit :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Forget the internal depth-first enumeration and keep its set of addresses. -/
def encodeTree (t : BGW.PlaneTree) : Public.PlaneTree where
  vertices := t.vertices.toFinset
  root_mem := List.mem_toFinset.mpr ((t.mem_vertices_iff []).mpr (t.isVertex_nil))
  parent_mem p i h :=
    List.mem_toFinset.mpr ((t.mem_vertices_iff p).mpr
      (((t.mem_vertices_iff (p ++ [i])).mp (List.mem_toFinset.mp h)).prefix))
  earlier_mem p i j h hj := by
    have hi := (t.mem_vertices_iff (p ++ [i])).mp (List.mem_toFinset.mp h)
    obtain ⟨s, hs⟩ := hi.prefix
    exact List.mem_toFinset.mpr ((t.mem_vertices_iff _).mpr
      ((BGW.PlaneTree.isVertex_append_singleton_iff hs j).mpr
        (hj.trans ((BGW.PlaneTree.isVertex_append_singleton_iff hs i).mp hi))))

/-- The finite product law agrees with the decoded BGW law under almost sure extinction. -/
theorem treeLaw_eq (μ : PMF ℕ) (hc : BGW.StableTrees.IsCritical μ) (hμ1 : μ 1 ≠ 1) :
    (CriticalCauchyCondensation.treeLaw μ).map encodeTree = Public.treeLaw μ := by exact BridgeProofs.treeLaw_eq_proof μ hc hμ1

/-- Exact conditioning transports including null size classes. Tail conditioning transports
under almost sure extinction, with both laws using the leaf fallback. -/
theorem conditioned_tree_laws (μ : PMF ℕ) (n : ℕ) :
    (CriticalCauchyCondensation.treeExact μ n).map encodeTree = Public.treeExact μ n ∧
    (BGW.StableTrees.IsCritical μ → μ 1 ≠ 1 →
      (CriticalCauchyCondensation.treeAtLeast μ n).map encodeTree = Public.treeAtLeast μ n) :=
  by exact BridgeProofs.conditioned_tree_laws_proof μ n

/-- Size, out-degrees, and the lexicographic first maximal vertex survive the address encoding. -/
theorem tree_observables (t : BGW.PlaneTree) :
    Public.size (encodeTree t) = t.size ∧
    (∀ v, Public.outDegree (encodeTree t) v = t.degreeAt v) ∧
    Public.maxDegree (encodeTree t) = t.maxDegree ∧
    Public.firstMaxVertex (encodeTree t) = t.maxDegreeVertex ∧
    Public.maxDegreeDepth (encodeTree t) = t.maxDegreeDepth ∧
    ∀ i, Public.rankedDegree (encodeTree t) i = CriticalCauchyCondensation.rankedDegree t i :=
  by exact BridgeProofs.tree_observables_proof t

/-- The address correspondence is an isometry of the finite looptrees, preserved by scaling. -/
theorem scaledLoop_eq (c : ℝ) (t : BGW.PlaneTree) :
    Public.scaledLoop c (encodeTree t) = CriticalCauchyCondensation.scaledLoop c t := by exact BridgeProofs.scaledLoop_eq_proof c t

/-- Scaling compact metric spaces and forming circles agree in GHSpace. -/
theorem gh_classes :
    Public.scaleGH = CriticalCauchyCondensation.scaleGH ∧
    Public.circleGH = BGW.Looptrees.circleGH := by exact BridgeProofs.gh_classes_proof

/-- Encode the internal rooted rotation system on the same dart labels. -/
def encodeRawMap {m : ℕ} (R : BGW.RandomMaps.RawBoundaryMap m) : Public.RootedMap m where
  edge := R.rotation.edge
  vertex := R.rotation.vertex
  root := R.rootDart
  edge_involutive := R.rotation.edge_involutive
  edge_fixedPointFree := R.rotation.edge_fixedPointFree
  connected := R.rotation.connected
  genus_zero := R.rotation.genus_zero

/-- Pass from the internal isomorphism quotient to the public one. -/
def encodeMap : BGW.RandomMaps.OptionalBoundaryMap → Public.BoundaryMap
  | none => none
  | some ⟨m, M⟩ => some ⟨m, Quotient.mk _ (encodeRawMap M.out)⟩

/-- The same perimeter and the same metric boundary, invariant under relabeling the darts. -/
theorem map_observables (M : BGW.RandomMaps.OptionalBoundaryMap) :
    Public.perimeter (encodeMap M) = (match M with | none => 0 | some R => R.2.perimeter) ∧
    Public.boundary (encodeMap M) = CriticalCauchyCondensation.boundary M := by exact BridgeProofs.map_observables_proof M

/-- The free-perimeter measure is a counting measure on the same rooted isomorphism classes.
The Boltzmann weight excludes the same external face in either encoding. -/
theorem freePerimeterMeasure_eq (q : ℕ → ℝ≥0) (r : ℝ≥0) :
    (∀ M, Public.freePerimeterWeight q r (encodeMap M) =
      BGW.RandomMaps.ric17FreePerimeterWeight q r M) ∧
    (BGW.RandomMaps.ric17FreePerimeterMeasure q r).map encodeMap =
      Public.freePerimeterMeasure q r := by exact BridgeProofs.freePerimeterMeasure_eq_proof q r

/-- The q-star face weights and the perimeter-conditioned laws agree. -/
theorem mapAtLeast_eq (k : ℕ) :
    Public.qStar = CriticalCauchyCondensation.qStar ∧
    (CriticalCauchyCondensation.mapAtLeast k).map encodeMap = Public.mapAtLeast k := by exact BridgeProofs.mapAtLeast_eq_proof k

end CriticalCauchyCondensation.Public.Bridge

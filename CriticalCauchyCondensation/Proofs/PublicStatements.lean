module

public import CriticalCauchyCondensation.Public.Defs
import CriticalCauchyCondensation.Public.Bridge
import CriticalCauchyCondensation.Proofs.PublicStatements.Internal

/-! # Transport of the main results to the public laws -/

open Filter MeasureTheory
open scoped Topology

attribute [local instance] _root_.planeTreeMeasurableSpace
local instance cccPublicStatementsMapMeas :
    MeasurableSpace BGW.RandomMaps.OptionalBoundaryMap := ⊤

public section

namespace CriticalCauchyCondensation.Public

open Bridge

variable {μ : PMF ℕ} {L : ℝ → ℝ} {a : ℕ → ℝ}

private theorem map_transport {X Y E : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace E]
    {p : Measure X} {q : Measure Y} {encode : X → Y} {f : Y → E} {g : X → E}
    (hlaw : p.map encode = q) (hencode : Measurable encode) (hf : Measurable f)
    (hobs : ∀ x, f (encode x) = g x) :
    q.map f = p.map g := by
  rw [← hlaw, Measure.map_map hf hencode, show f ∘ encode = g from funext hobs]

private theorem map_treeExact {E : Type*} [MeasurableSpace E] (n : ℕ)
    {f : PlaneTree → E} {g : BGW.PlaneTree → E} (hobs : ∀ t, f (encodeTree t) = g t) :
    (treeExact μ n).map f = (CriticalCauchyCondensation.treeExact μ n).map g :=
  map_transport (conditioned_tree_laws μ n).1 measurable_from_top measurable_from_top hobs

private theorem map_treeAtLeast {E : Type*} [MeasurableSpace E] (hμ : Hμ μ L) (n : ℕ)
    {f : PlaneTree → E} {g : BGW.PlaneTree → E} (hobs : ∀ t, f (encodeTree t) = g t) :
    (treeAtLeast μ n).map f = (CriticalCauchyCondensation.treeAtLeast μ n).map g :=
  map_transport ((conditioned_tree_laws μ n).2
    ((offspring_hypotheses μ L).1.mp hμ).critical (offspring_nondegenerate (Or.inl hμ)))
    measurable_from_top measurable_from_top hobs

private theorem weakly_transport {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {p q : ℕ → Measure E} {ρ σ : Measure E}
    (hlaws : ∀ n, p n = q n) (hlimit : ρ = σ) :
    Weakly p ρ ↔ CriticalCauchyCondensation.Weakly q σ := by
  rw [funext hlaws, hlimit, weakly_iff]

private theorem norming_transport (ha : IsNorming (stepLaw μ) a) :
    CriticalCauchyCondensation.IsNorming (BGW.StableTrees.stepLaw μ) a := by
  rw [← stepLaw_eq]
  exact (norming_and_centering (stepLaw μ) a).1.mp ha

private theorem centering_transport :
    b (stepLaw μ) a = CriticalCauchyCondensation.b (BGW.StableTrees.stepLaw μ) a := by
  rw [← stepLaw_eq]
  exact (norming_and_centering (stepLaw μ) a).2

private theorem degreeVector_encode (n k : ℕ) (t : BGW.PlaneTree) :
    degreeVector a (stepLaw μ) n k (encodeTree t) =
      CriticalCauchyCondensation.degreeVector a (BGW.StableTrees.stepLaw μ) n k t := by
  obtain ⟨_, _, hmax, _, _, hrank⟩ := tree_observables t
  simp only [degreeVector, CriticalCauchyCondensation.degreeVector, hmax, hrank,
    centering_transport]

private theorem depth_encode (Λ : ℝ → ℝ) (n : ℕ) (t : BGW.PlaneTree) :
    (maxDegreeDepth (encodeTree t) : ℝ) / Λ n = (t.maxDegreeDepth : ℝ) / Λ n := by
  rw [(tree_observables t).2.2.2.2.1]

/-- Theorem 1 (`thm:loop-local`). -/
theorem theorem1_max_degree_proof (hμ : HμLoc μ L) (ha : IsNorming (stepLaw μ) a) :
    ∃ ρ : Measure ℝ, IsCauchyOneLaw ρ ∧
      Weakly
        (fun n => (treeExact μ n).map (fun t => ((maxDegree t : ℝ) - |b (stepLaw μ) a n|) / a n))
        (maxFluctuationLaw ρ) := by
  refine ⟨(BGW.StableTrees.IndexOne.stableLawOne : Measure ℝ), fluctuation_law.1, ?_⟩
  refine (weakly_transport ?_ fluctuation_law.2).mpr
    (PublicStatementsInternal.theorem1_max_degree
      ((offspring_hypotheses μ L).2.mp hμ) (norming_transport ha))
  intro n
  apply map_treeExact n
  intro t
  rw [(tree_observables t).2.2.1, centering_transport]

/-- Theorem 1 (`thm:loop-local`). -/
theorem theorem1_looptree_proof (hμ : HμLoc μ L) (ha : IsNorming (stepLaw μ) a) :
    Weakly (fun n => (treeExact μ n).map (scaledLoop (1 / |b (stepLaw μ) a n|)))
      (Measure.dirac (circleGH 1)) := by
  refine (weakly_transport ?_ (by rw [gh_classes.2])).mpr
    (PublicStatementsInternal.theorem1_looptree
      ((offspring_hypotheses μ L).2.mp hμ) (norming_transport ha))
  intro n
  apply map_treeExact n
  intro t
  rw [scaledLoop_eq, centering_transport]

/-- Theorem 2 (`thm:height-local`). -/
theorem theorem2_height_proof (hμ : HμLoc μ L) :
    ∃ Λ : ℝ → ℝ, Slow Λ ∧ Tendsto Λ atTop atTop ∧
      Weakly (fun n => (treeExact μ n).map (fun t => (maxDegreeDepth t : ℝ) / Λ n)) expOne := by
  obtain ⟨Λ, hΛ, htendsto, hweak⟩ :=
    PublicStatementsInternal.theorem2_height ((offspring_hypotheses μ L).2.mp hμ)
  exact ⟨Λ, (slow_iff Λ).mpr hΛ, htendsto,
    (weakly_transport (fun n => map_treeExact n (depth_encode Λ n))
      elementary_limit_laws.1).mpr hweak⟩

/-- Theorem 3 (`thm:degrees-local`). -/
theorem theorem3_degrees_proof (hμ : HμLoc μ L) (ha : IsNorming (stepLaw μ) a) (k : ℕ) :
    Weakly (fun n => (treeExact μ n).map (degreeVector a (stepLaw μ) n k))
      (localDegreeLimit k) := by
  refine (weakly_transport (fun n => map_treeExact n (degreeVector_encode n k))
    (congrFun elementary_limit_laws.2.2.1 k)).mpr ?_
  exact PublicStatementsInternal.theorem3_degrees
    ((offspring_hypotheses μ L).2.mp hμ) (norming_transport ha) k

/-- Theorem 4 (`thm:loop-tail`). -/
theorem theorem4_looptree_proof (hμ : Hμ μ L) (ha : IsNorming (stepLaw μ) a) :
    Weakly (fun n => (treeAtLeast μ n).map (scaledLoop (1 / |b (stepLaw μ) a n|)))
      (JLaw.map circleGH) := by
  refine (weakly_transport ?_ (by rw [elementary_limit_laws.2.1, gh_classes.2])).mpr
    (PublicStatementsInternal.theorem4_looptree
      ((offspring_hypotheses μ L).1.mp hμ) (norming_transport ha))
  intro n
  apply map_treeAtLeast hμ n
  intro t
  rw [scaledLoop_eq, centering_transport]

/-- Theorem 5 (`thm:height-tail`). -/
theorem theorem5_height_proof (hμ : Hμ μ L) {Λ : ℝ → ℝ} (hΛ : Slow Λ)
    (hscale : Asymptotic atTop (weakLadderTail (stepLaw μ)) (fun n => 1 / Λ n)) :
    Weakly (fun n => (treeAtLeast μ n).map (fun t => (maxDegreeDepth t : ℝ) / Λ n)) expOne := by
  refine (weakly_transport (fun n => map_treeAtLeast hμ n (depth_encode Λ n))
    elementary_limit_laws.1).mpr ?_
  apply PublicStatementsInternal.theorem5_height
    ((offspring_hypotheses μ L).1.mp hμ) ((slow_iff Λ).mp hΛ)
  rw [← weakLadderTail_eq]
  exact (asymptotic_iff _ _ _).mp hscale

/-- Theorem 5 (`thm:height-tail`). -/
theorem theorem5_height_with_local_scale_proof (hμ : Hμ μ L) {Λ : ℝ → ℝ} (hΛ : Slow Λ)
    (hlocal : Weakly (fun n => (treeExact μ n).map (fun t => (maxDegreeDepth t : ℝ) / Λ n)) expOne) :
    Weakly (fun n => (treeAtLeast μ n).map (fun t => (maxDegreeDepth t : ℝ) / Λ n)) expOne := by
  refine (weakly_transport (fun n => map_treeAtLeast hμ n (depth_encode Λ n))
    elementary_limit_laws.1).mpr ?_
  exact PublicStatementsInternal.theorem5_height_with_local_scale
    ((offspring_hypotheses μ L).1.mp hμ) ((slow_iff Λ).mp hΛ)
    ((weakly_transport (fun n => map_treeExact n (depth_encode Λ n))
      elementary_limit_laws.1).mp hlocal)

/-- Theorem 6 (`thm:degrees-tail`). -/
theorem theorem6_degrees_proof (hμ : Hμ μ L) (ha : IsNorming (stepLaw μ) a) (k : ℕ) :
    Weakly (fun n => (treeAtLeast μ n).map (degreeVector a (stepLaw μ) n k))
      (tailDegreeLimit k) := by
  refine (weakly_transport (fun n => map_treeAtLeast hμ n (degreeVector_encode n k))
    (congrFun elementary_limit_laws.2.2.2.2 k)).mpr ?_
  exact PublicStatementsInternal.theorem6_degrees
    ((offspring_hypotheses μ L).1.mp hμ) (norming_transport ha) k

/-- Corollary 34 (`cor:ScalingNonGeneric`). -/
theorem corollary34_boundary_proof :
    ∃ Lstar : ℝ → ℝ, Slow Lstar ∧ Tendsto Lstar atTop atTop ∧
      Weakly (fun k : ℕ => (mapAtLeast k).map (fun M => scaleGH (Lstar k / k) (boundary M)))
        (JLaw.map circleGH) := by
  obtain ⟨Lstar, hslow, htendsto, hweak⟩ := PublicStatementsInternal.corollary34_boundary
  refine ⟨Lstar, (slow_iff Lstar).mpr hslow, htendsto, ?_⟩
  refine (weakly_transport ?_ (by rw [elementary_limit_laws.2.1, gh_classes.2])).mpr hweak
  intro k
  apply map_transport (mapAtLeast_eq k).2 measurable_from_top measurable_from_top
  intro M
  rw [gh_classes.1, (map_observables M).2]

end CriticalCauchyCondensation.Public

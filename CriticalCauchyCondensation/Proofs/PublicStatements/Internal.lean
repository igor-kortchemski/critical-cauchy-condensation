module

public import CriticalCauchyCondensation.Defs
public import CriticalCauchyCondensation.Public.Defs
import CriticalCauchyCondensation.Proofs.Theorem1
import CriticalCauchyCondensation.Proofs.Theorem2
import CriticalCauchyCondensation.Proofs.Theorem3
import CriticalCauchyCondensation.Proofs.Theorem4
import CriticalCauchyCondensation.Proofs.Theorem5
import CriticalCauchyCondensation.Proofs.Theorem6
import CriticalCauchyCondensation.Proofs.Corollary34

/-! # Internal results for transport to the public statements

Restate the internal main results from the proof modules (their `NAME_proof`
theorems), not from `CriticalCauchyCondensation.Statements`: the internal statements and
the public bridge both export an anonymous map instance with the same automatic name, so no
environment may contain both. These aliases use the public Borel instance and a named instance
for internal maps.
-/

public section

open BGW BGW.Looptrees BGW.Probability.RandomWalk BGW.StableTrees
open Filter MeasureTheory
open scoped Topology CriticalCauchyCondensation.Public

attribute [local instance] _root_.planeTreeMeasurableSpace
local instance cccPublicStatementsInternalMapMeas :
    MeasurableSpace BGW.RandomMaps.OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation.PublicStatementsInternal

variable {μ : PMF ℕ} {L : ℝ → ℝ} {a : ℕ → ℝ}

theorem theorem1_max_degree (hμ : HμLoc μ L) (ha : IsNorming (stepLaw μ) a) :
    Weakly
      (fun n => (treeExact μ n).map (fun t => ((Δ t : ℝ) - |b (stepLaw μ) a n|) / a n))
      maxFluctuationLaw :=
  CriticalCauchyCondensation.theorem1_max_degree_proof hμ ha

theorem theorem1_looptree (hμ : HμLoc μ L) (ha : IsNorming (stepLaw μ) a) :
    Weakly (fun n => (treeExact μ n).map (scaledLoop (1 / |b (stepLaw μ) a n|)))
      (Measure.dirac S₁) :=
  CriticalCauchyCondensation.theorem1_looptree_proof hμ ha

theorem theorem2_height (hμ : HμLoc μ L) :
    ∃ Λ : ℝ → ℝ, Slow Λ ∧ Tendsto Λ atTop atTop ∧
      Weakly (fun n => (treeExact μ n).map (fun t => (Hstar t : ℝ) / Λ n)) expOne :=
  CriticalCauchyCondensation.theorem2_height_proof hμ

theorem theorem3_degrees (hμ : HμLoc μ L) (ha : IsNorming (stepLaw μ) a) (k : ℕ) :
    Weakly (fun n => (treeExact μ n).map (degreeVector a (stepLaw μ) n k))
      (localDegreeLimit k) :=
  CriticalCauchyCondensation.theorem3_degrees_proof hμ ha k

theorem theorem4_looptree (hμ : Hμ μ L) (ha : IsNorming (stepLaw μ) a) :
    Weakly (fun n => (treeAtLeast μ n).map (scaledLoop (1 / |b (stepLaw μ) a n|)))
      (JLaw.map circleGH) :=
  CriticalCauchyCondensation.theorem4_looptree_proof hμ ha

theorem theorem5_height (hμ : Hμ μ L) {Λ : ℝ → ℝ} (hΛ : Slow Λ)
    (hscale : Asymptotic atTop (weakLadderTail (stepLaw μ)) (fun n => 1 / Λ n)) :
    Weakly (fun n => (treeAtLeast μ n).map (fun t => (Hstar t : ℝ) / Λ n)) expOne :=
  CriticalCauchyCondensation.theorem5_height_proof hμ hΛ hscale

theorem theorem5_height_with_local_scale (hμ : Hμ μ L) {Λ : ℝ → ℝ} (hΛ : Slow Λ)
    (hlocal : Weakly (fun n => (treeExact μ n).map (fun t => (Hstar t : ℝ) / Λ n)) expOne) :
    Weakly (fun n => (treeAtLeast μ n).map (fun t => (Hstar t : ℝ) / Λ n)) expOne :=
  CriticalCauchyCondensation.theorem5_height_with_local_scale_proof hμ hΛ hlocal

theorem theorem6_degrees (hμ : Hμ μ L) (ha : IsNorming (stepLaw μ) a) (k : ℕ) :
    Weakly (fun n => (treeAtLeast μ n).map (degreeVector a (stepLaw μ) n k))
      (tailDegreeLimit k) :=
  CriticalCauchyCondensation.theorem6_degrees_proof hμ ha k

theorem corollary34_boundary :
    ∃ Lstar : ℝ → ℝ, Slow Lstar ∧ Tendsto Lstar atTop atTop ∧
      Weakly (fun k : ℕ => (mapAtLeast k).map (fun M => scaleGH (Lstar k / k) (boundary M)))
        (JLaw.map circleGH) :=
  CriticalCauchyCondensation.corollary34_boundary_proof

end CriticalCauchyCondensation.PublicStatementsInternal

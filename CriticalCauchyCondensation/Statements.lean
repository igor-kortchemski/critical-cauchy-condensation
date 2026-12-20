module

public import CriticalCauchyCondensation.Defs
import CriticalCauchyCondensation.Proofs.Theorem1
import CriticalCauchyCondensation.Proofs.Theorem2
import CriticalCauchyCondensation.Proofs.Theorem3
import CriticalCauchyCondensation.Proofs.Theorem4
import CriticalCauchyCondensation.Proofs.Theorem5
import CriticalCauchyCondensation.Proofs.Theorem6
import CriticalCauchyCondensation.Proofs.Proposition8
import CriticalCauchyCondensation.Proofs.Lemma9
import CriticalCauchyCondensation.Proofs.Lemma11
import CriticalCauchyCondensation.Proofs.Proposition12
import CriticalCauchyCondensation.Proofs.Corollary14
import CriticalCauchyCondensation.Proofs.Proposition15
import CriticalCauchyCondensation.Proofs.Proposition16
import CriticalCauchyCondensation.Proofs.Lemma17
import CriticalCauchyCondensation.Proofs.Proposition20
import CriticalCauchyCondensation.Proofs.Theorem21
import CriticalCauchyCondensation.Proofs.Corollary22
import CriticalCauchyCondensation.Proofs.Theorem23
import CriticalCauchyCondensation.Proofs.Proposition24
import CriticalCauchyCondensation.Proofs.Corollary25
import CriticalCauchyCondensation.Proofs.Theorem27
import CriticalCauchyCondensation.Proofs.Lemma29
import CriticalCauchyCondensation.Proofs.Theorem30
import CriticalCauchyCondensation.Proofs.Proposition31
import CriticalCauchyCondensation.Proofs.Corollary32
import CriticalCauchyCondensation.Proofs.Corollary34
import CriticalCauchyCondensation.Proofs.BergerLemma43
import CriticalCauchyCondensation.Proofs.BergerTheorem24
import CriticalCauchyCondensation.Proofs.BergerLemma73
import CriticalCauchyCondensation.Proofs.BergerEq723
import CriticalCauchyCondensation.Proofs.DarlingTheorem41
import CriticalCauchyCondensation.Proofs.CauchyFunctionalLimit
import CriticalCauchyCondensation.Proofs.CauchyJumps
import CriticalCauchyCondensation.Proofs.RankedAtoms
import CriticalCauchyCondensation.Proofs.RichierPartition
import CriticalCauchyCondensation.Proofs.RichierProposition62
import CriticalCauchyCondensation.Proofs.RichierBoundaryLaw
import CriticalCauchyCondensation.Proofs.Measurability

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance : MeasurableSpace (List ℤ) := ⊤
local instance : MeasurableSpace GHSpace := borel GHSpace
local instance : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}

/-- Theorem 1 (`thm:loop-local`). -/
theorem theorem1_max_degree (hμ : HμLoc μ L) (ha : IsNorming (stepLaw μ) a) :
    Weakly
      (fun n => (treeExact μ n).map (fun t => ((Δ t : ℝ) - |b (stepLaw μ) a n|) / a n))
      maxFluctuationLaw := by exact theorem1_max_degree_proof hμ ha

/-- Theorem 1 (`thm:loop-local`). -/
theorem theorem1_looptree (hμ : HμLoc μ L) (ha : IsNorming (stepLaw μ) a) :
    Weakly (fun n => (treeExact μ n).map (scaledLoop (1 / |b (stepLaw μ) a n|)))
      (Measure.dirac S₁) := by exact theorem1_looptree_proof hμ ha

/-- Theorem 2 (`thm:height-local`). -/
theorem theorem2_height (hμ : HμLoc μ L) :
    ∃ Λ : ℝ → ℝ, Slow Λ ∧ Tendsto Λ atTop atTop ∧
      Weakly (fun n => (treeExact μ n).map (fun t => (Hstar t : ℝ) / Λ n)) expOne := by exact theorem2_height_proof hμ

/-- Theorem 3 (`thm:degrees-local`). -/
theorem theorem3_degrees (hμ : HμLoc μ L) (ha : IsNorming (stepLaw μ) a) (k : ℕ) :
    Weakly (fun n => (treeExact μ n).map (degreeVector a (stepLaw μ) n k))
      (localDegreeLimit k) := by exact theorem3_degrees_proof hμ ha k

/-- Theorem 4 (`thm:loop-tail`). -/
theorem theorem4_looptree (hμ : Hμ μ L) (ha : IsNorming (stepLaw μ) a) :
    Weakly (fun n => (treeAtLeast μ n).map (scaledLoop (1 / |b (stepLaw μ) a n|)))
      (JLaw.map circleGH) := by exact theorem4_looptree_proof hμ ha

/-- Theorem 5 (`thm:height-tail`). -/
theorem theorem5_height (hμ : Hμ μ L) {Λ : ℝ → ℝ} (hΛ : Slow Λ)
    (hscale : Asymptotic atTop (weakLadderTail (stepLaw μ)) (fun n => 1 / Λ n)) :
    Weakly (fun n => (treeAtLeast μ n).map (fun t => (Hstar t : ℝ) / Λ n)) expOne := by exact theorem5_height_proof hμ hΛ hscale

/-- Theorem 5 (`thm:height-tail`). -/
theorem theorem5_height_with_local_scale (hμ : Hμ μ L) {Λ : ℝ → ℝ} (hΛ : Slow Λ)
    (hlocal : Weakly (fun n => (treeExact μ n).map (fun t => (Hstar t : ℝ) / Λ n)) expOne) :
    Weakly (fun n => (treeAtLeast μ n).map (fun t => (Hstar t : ℝ) / Λ n)) expOne := by exact theorem5_height_with_local_scale_proof hμ hΛ hlocal

/-- Theorem 6 (`thm:degrees-tail`). -/
theorem theorem6_degrees (hμ : Hμ μ L) (ha : IsNorming (stepLaw μ) a) (k : ℕ) :
    Weakly (fun n => (treeAtLeast μ n).map (degreeVector a (stepLaw μ) n k))
      (tailDegreeLimit k) := by exact theorem6_degrees_proof hμ ha k

/-- Proposition 8 (`prop:GWRW`). -/
theorem proposition8_stopped_walk (hc : IsCritical μ) (h0 : 0 < μ 0)
    (hbranch : μ 0 + μ 1 < 1) :
    (treeLaw μ).map treeWord = (walkLaw (stepLaw μ)).map stoppedWord := by exact proposition8_stopped_walk_proof hc h0 hbranch

/-- Lemma 9 (`lem:HeightBGW`). -/
theorem lemma9_height_tail (hμ : Hμ μ L) :
    Tendsto (fun n : ℕ => (n : ℝ) * (treeLaw μ).real {t | n ≤ t.treeHeight})
      atTop (𝓝 0) := by exact lemma9_height_tail_proof hμ

variable [IsProbabilityMeasure ν]

/-- Lemma 11 (`lem:In`). -/
theorem lemma11_last_ladder (hν : HX ν L) {j n : ℕ} (hj : j ≤ n) :
    (walkLaw ν).real {ω | I n ω = j} =
      (walkLaw ν).real {ω | ∃ i : ℕ, T ω i = j} * weakLadderTail ν (n - j) ∧
    (walkLaw ν).real {ω | ∃ i : ℕ, T ω i = j} = entranceTail ν j := by exact lemma11_last_ladder_proof hν hj

/-- Proposition 12 (`prop:laddertimes`). -/
theorem proposition12_ladder_asymptotics (hν : HX ν L) (ha : IsNorming ν a) :
    ∃ Λ : ℝ → ℝ, Slow Λ ∧ Monotone Λ ∧
      Asymptotic atTop (entranceTail ν) (fun n => L |b ν a n| / |b ν a n| * Λ n) ∧
      Asymptotic atTop (weakLadderTail ν) (fun n => 1 / Λ n) ∧
      Asymptotic atTop (fun n => ∑ j ∈ Finset.range (n + 1), entranceTail ν j) (fun n => Λ n) :=
  by exact proposition12_ladder_asymptotics_proof hν ha

/-- Corollary 14 (`cor:utile`). -/
theorem corollary14_ladder_uniform (hν : HX ν L) (x : ℕ → ℝ) (hx : ∀ n, 0 < x n)
    (hsub : Tendsto (fun n : ℕ => x n / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ =>
      (Finset.Icc 1 ⌊x n⌋₊).sup
        (fun j => ⟨|weakLadderTail ν (n - j) / weakLadderTail ν n - 1|, abs_nonneg _⟩ :
          ℕ → ℝ≥0))
      atTop (𝓝 0) := by exact corollary14_ladder_uniform_proof hν x hx hsub

/-- Corollary 14 (`cor:utile`). -/
theorem corollary14_entrance_ratio (hν : HX ν L) (x : ℕ → ℝ) (hx : ∀ n, 0 < x n)
    (hsub : Tendsto (fun n : ℕ => x n / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => entranceTail ν n / survivalTail ν ⌈x n⌉₊) atTop (𝓝 0) := by exact corollary14_entrance_ratio_proof hν x hx hsub

/-- Corollary 14 (`cor:utile`). -/
theorem corollary14_big_jump_factor (hν : HX ν L) (ha : IsNorming ν a) :
    Asymptotic atTop (fun n => rightTail ν |b ν a n|)
      (fun n => survivalTail ν n * weakLadderTail ν n) := by exact corollary14_big_jump_factor_proof hν ha

/-- Proposition 15 (`prop:In`). -/
theorem proposition15_ladder_cdf (hν : HX ν L) {Λ : ℝ → ℝ} (hΛ : Slow Λ)
    (hc : Continuous Λ) (hm : Monotone Λ)
    (htail : Asymptotic atTop (weakLadderTail ν) (fun n => 1 / Λ n)) :
    ∀ x ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n : ℕ => (walkLaw ν).real {ω | Λ (I n ω) / Λ n ≤ x}) atTop (𝓝 x) :=
  by exact proposition15_ladder_cdf_proof hν hΛ hc hm htail

/-- Proposition 15 (`prop:In`). -/
theorem proposition15_ladder_sublinear (hν : HX ν L) :
    InProbabilityZero (fun _ => walkLaw ν) (fun n ω => (I n ω : ℝ) / n) := by exact proposition15_ladder_sublinear_proof hν

/-- Proposition 16 (`prop:numberladdertimes`). -/
theorem proposition16_ladder_count (hν : HX ν L) :
    Weakly (fun n => (walkLaw ν).map (fun ω => weakLadderTail ν n * (H n ω : ℝ))) expOne :=
  by exact proposition16_ladder_count_proof hν

/-- Lemma 17 (`lem:estimateslocal`). -/
theorem lemma17_entrance_asymptotics (hν : HXLoc ν L) (ha : IsNorming ν a) :
    Asymptotic atTop (fun n : ℕ => (walkLaw ν).real {ω | ζ ω = n})
        (fun n => L |b ν a n| / (b ν a n)^2) ∧
    Asymptotic atTop (survivalTail ν) (fun n => n * L |b ν a n| / (b ν a n)^2) := by exact lemma17_entrance_asymptotics_proof hν ha

/-- Lemma 17 (`lem:estimateslocal`). -/
theorem lemma17_ladder_asymptotics (hν : HXLoc ν L) (ha : IsNorming ν a) :
    Asymptotic atTop (weakLadderTail ν) (fun n => ellStar L |b ν a n|) ∧
    Asymptotic atTop (fun n => ellStar L |b ν a n|) (fun n => ellStar L (a n)) := by exact lemma17_ladder_asymptotics_proof hν ha

/-- Proposition 20 (`prop:dTV1`). -/
theorem proposition20_deleted_bridge (hν : HXLoc ν L) :
    Tendsto (fun n : ℕ => tvDist ((bridgeLaw ν n).map (deleteMax n))
      ((walkLaw ν).map (fun ω (i : Fin (n - 1)) => ω i))) atTop (𝓝 0) := by exact proposition20_deleted_bridge_proof hν

/-- Theorem 21 (`thm:dTVLoc`). -/
theorem theorem21_excursion_tv (hν : HXLoc ν L) :
    Tendsto (fun n : ℕ => tvDist
      ((excursionLaw ν n).map (fun ω (i : Fin (n + 1)) => W ω i))
      ((walkLaw ν).map (fun ω (i : Fin (n + 1)) => Z n ω i))) atTop (𝓝 0) := by exact theorem21_excursion_tv_proof hν

/-- Corollary 22 (`cor:timereversal`). -/
theorem corollary22_forced_jump (hν : HXLoc ν L) :
    Tendsto (fun n => (walkLaw ν).real (uniqueForcedJump n)) atTop (𝓝 1) := by exact corollary22_forced_jump_proof hν

/-- Corollary 22 (`cor:timereversal`). -/
theorem corollary22_reversed_prefix (hν : HXLoc ν L) {n : ℕ} (hn : 0 < n)
    {ω : Increments} (hE : ω ∈ uniqueForcedJump n) :
    Vz n ω = hatI n ω ∧ ∀ i ≤ Vz n ω, Z n ω (Vz n ω) - Z n ω (Vz n ω - i) = hatW n ω i :=
  by exact corollary22_reversed_prefix_proof hν hn hE

/-- Theorem 23 (`thm:RW-local`). -/
theorem theorem23_excursion_path (hν : HXLoc ν L) (ha : IsNorming ν a) :
    Weakly (fun n => (excursionLaw ν n).map
      (fun ω => (walkPathD n |b ν a n| (W ω)).restrict 2))
      (Measure.dirac ((descent false 1).restrict 2)) := by exact theorem23_excursion_path_proof hν ha

/-- Proposition 24 (`prop:luka-local`). -/
theorem proposition24_tree_path (hμ : HμLoc μ L) (ha : IsNorming (stepLaw μ) a) :
    Weakly (fun n => (treeExact μ n).map
      (fun t => (walkPathD n |b (stepLaw μ) a n| (treePosition t)).restrict 2))
      (Measure.dirac ((descent false 1).restrict 2)) := by exact proposition24_tree_path_proof hμ ha

/-- Corollary 25 (`cor:U-local`). -/
theorem corollary25_index_cdf (hμ : HμLoc μ L) :
    ∀ x ∈ Ioo (0 : ℝ) 1, Tendsto (fun n : ℕ => (treeExact μ n).real
      {t | ladderScale (stepLaw μ) (Ustar t) / ladderScale (stepLaw μ) n ≤ x}) atTop (𝓝 x) :=
  by exact corollary25_index_cdf_proof hμ

/-- Corollary 25 (`cor:U-local`). -/
theorem corollary25_index_sublinear (hμ : HμLoc μ L) :
    InProbabilityZero (treeExact μ) (fun n t => (Ustar t : ℝ) / n) := by exact corollary25_index_sublinear_proof hμ

/-- Theorem 27 (`thm:dTVtail`). -/
theorem theorem27_meander_tv (hν : HX ν L) (ha : IsNorming ν a) :
    Tendsto (fun n => tvDist ((meanderLaw ν n).map W) (νn ν a n)) atTop (𝓝 0) := by exact theorem27_meander_tv_proof hν ha

/-- Lemma 29 (`lem:PFCauchy`). -/
theorem lemma29_good_event (hν : HX ν L) (ha : IsNorming ν a) (x : ℕ → ℕ)
    (hsub : Tendsto (fun n : ℕ => (x n : ℝ) / n) atTop (𝓝 0))
    (hwindow : Tendsto (fun n => (walkLaw ν).real {ω | x n ≤ I n ω}) atTop (𝓝 0)) :
    Tendsto (fun n => (νn ν a n).real (G ν a x n)) atTop (𝓝 1) := by exact lemma29_good_event_proof hν ha x hsub hwindow

/-- Theorem 30 (`thm:RW-tail`). -/
theorem theorem30_meander_path_lifetime (hν : HX ν L) (ha : IsNorming ν a) :
    JointTailLimit (meanderLaw ν)
      (fun n ω => walkPathD n |b ν a n| (W ω))
      (fun n ω => ((ζ ω).toNat : ℝ) / n) false := by exact theorem30_meander_path_lifetime_proof hν ha

/-- Proposition 31 (`prop:luka-tail`). -/
theorem proposition31_tree_path_lifetime (hμ : Hμ μ L) (ha : IsNorming (stepLaw μ) a) :
    JointTailLimit (treeAtLeast μ)
      (fun n t => walkPathD n |b (stepLaw μ) a n| (treePosition t))
      (fun n t => (t.size : ℝ) / n) true := by exact proposition31_tree_path_lifetime_proof hμ ha

/-- Corollary 32 (`cor:U-tail`). -/
theorem corollary32_index_cdf (hμ : Hμ μ L) :
    ∀ x ∈ Ioo (0 : ℝ) 1, Tendsto (fun n : ℕ => (treeAtLeast μ n).real
      {t | ladderScale (stepLaw μ) (Ustar t) / ladderScale (stepLaw μ) n ≤ x}) atTop (𝓝 x) :=
  by exact corollary32_index_cdf_proof hμ

/-- Corollary 32 (`cor:U-tail`). -/
theorem corollary32_index_sublinear (hμ : Hμ μ L) :
    InProbabilityZero (treeAtLeast μ) (fun n t => (Ustar t : ℝ) / n) := by exact corollary32_index_sublinear_proof hμ

/-- Corollary 34 (`cor:ScalingNonGeneric`). -/
theorem corollary34_boundary :
    ∃ Lstar : ℝ → ℝ, Slow Lstar ∧ Tendsto Lstar atTop atTop ∧
      Weakly (fun k : ℕ => (mapAtLeast k).map (fun M => scaleGH (Lstar k / k) (boundary M)))
        (JLaw.map circleGH) := by exact corollary34_boundary_proof

/-! ## Cited inputs -/

/-- Berger, Lemma 4.3. -/
theorem berger_lemma43_integrated_tail (hν : HX ν L) (ha : IsNorming ν a) :
    Asymptotic atTop (fun n => ellStar L (a n)) (fun n => ellStar L (n * ellStar L (a n))) ∧
    Asymptotic atTop (fun n => ellStar L (a n)) (fun n => ellStar L |b ν a n|) := by exact berger_lemma43_integrated_tail_proof hν ha

/-- Berger, Theorem 2.4(i) (`2.9`). -/
theorem berger_theorem24_upper (hν : HX ν L) (ha : IsNorming ν a)
    (hlocal : ∃ C > 0, ∀ k : ℕ, 0 < k → ν.real {(k : ℤ)} ≤ C * L k / (k : ℝ)^2) :
    ∃ C > 0, ∀ (n : ℕ) (x : ℤ), 0 < n → 0 < x → a n ≤ (x : ℝ) →
      intWalkProb ν n (⌊b ν a n⌋ + x) ≤ C * n * L x / (x : ℝ)^2 := by exact berger_theorem24_upper_proof hν ha hlocal

/-- Berger, Theorem 2.4(i) (`2.10`). -/
theorem berger_theorem24_local (hν : HXLoc ν L) (ha : IsNorming ν a) (x : ℕ → ℤ)
    (hx : Tendsto (fun n => (x n : ℝ) / a n) atTop atTop) :
    Asymptotic atTop (fun n => intWalkProb ν n (⌊b ν a n⌋ + x n))
      (fun n => n * L (x n) / (x n : ℝ)^2) := by exact berger_theorem24_local_proof hν ha x hx

/-- Berger, Lemma 7.3. -/
theorem berger_lemma73_center (hν : HX ν L) (ha : IsNorming ν a) :
    Asymptotic atTop (b ν a) (fun n => - (n : ℝ) * ellStar L (a n)) ∧
    Tendsto (b ν a) atTop atBot := by exact berger_lemma73_center_proof hν ha

/-- Berger, Lemma 7.3. -/
theorem berger_lemma73_positive (hν : HX ν L) (ha : IsNorming ν a) :
    Asymptotic atTop (fun n => (intWalk ν n).real (Ioi 0))
      (fun n => L |b ν a n| / ellStar L |b ν a n|) ∧
    Asymptotic atTop (sumTail ν) (fun n => L |b ν a n| / ellStar L |b ν a n|) ∧
    Asymptotic atTop
      (fun n => ∑ k ∈ Finset.Icc 1 n, (intWalk ν k).real (Ioi 0) / (k : ℝ))
      (fun n => -Real.log (ellStar L |b ν a n|)) := by exact berger_lemma73_positive_proof hν ha

/-- Berger, Equation (7.23). -/
theorem berger_eq723_power_series (hν : HX ν L) (ha : IsNorming ν a) :
    let B := fun s : ℝ => |b ν a ⌊1 / (1 - s)⌋₊|
    Asymptotic (𝓝[<] (1 : ℝ))
      (fun s => ∑' k : ℕ, (intWalk ν k).real (Ioi 0) * s^k / (k : ℝ))
      (fun s => -Real.log (ellStar L (B s))) ∧
    Asymptotic (𝓝[<] (1 : ℝ))
      (fun s => ∑' k : ℕ, (intWalk ν (k + 1)).real (Ioi 0) * s^k)
      (fun s => (1 / (1 - s)) * L (B s) / ellStar L (B s)) ∧
    Asymptotic (𝓝[<] (1 : ℝ))
      (fun s => ∑' k : ℕ, sumTail ν (k + 1) * s^(k + 1))
      (fun s => (1 / (1 - s)) * L (B s) / ellStar L (B s)) := by exact berger_eq723_power_series_proof hν ha

/-- Darling, Theorem 4.1. -/
theorem darling_theorem41_cauchy_ladder (hν : HX ν L) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => (walkLaw ν).real {ω |
      x ≤ n * (if T ω n = ⊤ then 0 else weakLadderTail ν (T ω n).toNat)})
      atTop (𝓝 (Real.exp (-x))) := by exact darling_theorem41_cauchy_ladder_proof hν hx

/-- Equation (`eq:cvfonctionnelle`). -/
theorem cauchy_functional_limit (hν : HX ν L) (ha : IsNorming ν a) :
    ∃ P : Measure DLoc, IsCauchyProcess P ∧ ∀ horizon : ℝ≥0,
      Weakly (fun n => (walkLaw ν).map
        (fun ω => (centeredWalkD n (a n) (b ν a n) ω).restrict horizon))
        (P.map (DLoc.restrict horizon)) := by exact cauchy_functional_limit_proof hν ha

/-- Theorem 3 (`thm:degrees-local`) and Theorem 6 (`thm:degrees-tail`). -/
theorem cauchy_jumps_poisson {P : Measure DLoc} (hP : IsCauchyProcess P)
    (r : ℝ≥0) : BGW.Probability.IsPoissonRandomMeasure P (jumpAtoms r) (atomIntensity r) :=
  by exact cauchy_jumps_poisson_proof hP r

/-- Theorem 3 (`thm:degrees-local`) and Theorem 6 (`thm:degrees-tail`). -/
theorem ranked_atoms_poisson {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → Measure (ℝ × ℝ)} {r : ℝ} (hr : 0 < r)
    (hξ : BGW.Probability.IsPoissonRandomMeasure P ξ (atomIntensity r)) (k : ℕ) :
    P.map (fun ω (i : Fin k) => atomRank (ξ ω) i) =
      (Measure.pi (fun _ : Fin k => expOne)).map (rankedAtoms k r) := by exact ranked_atoms_poisson_proof hr hξ k

/-- Richier, Proposition 6.2. -/
theorem richier_qStar_disk_partition (k : ℕ) :
    ric17FreePerimeterMeasure qStar 1 (perimeterEvent k) =
      ENNReal.ofReal ((3 / 4 : ℝ) * 6^k / (((k : ℝ) + 3/2) * ((k : ℝ) + 1/2))) := by exact richier_qStar_disk_partition_proof k

/-- Richier, Proposition 6.2. -/
theorem richier_proposition62_qStar :
    ∃ R : Ric17ScoopIdentification qStar, (1 / 6 : ℝ≥0) = R.ρ ^ 2 ∧
      Hμ R.ν (fun x => if x ≤ 2 then 1 else 1 / (Real.log x)^2) := by exact richier_proposition62_qStar_proof

/-- Corollary 3.7 and Lemma 4.1 (Richier). -/
theorem richier_qStar_boundary_law :
    ∃ μ : PMF ℕ, Hμ μ (fun x => if x ≤ 2 then 1 else 1 / (Real.log x)^2) ∧
      ∀ k, IsProbabilityMeasure (mapAtLeast k) ∧
        (mapAtLeast k).map boundary = (treeAtLeast μ (2 * k + 1)).map contractedGH := by exact richier_qStar_boundary_law_proof

/-! ## Measurability of the observables

The laws above are pushforwards. These statements make sure that none of the equalities or
total-variation limits holds only because a pushforward by a non-measurable map is zero. -/

/-- Measurability of the stopped word in Proposition 8 (`prop:GWRW`). -/
theorem measurable_stoppedWord : Measurable stoppedWord := by exact measurable_stoppedWord_proof

/-- Measurability of the Łukasiewicz word in Proposition 8 (`prop:GWRW`). -/
theorem measurable_treeWord : Measurable treeWord := by exact measurable_treeWord_proof

/-- Measurability of the walk positions, used in Theorem 27 (`thm:dTVtail`). -/
theorem measurable_W : Measurable W := by exact measurable_W_proof

/-- Measurability of the deleted bridge in Proposition 20 (`prop:dTV1`). -/
theorem measurable_deleteMax (n : ℕ) : Measurable (deleteMax n) := by exact measurable_deleteMax_proof n

/-- Measurability of the excursion positions in Theorem 21 (`thm:dTVLoc`). -/
theorem measurable_Z (n : ℕ) : Measurable (fun ω (i : Fin (n + 1)) => Z n ω i) := by exact measurable_Z_proof n

/-- The walk law is a probability measure. -/
theorem isProbabilityMeasure_walkLaw : IsProbabilityMeasure (walkLaw ν) := by exact isProbabilityMeasure_walkLaw_proof

/-- The BGW law on finite plane trees is a probability measure for a critical law. -/
theorem isProbabilityMeasure_treeLaw (hc : IsCritical μ) (hμ1 : μ 1 ≠ 1) :
    IsProbabilityMeasure (treeLaw μ) := by exact isProbabilityMeasure_treeLaw_proof hc hμ1

/-- The three-block law of Theorem 27 is a probability measure. -/
theorem isProbabilityMeasure_νn (hν : HX ν L) (ha : IsNorming ν a) (n : ℕ) :
    IsProbabilityMeasure (νn ν a n) := by exact isProbabilityMeasure_νn_proof hν ha n

end CriticalCauchyCondensation

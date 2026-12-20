module

public import CriticalCauchyCondensation.Proofs.Theorem27
import BGW.Analysis.RegularVariation.GeneratingTauberianAbelianAux
import BGW.Looptrees.TailTreeMaximum
import all BGW.Probability.RandomWalk.NegativeDriftPathLimit
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccTheorem6TransferListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTheorem6TransferGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTheorem6TransferMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Theorem6

-- The passage from offspring to increment tails is also used in Proposition 31.
private theorem rightTail_stepLaw_eq (μ : PMF ℕ) {x : ℝ} (_hx : 0 ≤ x) :
    rightTail (stepLaw μ) x = μ.toMeasure.real (Ici ⌈x + 1⌉₊) := by
  rw [rightTail, measureReal_def, stepLaw, Measure.map_apply (measurable_of_countable _)
    MeasurableSet.of_discrete, measureReal_def]
  congr 2
  ext k
  simp only [mem_preimage, mem_ofPred_eq, mem_Ici]
  push_cast
  constructor
  · intro h
    have h' : x + 1 ≤ (k : ℝ) := by linarith
    exact Nat.ceil_le.mpr h'
  · intro h
    have h' : x + 1 ≤ (k : ℝ) := Nat.ceil_le.mp h
    linarith

theorem hμ_to_HX (hμ : Hμ μ L) : HX (stepLaw μ) L := by
  refine ⟨Attraction.stepLaw_lt_neg_one μ, Attraction.integrable_stepLaw hμ.critical,
    Attraction.mean_stepLaw hμ.critical, hμ.slow, ?_⟩
  let N : ℝ → ℕ := fun x => ⌈x + 1⌉₊
  let NR : ℝ → ℝ := fun x => (N x : ℝ)
  have hytop : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  have hNtop : Tendsto N atTop atTop := tendsto_nat_ceil_atTop.comp hytop
  have hNratio : Tendsto (fun x => NR x / x) atTop (𝓝 1) := by
    have hc := (tendsto_nat_ceil_div_atTop (R := ℝ)).comp hytop
    have hfac0 := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
    have hfac : Tendsto (fun x : ℝ => (x + 1) / x) atTop (𝓝 (1 + 0)) := by
      apply hfac0.congr'
      filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
      field_simp
    norm_num at hfac
    have h := hc.mul hfac
    simp only [mul_one] at h
    apply h.congr'
    filter_upwards [eventually_ne_atTop (0 : ℝ),
      (eventually_ge_atTop (0 : ℝ)).mono fun x hx => show x + 1 ≠ 0 by positivity] with x hx hx1
    dsimp [NR, N]
    field_simp
  have hNinv : Tendsto (fun x => (NR x / x)⁻¹) atTop (𝓝 1) := by
    simpa using hNratio.inv₀ one_ne_zero
  have hLs : Tendsto (fun x => L (NR x) / L x) atTop (𝓝 1) :=
    WienerHopfTauberian.tendsto_slow_ratio hμ.slow.measurable
      (fun x hx => (hμ.slow.pos x hx).le) hμ.slow.variation one_pos hNratio
  have ht := hμ.tail.comp hNtop
  change Tendsto (fun x => μ.toMeasure.real (Ici (N x)) / (L (N x) / N x))
    atTop (𝓝 1) at ht
  have hp := (ht.mul hLs).mul hNinv
  change Tendsto (fun x => rightTail (stepLaw μ) x / (L x / x)) atTop (𝓝 1)
  convert hp.congr' ?_ using 1 <;> norm_num
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hx1 : 1 ≤ N x := by
    dsimp [N]
    exact Nat.one_le_ceil_iff.mpr (by linarith)
  have hNx : (1 : ℝ) ≤ NR x := by
    change (1 : ℝ) ≤ (N x : ℕ)
    exact_mod_cast hx1
  have hN0 : NR x ≠ 0 := by positivity
  have hLx : L x ≠ 0 := (hμ.slow.pos x hx0).ne'
  have hLN : L (NR x) ≠ 0 := (hμ.slow.pos (NR x) (zero_lt_one.trans_le hNx)).ne'
  rw [rightTail_stepLaw_eq μ hx0.le]
  change (μ.toMeasure.real (Ici (N x)) / (L (N x) / N x) * (L (NR x) / L x) *
      (x / NR x)) = μ.toMeasure.real (Ici (N x)) / (L x / x)
  dsimp [NR] at hLN ⊢
  field_simp [hLN]

theorem hμ_pmf_one_ne_one (hμ : Hμ μ L) : μ 1 ≠ 1 := by
  intro h
  have hone : μ.toMeasure ({1} : Set ℕ) = 1 := by
    simpa only [PMF.toMeasure_apply_singleton μ 1 (measurableSet_singleton 1)] using h
  obtain ⟨m, hm, htail⟩ := ((eventually_ge_atTop (2 : ℕ)).and
    (hμ.tail.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)))).exists
  have hnull : μ.toMeasure (Ici m) = 0 := by
    apply measure_mono_null (t := ({1} : Set ℕ)ᶜ)
    · intro k hk hk1
      have hkm : m ≤ k := hk
      have he : k = 1 := mem_singleton_iff.mp hk1
      omega
    · exact (prob_compl_eq_zero_iff (measurableSet_singleton 1)).2 hone
  simp [Measure.real, hnull] at htail

theorem weakly_transfer_tv {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace.SeparableSpace E] (P Q : ℕ → ProbabilityMeasure Ω)
    (F : ℕ → Ω → E) (hF : ∀ n, Measurable (F n)) (R : ProbabilityMeasure E)
    (hTV : Tendsto (fun n => tvDist (P n).toMeasure (Q n).toMeasure) atTop (𝓝 0))
    (hQ : Weakly (fun n => (Q n).toMeasure.map (F n)) R.toMeasure) :
    Weakly (fun n => (P n).toMeasure.map (F n)) R.toMeasure := by
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := E)
  let p n := (P n).map (F n)
  let q n := (Q n).map (F n)
  have hq : Tendsto q atTop (𝓝 R) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hQ
  have heq : Tendsto (fun n => e (q n)) atTop (𝓝 (e R)) :=
    e.continuous.continuousAt.tendsto.comp hq
  have hdist : Tendsto (fun n => dist (e (p n)) (e (q n))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hTV
    exact levyProkhorovDist_map_le_tvDist _ _ (hF n)
  have he : Tendsto (fun n => e (p n)) atTop (𝓝 (e R)) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ => dist_nonneg)
      (fun n => dist_triangle (e (p n)) (e (q n)) (e R))
      (by simpa only [add_zero] using hdist.add (tendsto_iff_dist_tendsto_zero.mp heq))
  have hp : Tendsto p atTop (𝓝 R) := by
    simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
      e.symm.continuous.continuousAt.tendsto.comp he
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hp

def positionsToIncrements (w : ℕ → ℤ) : Increments :=
  fun i => w (i + 1) - w i

theorem measurable_positionsToIncrements : Measurable positionsToIncrements :=
  measurable_pi_iff.mpr fun i => (measurable_pi_apply (i + 1)).sub (measurable_pi_apply i)

theorem positionsToIncrements_walk (ω : Increments) :
    positionsToIncrements (W ω) = ω := by
  ext i
  simp [positionsToIncrements, walkPath_succ]

theorem transfer_degrees (hμ : Hμ μ L) (ha : IsNorming (stepLaw μ) a)
    (k : ℕ) {R : ProbabilityMeasure (ℝ × (Fin k → ℝ))}
    (h : Weakly (fun n => (threeBlockLaw (stepLaw μ) a n).map
      (degreeVector a (stepLaw μ) n k ∘ firstPassagePlaneTree)) R.toMeasure) :
    Weakly (fun n => (treeAtLeast μ n).map (degreeVector a (stepLaw μ) n k)) R.toMeasure := by
  let ν := stepLaw μ
  let P (n : ℕ) := (conditionedPathLaw ν n).map W
  let Q (n : ℕ) := (cauchyThreeBlockLaw ν a n).map W
  let F (n : ℕ) := degreeVector a ν n k ∘ firstPassagePlaneTree ∘ positionsToIncrements
  have hF (n : ℕ) : Measurable (F n) :=
    (measurable_of_countable _).comp
      (measurable_firstPassagePlaneTree.comp measurable_positionsToIncrements)
  have heq (n : ℕ) (M : Measure Increments) : (M.map W).map (F n) =
      M.map (degreeVector a ν n k ∘ firstPassagePlaneTree) := by
    rw [Measure.map_map (hF n) measurable_walkPath_fun]
    congr 1
    funext ω
    simp [F, positionsToIncrements_walk]
  have hQ : Weakly (fun n => (Q n).toMeasure.map (F n)) R.toMeasure := by
    intro f
    simpa only [Q, ProbabilityMeasure.toMeasure_map, heq] using h f
  have hP := weakly_transfer_tv P Q F hF R
    (theorem27_meander_tv_proof (hμ_to_HX hμ) ha) hQ
  have hm : LocallyFinite.offspringMean μ.toMeasure ≤ 1 := by
    rw [LocallyFinite.offspringMean_toMeasure, hμ.critical]
  have hTree (n : ℕ) : (P n).toMeasure.map (F n) =
      (treeAtLeast μ n).map (degreeVector a ν n k) := by
    dsimp only [P]
    rw [ProbabilityMeasure.toMeasure_map, heq,
      ← Measure.map_map (measurable_of_countable _) measurable_firstPassagePlaneTree]
    congr 1
    exact congrArg ProbabilityMeasure.toMeasure
      (map_firstPassagePlaneTree_conditionedPathLaw μ hm (hμ_pmf_one_ne_one hμ) n)
  intro f
  simpa only [hTree] using hP f

end Theorem6
end CriticalCauchyCondensation

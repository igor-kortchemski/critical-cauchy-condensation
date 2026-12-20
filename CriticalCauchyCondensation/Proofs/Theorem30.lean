module

public import CriticalCauchyCondensation.Proofs.Theorem27
public import BGW.Probability.SkorokhodRepresentationReal
import CriticalCauchyCondensation.Proofs.CauchyFunctionalLimit
import all BGW.Skorokhod.Basic
import all BGW.Probability.RandomWalk.WienerHopf
import CriticalCauchyCondensation.Proofs.Proposition15
import all BGW.Probability.RandomWalk.NegativeDriftPathLimit
import BGW.Probability.RandomWalk.NegativeDriftPathCouplingAux
import BGW.Probability.RandomWalk.NegativeDriftPathTimeChangeAux
import all BGW.StableTrees.IndexOne.LadderTimesAuxCenter
import all BGW.StableTrees.IndexOne.Tail
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Proof of Theorem 30

The corresponding statement in `CriticalCauchyCondensation.Statements` is proved by
the theorem of this module.
-/

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccTheorem30ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTheorem30GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTheorem30MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Theorem30

@[expose] def positionLifetime (w : ℕ → ℤ) : ℕ∞ :=
  hittingAfter (fun i (w : ℕ → ℤ) => w i) (Iio (0 : ℤ)) 1 w

private theorem measurable_positionLifetime : Measurable positionLifetime := by
  have hle (n : ℕ) : MeasurableSet {w | positionLifetime w ≤ (n : ℕ∞)} := by
    have heq : {w | positionLifetime w ≤ (n : ℕ∞)} =
        ⋃ j ∈ Icc 1 n, (fun w : ℕ → ℤ => w j) ⁻¹' Iio (0 : ℤ) := by
      ext w
      simp only [positionLifetime, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop,
        Set.mem_preimage]
      exact hittingAfter_le_iff
    rw [heq]
    exact MeasurableSet.biUnion (to_countable _) fun j _ =>
      measurable_pi_apply j measurableSet_Iio
  rw [ENat.measurable_iff]
  intro n
  cases n with
  | zero =>
    convert hle 0 using 1
    ext w
    simp
  | succ n =>
    convert (hle (n + 1)).diff (hle n) using 1
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
      not_le]
    exact ⟨fun h => by rw [h]; exact ⟨le_rfl, ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n)⟩,
      fun h => le_antisymm h.1 (by exact_mod_cast (Order.add_one_le_of_lt h.2))⟩

@[expose] def observe (T : ℝ≥0) (n : ℕ) (B : ℝ) (w : ℕ → ℤ) : D (T : ℝ) ℝ × ℝ :=
  ((walkPathD n B w).restrict T, ((positionLifetime w).toNat : ℝ) / n)

theorem measurable_observe (T : ℝ≥0) (n : ℕ) (B : ℝ) :
    Measurable (observe T n B) := by
  apply Measurable.prodMk
  · rw [measurable_iff_comap_le]
    change MeasurableSpace.comap _ (inferInstance : MeasurableSpace (D (T : ℝ) ℝ)) ≤ _
    rw [measurableSpace_eq_iSup_comap_eval (T := (T : ℝ)) (E := ℝ)
      (S := Set.univ) dense_univ T.coe_nonneg (by simp)]
    simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
      Function.comp_def]
    intro t _
    let j := ⌊(n : ℝ) * ((t : ℝ) - 1)⌋
    change MeasurableSpace.comap (fun w : ℕ → ℤ =>
      if j < 0 then 0 else (w j.toNat : ℝ) / B) _ ≤ _
    by_cases hj : j < 0
    · simpa only [hj, ite_true] using (measurable_const (a := (0 : ℝ))).comap_le
    · simp only [hj, ite_false]
      exact (((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
        (measurable_pi_apply j.toNat)).div_const B).comap_le
  · exact ((measurable_of_countable (fun k : ℕ∞ => (k.toNat : ℝ))).comp
      measurable_positionLifetime).div_const _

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

theorem absCenter_atTop (hν : HX ν L) (ha : IsNorming ν a) :
    Tendsto (fun n => |b ν a n|) atTop atTop :=
  LadderTimesAux.absCenter_atTop (CauchyFunctionalLimit.indexOneStepLaw hν) hν.centered ha

-- Rounding the conditioning level up preserves the closed tail on the integer lattice.
theorem tailJump_coupling (hν : HX ν L) {B : ℕ → ℝ} (hB : Tendsto B atTop atTop) :
    ∃ X : ℕ → ℝ → ℤ, ∃ J : ℝ → ℝ,
      (∀ n, Measurable (X n)) ∧ Measurable J ∧
      (∀ᶠ n in atTop, BGW.Probability.RealCoupling.unitProbability.map (X n) =
        (tailStepLaw ν (B n)).toMeasure) ∧
      BGW.Probability.RealCoupling.unitProbability.map J = JLaw ∧
      ∀ᵐ u ∂BGW.Probability.RealCoupling.unitProbability, 1 ≤ J u ∧
        Tendsto (fun n => (X n u : ℝ) / B n) atTop (𝓝 (J u)) := by
  let Q : ProbabilityMeasure ℝ := paretoJumpLaw one_pos one_pos
  let m (n : ℕ) := ⌈B n⌉₊
  have hm : Tendsto m atTop atTop := by
    exact tendsto_nat_ceil_atTop.comp hB
  have hreg := (CauchyFunctionalLimit.indexOneStepLaw hν).nonstrictTail_regVary
  obtain ⟨X, J, hX, hJ, hXlaw, hJlaw, hlim⟩ :=
    exists_tailStep_coupling ν one_pos hreg Q
      (fun x hx => paretoJumpLaw_real_Ici one_pos one_pos hx) (fun x => by
        change paretoMeasure 1 1 {x} = 0
        rw [paretoMeasure, withDensity_apply _ (measurableSet_singleton x)]
        simp)
  have hc : Tendsto (fun n => (m n : ℝ) / B n) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun n => 1 + 1 / B n)
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hB)
    · filter_upwards [hB.eventually_gt_atTop 0] with n hn
      simpa only [one_mul, le_div_iff₀ hn] using (Nat.le_ceil (B n))
    · filter_upwards [hB.eventually_gt_atTop 0] with n hn
      rw [div_le_iff₀ hn, add_mul, one_mul, div_mul_cancel₀ _ hn.ne']
      exact (Nat.ceil_lt_add_one hn.le).le
  refine ⟨X ∘ m, J, fun n => hX (m n), hJ, ?_, hJlaw, ?_⟩
  · filter_upwards [hm.eventually_gt_atTop 0, hB.eventually_gt_atTop 0] with n hmpos hb
    have hset : {z : ℤ | (m n : ℝ) ≤ z} = {z : ℤ | B n ≤ z} := by
      ext z
      simp only [Set.mem_ofPred_eq]
      rw [show (m n : ℝ) = (⌈B n⌉ : ℤ) from by
        exact_mod_cast (Int.natCast_ceil_eq_ceil hb.le)]
      exact_mod_cast (Int.ceil_le (a := B n) (z := z))
    have hz := tail_ne_zero ν hreg (B n)
    rw [Function.comp_apply, hXlaw _ hmpos, one_mul, tailStepLaw_toMeasure,
      tailStepLaw_toMeasure ν hz, hset]
    rwa [hset]
  · filter_upwards [hlim] with u hu
    refine ⟨hu.1, ?_⟩
    rw [← mul_one (J u)]
    refine ((hu.2.comp hm).mul hc).congr' ?_
    filter_upwards [hm.eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply]
    rw [div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]

@[expose] def centeredRadius (K : ℕ) (n : ℕ) (ω : Increments) : ℝ :=
  dist ((centeredWalkD n (a n) (b ν a n) ω).restrict K) (DLoc.zero.restrict K)

omit [IsProbabilityMeasure ν] in
theorem measurable_centeredRadius (K n : ℕ) :
    Measurable (centeredRadius (ν := ν) (a := a) K n) :=
  (CauchyFunctionalLimit.measurable_centeredWalkD_restrict K n).dist measurable_const

theorem abs_eval_le_dist_zero {T : ℝ≥0} (f : D (T : ℝ) ℝ)
    (t : Icc (0 : ℝ) (T : ℝ)) : |f t| ≤ dist f (DLoc.zero.restrict T) := by
  rw [dist_eq_j1Dist]
  apply le_ciInf
  intro σ
  refine le_trans ?_ (le_max_right _ _)
  convert le_ciSup (bddAbove_range_dist f (DLoc.zero.restrict T) σ) t using 1
  simp [DLoc.zero, DLoc.restrict]

-- Evaluation at the lattice times bounds the error in the slope by the centered J1 radius.
theorem uniform_drift_bound (hν : HX ν L) (ha : IsNorming ν a) (K : ℕ) :
    ∀ᶠ n in atTop, ∀ (ω : Increments) (j : ℕ), j ≤ K * n →
      |(W ω j : ℝ) / |b ν a n| + (j : ℝ) / n| ≤
        (a n / |b ν a n|) * centeredRadius (ν := ν) (a := a) K n ω := by
  have hs := CauchyFunctionalLimit.indexOneStepLaw hν
  filter_upwards [LadderTimesAux.center_calibration_basic hs hν.centered ha,
    eventually_gt_atTop (0 : ℕ), (hs.tendsto_scale_atTop ha).eventually_gt_atTop 0]
    with n hb hn ha' ω j hj
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let t : Icc (0 : ℝ) ((K : ℝ≥0) : ℝ) := ⟨j / (n : ℝ), by positivity, by
    apply (div_le_iff₀ hn').mpr
    exact_mod_cast hj⟩
  have he : (centeredWalkD n (a n) (b ν a n) ω).restrict K t =
      (W ω j : ℝ) / a n - (b ν a n / a n) * (j / (n : ℝ)) := by
    change (W ω (⌊(n : ℝ) * (j / (n : ℝ) - 0)⌋ : ℤ).toNat : ℝ) / a n - _ = _
    rw [sub_zero, mul_div_cancel₀ _ hn'.ne', Int.floor_natCast, Int.toNat_natCast]
    rfl
  have h := abs_eval_le_dist_zero ((centeredWalkD n (a n) (b ν a n) ω).restrict K) t
  rw [he] at h
  have hp : 0 < a n / |b ν a n| := div_pos ha' (abs_pos.mpr hb.1.ne)
  change _ ≤ (a n / |b ν a n|) *
    dist ((centeredWalkD n (a n) (b ν a n) ω).restrict K) (DLoc.zero.restrict K)
  convert mul_le_mul_of_nonneg_left h hp.le using 1
  rw [← abs_of_pos hp, ← abs_mul, abs_of_neg hb.1]
  congr 1
  field_simp [ha'.ne', hb.1.ne, hn'.ne']
  ring

theorem centeredRadius_scaled_inProbability (hν : HX ν L) (ha : IsNorming ν a)
    (K : ℕ) :
    TendstoInMeasure (walkLaw ν)
      (fun n ω => a n / |b ν a n| * centeredRadius (ν := ν) (a := a) K n ω)
      atTop (fun _ => 0) := by
  obtain ⟨P, hP, hlim⟩ := cauchy_functional_limit_proof hν ha
  let _ : IsProbabilityMeasure P := hP.1
  let M : ProbabilityMeasure Increments := ⟨walkLaw ν, by unfold walkLaw; infer_instance⟩
  let f (n : ℕ) (ω : Increments) := (centeredWalkD n (a n) (b ν a n) ω).restrict (K : ℝ≥0)
  let d (x : D ((K : ℝ≥0) : ℝ) ℝ) := dist x (DLoc.zero.restrict (K : ℝ≥0))
  have hd : Continuous d := continuous_id.dist continuous_const
  have hf (n : ℕ) : Measurable (f n) := CauchyFunctionalLimit.measurable_centeredWalkD_restrict K n
  let Q : ProbabilityMeasure (D ((K : ℝ≥0) : ℝ) ℝ) := ⟨P.map (DLoc.restrict K), inferInstance⟩
  have ht : Tendsto (fun n => M.map (f n)) atTop (𝓝 Q) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr (hlim K)
  let q (n : ℕ) := (M.map (f n)).map d
  have hq : Tendsto q atTop (𝓝 (Q.map d)) := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht hd
  let S := insert (Q.map d) (Set.range q)
  have hc : IsCompact (closure S) := hq.isCompact_insert_range.closure
  have htail := tendsto_measure_norm_gt_of_isTightMeasureSet
    (isTightMeasureSet_of_isCompact_closure hc)
  let _ : IsProbabilityMeasure (walkLaw ν) := M.2
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  apply ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _) |>.mp
  rw [tendsto_order]
  refine ⟨fun l hl => Eventually.of_forall fun _ => hl.trans_le ENNReal.toReal_nonneg,
    fun u hu => ?_⟩
  obtain ⟨R, hR⟩ := eventually_atTop.mp (htail.eventually_lt_const
    (ENNReal.ofReal_pos.mpr hu))
  let r := max 1 R
  have hr : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
  have hs := LadderTimesAux.a_div_absCenter (CauchyFunctionalLimit.indexOneStepLaw hν)
    hν.centered ha
  change Tendsto (fun n => a n / |b ν a n|) atTop (𝓝 0) at hs
  filter_upwards [hs.eventually_lt_const (div_pos hε hr),
    ((CauchyFunctionalLimit.indexOneStepLaw hν).tendsto_scale_atTop ha).eventually_gt_atTop 0]
    with n hn han
  have hsub : {ω : Increments | ε ≤
      dist (a n / |b ν a n| * centeredRadius (ν := ν) (a := a) K n ω) 0}
      ⊆ (d ∘ f n) ⁻¹' {x | r < ‖x‖} := by
    intro ω hω
    have hd0 : 0 ≤ centeredRadius (ν := ν) (a := a) K n ω := dist_nonneg
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_mul,
      abs_of_nonneg (div_nonneg han.le (abs_nonneg _)), abs_of_nonneg hd0] at hω
    change r < ‖centeredRadius (ν := ν) (a := a) K n ω‖
    rw [Real.norm_of_nonneg hd0]
    by_contra! hle
    have hh := mul_le_mul_of_nonneg_left hle (div_nonneg han.le (abs_nonneg (b ν a n)))
    have hh' := (lt_div_iff₀ hr).mp hn
    linarith
  have hp : (walkLaw ν) ((d ∘ f n) ⁻¹' {x | r < ‖x‖}) = (q n).toMeasure {x | r < ‖x‖} := by
    change _ = (M.toMeasure.map (f n)).map d _
    rw [Measure.map_map hd.measurable (hf n),
      Measure.map_apply (hd.measurable.comp (hf n)) (measurableSet_lt measurable_const (by fun_prop))]
    rfl
  have hhmem : (q n).toMeasure ∈ {x | ∃ μ ∈ S, μ.toMeasure = x} :=
    ⟨q n, Set.mem_insert_of_mem _ (Set.mem_range_self n), rfl⟩
  have hh := (le_iSup₂ (f := fun μ (_ : μ ∈ {x | ∃ μ ∈ S, μ.toMeasure = x}) =>
    μ {x | r < ‖x‖}) (q n).toMeasure hhmem).trans_lt (hR r (le_max_right _ _))
  have hh' : (walkLaw ν) {ω | ε ≤
      dist (a n / |b ν a n| * centeredRadius (ν := ν) (a := a) K n ω) 0} <
        ENNReal.ofReal u := (measure_mono hsub).trans_lt (hp ▸ hh)
  simpa only [ENNReal.toReal_ofReal hu.le] using
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hh'

theorem walkPathD_eval_natFloor (n : ℕ) (B : ℝ) {w : ℕ → ℤ}
    (hw : w 0 = 0) (T : ℝ≥0) (t : Icc (0 : ℝ) (T : ℝ)) :
    (walkPathD n B w).restrict T t = (w ⌊(n : ℝ) * ((t : ℝ) - 1)⌋₊ : ℝ) / B := by
  let x := (n : ℝ) * ((t : ℝ) - 1)
  change (if ⌊x⌋ < 0 then 0 else (w ⌊x⌋.toNat : ℝ) / B) = _
  rw [← Int.floor_toNat]
  split_ifs with h
  · rw [Int.toNat_of_nonpos h.le, hw, Int.cast_zero, zero_div]
  · rfl

theorem descent_eval (T : ℝ≥0) (r : ℝ) (t : Icc (0 : ℝ) (T : ℝ)) :
    (descent false r).restrict T t = if 1 ≤ (t : ℝ) then r - ((t : ℝ) - 1) else 0 := by
  change (if 1 ≤ (t : ℝ) then (1 : ℝ) else 0) * (r - ((t : ℝ) - 1)) = _
  split_ifs <;> simp

-- Align the limiting jump at time one with the sampled jump at time `1 + p / n`.
theorem dist_le_timeChange_cost {T : ℝ} (f g : D T ℝ) (σ : TimeChange T) :
    dist f g ≤ max (⨆ t, |(σ t : ℝ) - t|) (⨆ t, dist (f (σ t)) (g t)) := by
  rw [dist_eq_j1Dist]
  calc
    j1Dist f g ≤ j1Cost f g σ.symm := j1Dist_le_cost f g σ.symm
    _ = _ := (j1AltCost_eq_j1Cost_symm f g σ).symm

private theorem dist_path_of_prefix_and_descent {T : ℝ≥0} {n p : ℕ}
    (hn : 0 < n) (hp : 0 < p) (hT : 1 + (p : ℝ) / n < (T : ℝ))
    {w : ℕ → ℤ} (hw : w 0 = 0) (B r δ : ℝ) (hδ : 0 ≤ δ)
    (hpre : ∀ j < p, |(w j : ℝ) / B| ≤ δ)
    (hpost : ∀ j, p ≤ j → (j : ℝ) ≤ n * (T : ℝ) →
      |(w j : ℝ) / B - (r - (j : ℝ) / n)| ≤ δ) :
    dist ((walkPathD n B w).restrict T) ((descent false r).restrict T) ≤
      δ + (p : ℝ) / n + 1 / n := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let c : ℝ := 1 + (p : ℝ) / n
  have hc : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  have hc' : |c - 1| = (p : ℝ) / n := by
    rw [show c - 1 = (p : ℝ) / n by dsimp [c]; ring, abs_of_nonneg (by positivity)]
  obtain ⟨σ, halign, hdisp⟩ :=
    exists_align_timeChange (hc.trans_lt hT) (zero_lt_one.trans_le hc) hT
  refine (dist_le_timeChange_cost _ _ σ).trans ?_
  let : Nonempty (Icc (0 : ℝ) (T : ℝ)) := ⟨⟨0, le_rfl, T.coe_nonneg⟩⟩
  refine max_le (ciSup_le fun t => ?_) (ciSup_le fun t => ?_)
  · rw [← hc']
    exact (hdisp t).trans (by rw [hc']; linarith [show 0 ≤ (1 : ℝ) / n by positivity])
  · let s := σ t
    let x := (n : ℝ) * ((s : ℝ) - 1)
    let j := ⌊x⌋₊
    have hcut : p ≤ j ↔ c ≤ (s : ℝ) := by
      rw [Nat.le_floor_iff' hp.ne']
      change (p : ℝ) ≤ (n : ℝ) * ((s : ℝ) - 1) ↔ _
      rw [mul_comm (n : ℝ), ← div_le_iff₀ hn']
      dsimp [c]
      constructor <;> intro h <;> linarith
    change dist ((walkPathD n B w).restrict T s) ((descent false r).restrict T t) ≤ _
    rw [walkPathD_eval_natFloor n B hw, descent_eval, Real.dist_eq]
    change |(w j : ℝ) / B - (if 1 ≤ (t : ℝ) then r - ((t : ℝ) - 1) else 0)| ≤ _
    by_cases ht : 1 ≤ (t : ℝ)
    · rw [ite_eq_left ht]
      have hcs := (halign t).mp ht
      have hs := hc.trans hcs
      have hx : 0 ≤ x := mul_nonneg hn'.le (sub_nonneg.mpr hs)
      have hj₁ : (j : ℝ) / n ≤ (s : ℝ) - 1 := by
        rw [div_le_iff₀ hn', mul_comm]
        exact Nat.floor_le hx
      have hj₂ : (s : ℝ) - 1 < (j : ℝ) / n + 1 / n := by
        rw [← add_div, lt_div_iff₀ hn', mul_comm]
        exact Nat.lt_floor_add_one _
      have hjT : (j : ℝ) ≤ n * (T : ℝ) := (Nat.floor_le hx).trans
        (mul_le_mul_of_nonneg_left (by linarith [s.2.2]) hn'.le)
      have herr := hpost j (hcut.mpr hcs) hjT
      have ht' := abs_le.mp (hdisp t)
      rw [hc'] at ht'
      apply abs_le.mpr
      constructor <;> linarith [(abs_le.mp herr).1, (abs_le.mp herr).2]
    · rw [ite_eq_right ht, sub_zero]
      have hj := lt_of_not_ge (fun hj => ht ((halign t).mpr (hcut.mp hj)))
      exact (hpre j hj).trans (by
        have h₁ : 0 ≤ (p : ℝ) / n := by positivity
        have h₂ : 0 ≤ (1 : ℝ) / n := by positivity
        linarith)

-- The nonnegative prefix and the uniform descent estimates bracket the first negative time.
theorem lifetime_of_prefix_and_descent {n p K : ℕ} (hn : 0 < n)
    (_hp : 0 < p) {w : ℕ → ℤ} {B r δ : ℝ} (hB : 0 < B) (hδ : 0 ≤ δ)
    (hpr : (p : ℝ) / n ≤ r) (hK : r + δ + 1 / n ≤ (K : ℝ))
    (hpre : ∀ j < p, 0 ≤ w j)
    (hpost : ∀ j, p ≤ j → j ≤ K * n →
      |(w j : ℝ) / B - (r - (j : ℝ) / n)| ≤ δ) :
    |((positionLifetime w).toNat : ℝ) / n - r| ≤ δ + 1 / n := by
  have hn' := Nat.cast_pos (α := ℝ).mpr hn
  let s := ⌊(r + δ) * (n : ℝ)⌋₊ + 1
  have hx : 0 ≤ (r + δ) * (n : ℝ) := mul_nonneg
    ((div_nonneg (Nat.cast_nonneg p) hn'.le).trans (hpr.trans (le_add_of_nonneg_right hδ))) hn'.le
  have hs₁ : r + δ < (s : ℝ) / n := by
    rw [lt_div_iff₀ hn', Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hs₂ : (s : ℝ) / n ≤ r + δ + 1 / n := by
    rw [Nat.cast_add, Nat.cast_one, add_div]
    exact add_le_add_left ((div_le_iff₀ hn').mpr (Nat.floor_le hx)) _
  have hps : p ≤ s := by
    have h : (p : ℝ) / n ≤ (s : ℝ) / n :=
      hpr.trans ((le_add_of_nonneg_right hδ).trans hs₁.le)
    exact_mod_cast (div_le_div_iff_of_pos_right hn').mp h
  have hsK : s ≤ K * n := by
    have h := (div_le_iff₀ hn').mp (hs₂.trans hK)
    exact_mod_cast h
  have hneg : w s < 0 := by
    have hh := (abs_le.mp (hpost s hps hsK)).2
    have hsneg := (div_lt_iff₀ hB).mp (by linarith : (w s : ℝ) / B < 0)
    exact_mod_cast (show (w s : ℝ) < 0 by simpa using hsneg)
  have hhit : positionLifetime w ≤ (s : ℕ∞) :=
    hittingAfter_le_of_mem (by omega : 1 ≤ s) hneg
  have hfin : positionLifetime w ≠ ⊤ := ne_of_lt (hhit.trans_lt (ENat.natCast_lt_top s))
  obtain ⟨H, hH⟩ := ENat.ne_top_iff_exists.mp hfin
  have hHN : (positionLifetime w).toNat = H := by rw [← hH, ENat.toNat_natCast]
  have hHneg : w H < 0 := by
    have hh := hittingAfter_mem_set_of_ne_top
      (u := fun i (w : ℕ → ℤ) => w i) (s := Iio (0 : ℤ)) (n := 1) (ω := w) hfin
    change w (positionLifetime w).untopA < 0 at hh
    rw [← hH] at hh
    exact hh
  have hpH : p ≤ H := le_of_not_gt (fun h => hHneg.not_ge (hpre H h))
  have hHs : H ≤ s := by rwa [← hH, ENat.natCast_le_natCast] at hhit
  have hlo := (abs_le.mp (hpost H hpH (hHs.trans hsK))).1
  have hhi := (div_le_div_of_nonneg_right (Nat.cast_le.mpr hHs) hn'.le).trans hs₂
  have hnH : (w H : ℝ) / B < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hHneg) hB
  rw [hHN, abs_le]
  constructor <;> linarith [show 0 ≤ (1 : ℝ) / n by positivity]

-- The prefix reversal from BGW's Wiener–Hopf factorization.
@[expose] def reverseWalkPrefix (j : ℕ) (ω : Increments) : Increments :=
  fun i => ω (if i < j then j - 1 - i else i)

theorem walkPath_reverseWalkPrefix (ω : Increments) {j k : ℕ} (hk : k ≤ j) :
    walkPath (reverseWalkPrefix j ω) k = walkPath ω j - walkPath ω (j - k) :=
  walkPath_reversePrefix ω hk

private def cutPrefix (k : ℕ) (ω : Increments) : Increments :=
  fun i => if i < k then ω i else 0

private theorem measurable_cutPrefix (k : ℕ) : Measurable (cutPrefix k) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i < k
  · simpa [cutPrefix, hi] using (measurable_pi_apply i : Measurable (fun ω : Increments => ω i))
  · simpa only [cutPrefix, hi, ite_false] using (measurable_const (a := (0 : ℤ)))

private theorem splice_cutPrefix (k : ℕ) (α β : Increments) (x : ℤ) :
    spliceIncrements k (cutPrefix k α) x β = spliceIncrements k α x β := by
  funext i
  by_cases h : i < k
  · simp [spliceIncrements_apply_of_lt h, cutPrefix, h]
  · unfold spliceIncrements
    simp [h]

theorem prefixEvent_ne_zero (hν : HX ν L) (k : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ν) (prefixEvent (k + 1)) ≠ 0 :=
  prefix_ne_zero ν (CauchyFunctionalLimit.indexOneStepLaw hν).nonstrictTail_regVary k

-- On the event that the last record is at `k`, reversal turns the left block into a meander.
-- The strict negative condition on the right block uses disjoint coordinates.
private theorem map_reversed_ladder_prefix (hν : HX ν L) {n k : ℕ} (hk : k ≤ n) :
    ((walkLaw ν).restrict {ω | I n ω = k}).map (cutPrefix k ∘ reversePrefix k) =
      ENNReal.ofReal ((walkLaw ν).real {ω | I n ω = k}) •
        ((conditionedPathLaw ν (k + 1)).toMeasure.map (cutPrefix k)) := by
  let μ := walkLaw ν
  let : IsProbabilityMeasure μ := by unfold μ walkLaw; infer_instance
  let e := prefixEvent (k + 1)
  let N := negativeEvent (n - k)
  let C := cutPrefix k
  let rev := reversePrefix k
  let shift := shiftPrefix k
  let E := {ω : Increments | I n ω = k}
  have hE : MeasurableSet E :=
    (measurable_lastWeakLadder n) (measurableSet_singleton k)
  have he : MeasurableSet e := measurableSet_prefixEvent _
  have hN : MeasurableSet N := measurableSet_weakLadderTail _
  have hcase : E = rev ⁻¹' e ∩ shift ⁻¹' N := by
    change {ω | lastWeakLadder n ω = k} =
      reversePrefix k ⁻¹' entranceEvent k ∩ shiftPrefix k ⁻¹' negativeEvent (n - k)
    rw [← lastMaximumEvent_eq hk]
    ext ω
    rw [mem_ofPred_eq, lastWeakLadder_eq_iff]
    exact and_iff_right hk
  have he0 : μ e ≠ 0 := prefixEvent_ne_zero hν k
  have hmeas : Measurable C := measurable_cutPrefix k
  ext S hS
  have hA : MeasurableSet (C ⁻¹' S ∩ e) := (hmeas hS).inter he
  let left (ω : Increments) (i : Iio k) := ω i
  let right (ω : Increments) (i : Ici k) := ω i
  let leftCut (x : Iio k → ℤ) (i : ℕ) :=
    if hi : i < k then x ⟨k - 1 - i, by show k - 1 - i < k; omega⟩ else 0
  let rightShift (x : Ici k → ℤ) (i : ℕ) := x ⟨k + i, by simp⟩
  have hind : IndepFun left right μ :=
    (iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ z => z) (by fun_prop)).indepFun_set
      _ _ (Set.Iio_disjoint_Ici le_rfl) (by fun_prop)
  have hleft : leftCut ∘ left = C ∘ rev := by
    funext ω i
    by_cases hi : i < k <;> simp [leftCut, left, C, cutPrefix, rev, reversePrefix, hi]
  have hright : rightShift ∘ right = shift := rfl
  have hml : Measurable leftCut := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i < k
    · simpa [leftCut, hi] using
        (measurable_pi_apply (⟨k - 1 - i, by change k - 1 - i < k; omega⟩ : Iio k) :
          Measurable (fun w : Iio k → ℤ => w _))
    · simpa only [leftCut, hi, dite_false] using (measurable_const (a := (0 : ℤ)))
  have hmr : Measurable rightShift := Measurable.of_eval fun _ => measurable_pi_apply _
  have hcutW (ω : Increments) (j : ℕ) (hj : j ≤ k) : W (C ω) j = W ω j := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [C, cutPrefix, (Finset.mem_range.mp hi).trans_le hj]
  have hcutE : C ⁻¹' e = e := by
    ext ω
    change (∀ j < k + 1, 0 ≤ W (C ω) j) ↔ (∀ j < k + 1, 0 ≤ W ω j)
    exact forall_congr' fun j => imp_congr_right (fun hj => by rw [hcutW ω j (by omega)])
  have hleft' : left ⁻¹' (leftCut ⁻¹' (S ∩ e)) = rev ⁻¹' (C ⁻¹' S ∩ e) := by
    rw [← Set.preimage_comp, hleft, Set.preimage_comp, Set.preimage_inter, hcutE]
  have hright' : right ⁻¹' (rightShift ⁻¹' N) = shift ⁻¹' N := rfl
  have hmeasure := hind.measure_inter_preimage_eq_mul _ _
    (hml (hS.inter he)) (hmr hN)
  rw [hleft', hright', ← Measure.map_apply (measurable_reversePrefix k) hA,
    ← Measure.map_apply (measurable_shiftPrefix k) hN,
    show μ.map rev = μ from map_reversePrefix ν k,
    show μ.map shift = μ from map_shiftPrefix ν k] at hmeasure
  have heq : (C ∘ rev) ⁻¹' S ∩ E = rev ⁻¹' (C ⁻¹' S ∩ e) ∩ shift ⁻¹' N := by
    rw [hcase, ← inter_assoc, Set.preimage_comp, ← Set.preimage_inter]
  have hweight : ENNReal.ofReal (μ.real E) = μ e * μ N := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), hcase]
    have h := hind.measure_inter_preimage_eq_mul _ _ (hml he) (hmr hN)
    have hleftE : left ⁻¹' (leftCut ⁻¹' e) = rev ⁻¹' e := by
      rw [← Set.preimage_comp, hleft, Set.preimage_comp, hcutE]
    rw [hleftE, hright', ← Measure.map_apply (measurable_reversePrefix k) he,
      ← Measure.map_apply (measurable_shiftPrefix k) hN,
      show μ.map rev = μ from map_reversePrefix ν k,
      show μ.map shift = μ from map_shiftPrefix ν k] at h
    exact h
  change ((μ.restrict E).map (C ∘ rev)) S =
    (ENNReal.ofReal (μ.real E) • ((conditionedPathLaw ν (k + 1)).toMeasure.map C)) S
  rw [Measure.map_apply (hmeas.comp (measurable_reversePrefix k)) hS,
    Measure.restrict_apply ((hmeas.comp (measurable_reversePrefix k)) hS), heq, hmeasure,
    Measure.smul_apply, smul_eq_mul, hweight, Measure.map_apply hmeas hS,
    conditionedPathLaw_toMeasure ν he0, cond_apply' (hmeas hS)]
  change μ (C ⁻¹' S ∩ e) * μ N = μ e * μ N * ((μ e)⁻¹ * μ (e ∩ C ⁻¹' S))
  rw [inter_comm e]
  rw [mul_comm (μ e) (μ N), mul_assoc (μ N), ← mul_assoc (μ e),
    ENNReal.mul_inv_cancel he0 (measure_ne_top _ _), one_mul, mul_comm]

abbrev CouplingSpace := Increments × ℝ × Increments

@[expose] def couplingMeasure (ν : Measure ℤ) : Measure CouplingSpace :=
  (walkLaw ν).prod (BGW.Probability.RealCoupling.unitProbability.prod (walkLaw ν))

theorem measurable_splice_reversed (n : ℕ) {X : ℝ → ℤ} (hX : Measurable X) :
    Measurable (fun q : CouplingSpace =>
      spliceIncrements (I n q.1) (reverseWalkPrefix (I n q.1) q.1) (X q.2.1) q.2.2) := by
  let f (k : ℕ) (q : CouplingSpace) :=
    spliceIncrements k (reversePrefix k q.1) (X q.2.1) q.2.2
  have hf (k : ℕ) : Measurable (f k) :=
    (measurable_spliceIncrements k).comp
      (((measurable_reversePrefix k).comp measurable_fst).prodMk
        ((hX.comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)))
  have hg (S : Set Increments) (hS : MeasurableSet S) :
      MeasurableSet {q : CouplingSpace | f (I n q.1) q ∈ S} := by
    have he : {q : CouplingSpace | f (I n q.1) q ∈ S} =
        ⋃ k : ℕ, {q | I n q.1 = k} ∩ f k ⁻¹' S := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, h, hq⟩ => h.symm ▸ hq⟩
    rw [he]
    exact MeasurableSet.iUnion fun k =>
      (((measurable_lastWeakLadder n).comp measurable_fst) (measurableSet_singleton k)).inter
        (hf k hS)
  exact fun S hS => hg S hS

theorem map_reversed_splice (hν : HX ν L) (n : ℕ) (B : ℝ) {X : ℝ → ℤ}
    (hX : Measurable X) (hXlaw : BGW.Probability.RealCoupling.unitProbability.map X =
      (tailStepLaw ν B).toMeasure) :
    (couplingMeasure ν).map (fun q : CouplingSpace =>
      spliceIncrements (I n q.1) (reverseWalkPrefix (I n q.1) q.1) (X q.2.1) q.2.2) =
      Measure.sum fun k : Fin (n + 1) =>
        ENNReal.ofReal ((walkLaw ν).real {ω | I n ω = k.1}) •
          (((conditionedPathLaw ν (k.1 + 1)).toMeasure).prod
            ((tailStepLaw ν B).toMeasure.prod (walkLaw ν))).map
              (fun q : Increments × ℤ × Increments => spliceIncrements k.1 q.1 q.2.1 q.2.2) := by
  let U := BGW.Probability.RealCoupling.unitProbability
  let P := walkLaw ν
  let : IsProbabilityMeasure P := by unfold P walkLaw; infer_instance
  let : IsProbabilityMeasure U := inferInstance
  let M := couplingMeasure ν
  let F (q : CouplingSpace) :=
    spliceIncrements (I n q.1) (reversePrefix (I n q.1) q.1) (X q.2.1) q.2.2
  let A (k : Fin (n + 1)) := {ω : Increments | I n ω = k.1}
  let E (k : Fin (n + 1)) := A k ×ˢ (univ : Set (ℝ × Increments))
  have hA (k : Fin (n + 1)) : MeasurableSet (A k) :=
    (measurable_lastWeakLadder n) (measurableSet_singleton _)
  have hpart : (⋃ k, E k) = univ := by
    refine eq_univ_of_forall fun q => ?_
    exact Set.mem_iUnion.mpr ⟨⟨I n q.1, Nat.lt_succ_of_le (lastWeakLadder_mem n q.1).1⟩,
      rfl, Set.mem_univ _⟩
  have hdis : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro q hqi hqj
    exact hij (Fin.ext (hqi.1.symm.trans hqj.1))
  have hsum : M = Measure.sum (fun k => M.restrict (E k)) := by
    rw [← Measure.restrict_iUnion hdis (fun k => (hA k).prod MeasurableSet.univ),
      hpart, Measure.restrict_univ]
  change M.map F = _
  have hF : Measurable F := measurable_splice_reversed n hX
  rw [hsum, Measure.map_sum hF.aemeasurable]
  congr 1
  funext k
  let G (q : Increments × ℤ × Increments) := spliceIncrements k.1 q.1 q.2.1 q.2.2
  let C := cutPrefix k.1
  let R := (conditionedPathLaw ν (k.1 + 1)).toMeasure
  let V := (tailStepLaw ν B).toMeasure
  let τ (q : CouplingSpace) := (C (reversePrefix k.1 q.1), X q.2.1, q.2.2)
  have hmG : Measurable G := measurable_spliceIncrements k.1
  have hmτ : Measurable τ :=
    (((measurable_cutPrefix k.1).comp (measurable_reversePrefix k.1)).comp measurable_fst).prodMk
      ((hX.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  have hae : F =ᵐ[M.restrict (E k)] G ∘ τ := by
    filter_upwards [ae_restrict_mem ((hA k).prod MeasurableSet.univ)] with q hq
    have hq' : I n q.1 = k.1 := hq.1
    simp only [F, G, τ, C, Function.comp_apply, hq', splice_cutPrefix]
  have hmap : (M.restrict (E k)).map τ =
      ENNReal.ofReal (P.real (A k)) • (R.map C).prod (V.prod P) := by
    change ((P.prod (U.prod P)).restrict (A k ×ˢ univ)).map
      (Prod.map (C ∘ reversePrefix k.1) (Prod.map X id)) = _
    rw [← Measure.restrict_prod_eq_prod_univ, ← Measure.map_prod_map _ _
      ((measurable_cutPrefix k.1).comp (measurable_reversePrefix k.1))
      (hX.prodMap measurable_id), ← Measure.map_prod_map _ _ hX measurable_id,
      Measure.map_id, hXlaw, map_reversed_ladder_prefix hν (Nat.le_of_lt_succ k.2),
      Measure.prod_smul_left]
  rw [Measure.map_congr hae, ← Measure.map_map hmG hmτ, hmap,
    Measure.map_smul _ hmG.aemeasurable]
  congr 1
  have hC : Measurable C := measurable_cutPrefix k.1
  have hprod : (R.map C).prod (V.prod P) = (R.prod (V.prod P)).map (Prod.map C id) := by
    rw [← Measure.map_prod_map _ _ hC measurable_id, Measure.map_id]
  rw [hprod, Measure.map_map hmG (hC.prodMap measurable_id)]
  congr 1
  funext q
  exact splice_cutPrefix _ _ _ _

private theorem splice_close_to_descent {T : ℝ≥0} {n K : ℕ} (hT : 2 ≤ (T : ℝ))
    (hKT : (T : ℝ) ≤ K) (hn : 0 < n) {B r e : ℝ}
    (hB : 0 < B) (he : 0 < e) (he' : e ≤ 1 / 12)
    (hr : 1 ≤ r) (hrK : r + 1 ≤ (K : ℝ)) (hsmall : 1 / (n : ℝ) < e)
    (α β : Increments) (x : ℤ)
    (hk : (I n α : ℝ) / n < e) (hx : |(x : ℝ) / B - r| < e)
    (hα : ∀ j ≤ n, |(W α j : ℝ) / B + (j : ℝ) / n| ≤ e)
    (hβ : ∀ j ≤ K * n, |(W β j : ℝ) / B + (j : ℝ) / n| ≤ e) :
    dist (observe T n B (W (spliceIncrements (I n α) (reversePrefix (I n α) α) x β)))
      ((descent false r).restrict T, r) ≤ 9 * e := by
  let k := I n α
  let p := k + 1
  let w := W (spliceIncrements k (reversePrefix k α) x β)
  have hn' := Nat.cast_pos (α := ℝ).mpr hn
  have hp0 : 0 < p := Nat.succ_pos _
  have hpn : (p : ℝ) / n < 2 * e := by
    dsimp [p]
    rw [Nat.cast_add, Nat.cast_one, add_div]
    exact (add_lt_add hk hsmall).trans_eq (by ring)
  have hk' : k ≤ n := (lastWeakLadder_mem n α).1
  have hpre (j : ℕ) (hj : j < p) : 0 ≤ w j ∧ |(w j : ℝ) / B| ≤ 3 * e := by
    have hj' : j ≤ k := Nat.le_of_lt_succ hj
    have hjW : w j = W α k - W α (k - j) := by
      exact (walkPath_splice_before k j _ _ _ hj').trans (walkPath_reversePrefix α hj')
    constructor
    · rw [hjW, sub_nonneg]
      exact (lastWeakLadder_mem n α).2.2.1 _ (Nat.sub_le _ _)
    · rw [hjW, Int.cast_sub, sub_div]
      have h₁ := abs_le.mp (hα k hk')
      have h₂ := abs_le.mp (hα (k - j) ((Nat.sub_le _ _).trans hk'))
      have h₃ : ((k - j : ℕ) : ℝ) / n ≤ (k : ℝ) / n :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hn'.le
      have h₄ : 0 ≤ ((k - j : ℕ) : ℝ) / n := by positivity
      apply abs_le.mpr
      constructor <;> linarith
  have hpost (j : ℕ) (hj : p ≤ j) (hjK : j ≤ K * n) :
      |(w j : ℝ) / B - (r - (j : ℝ) / n)| ≤ 6 * e := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    change |(W (spliceIncrements k (reversePrefix k α) x β) (k + 1 + i) : ℝ) / B -
      (r - ((p + i : ℕ) : ℝ) / n)| ≤ _
    have hw' : W (spliceIncrements k (reversePrefix k α) x β) (k + 1 + i) =
        W (reversePrefix k α) k + x + W β i := walkPath_splice_after k i _ _ _
    rw [hw', Int.cast_add, Int.cast_add, add_div, add_div,
      Nat.cast_add, add_div]
    have h₁ := (abs_le.mp (hα k hk')).2
    have hkw : W (reversePrefix k α) k = W α k := by
      have h := walkPath_reversePrefix α (show k ≤ k from le_rfl)
      simpa only [Nat.sub_self, walkPath_zero, sub_zero] using h
    rw [hkw]
    have h₂ := abs_le.mp (hβ i (by omega))
    have h₃ := abs_lt.mp hx
    have h₄ : 0 ≤ (p : ℝ) / n := by positivity
    have h₅ : 0 ≤ (k : ℝ) / n := by positivity
    have h₆ : 0 ≤ (W α k : ℝ) / B := div_nonneg
      (by
        have h := (lastWeakLadder_mem n α).2.2.1 0 (Nat.zero_le k)
        rw [walkPath_zero] at h
        exact_mod_cast h) hB.le
    apply abs_le.mpr
    constructor <;> linarith [h₂.1, h₂.2, h₃.1, h₃.2]
  have hP := dist_path_of_prefix_and_descent hn hp0
    (show 1 + (p : ℝ) / n < (T : ℝ) by linarith) (walkPath_zero _) B r (6 * e)
    (by positivity) (fun j hj => (hpre j hj).2.trans (by linarith))
    (fun j hj h => hpost j hj (by
      have hh := h.trans (mul_le_mul_of_nonneg_left hKT hn'.le)
      rw [mul_comm] at hh
      exact_mod_cast hh))
  have hL := lifetime_of_prefix_and_descent hn hp0 hB (show 0 ≤ 6 * e by positivity)
    (show (p : ℝ) / n ≤ r by linarith)
    (show r + 6 * e + 1 / (n : ℝ) ≤ (K : ℝ) by linarith)
    (fun j hj => (hpre j hj).1) hpost
  change dist (observe T n B w) _ ≤ _
  rw [observe, Prod.dist_eq, max_le_iff, Real.dist_eq]
  constructor <;> linarith

theorem measure_error_comp {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {M : Measure Ω} {P : Measure E} {f : Ω → E} (hf : MeasurePreserving f M P)
    {g : ℕ → E → ℝ} {h : E → ℝ} (hg : ∀ n, Measurable (g n)) (hh : Measurable h)
    (ht : TendstoInMeasure P g atTop h) (e : ℝ) (he : 0 < e) :
    Tendsto (fun n => M {ω | e ≤ dist (g n (f ω)) (h (f ω))}) atTop (𝓝 0) := by
  apply ((tendstoInMeasure_iff_dist.mp ht) e he).congr
  intro n
  rw [← hf.map_eq, Measure.map_apply hf.measurable
    (measurableSet_le measurable_const ((hg n).dist hh))]
  rfl

theorem ladder_inMeasure (hν : HX ν L) :
    TendstoInMeasure (walkLaw ν) (fun n ω => (I n ω : ℝ) / n) atTop (fun _ => 0) := by
  let : IsProbabilityMeasure (walkLaw ν) := by unfold walkLaw; infer_instance
  rw [tendstoInMeasure_iff_dist]
  intro e he
  apply (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mp
  refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun n => ?_)
    (proposition15_ladder_sublinear_proof hν (e / 2) (half_pos he))
  refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
  exact (half_lt_self he).trans_le (by simpa only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] using hω)

theorem measurable_descent_pair (T : ℝ≥0) :
    Measurable (fun r : ℝ => ((descent false r).restrict T, r)) := by
  have hEq : (fun r : ℝ => ((descent false r).restrict T, r)) =
      (fun r : ℝ => (shiftedParetoPath (T : ℝ) 1 r, r / 1)) := by
    funext r
    congr 1
    · ext t
      rw [descent_eval, shiftedParetoPath_apply]
      split_ifs <;> simp
    · simp
  rw [hEq]
  exact measurable_jointShiftedParetoPath _ _

private theorem coupled_limit (hν : HX ν L) (ha : IsNorming ν a)
    (T : ℝ≥0) (hT : 2 ≤ (T : ℝ))
    {X : ℕ → ℝ → ℤ} {J : ℝ → ℝ}
    (hX : ∀ n, Measurable (X n)) (hJ : Measurable J)
    (hJL : BGW.Probability.RealCoupling.unitProbability.map J = JLaw)
    (hXJ : ∀ᵐ u ∂BGW.Probability.RealCoupling.unitProbability, 1 ≤ J u ∧
      Tendsto (fun n => (X n u : ℝ) / |b ν a n|) atTop (𝓝 (J u))) :
    Weakly (fun n => (couplingMeasure ν).map (fun q : CouplingSpace =>
      observe T n |b ν a n| (W (spliceIncrements (I n q.1)
        (reversePrefix (I n q.1) q.1) (X n q.2.1) q.2.2))))
      (JLaw.map (fun r => ((descent false r).restrict T, r))) := by
  let P := walkLaw ν
  let U := BGW.Probability.RealCoupling.unitProbability
  let M := couplingMeasure ν
  let : IsProbabilityMeasure P := by unfold P walkLaw; infer_instance
  let : IsProbabilityMeasure U := inferInstance
  let : IsProbabilityMeasure JLaw := isProbabilityMeasure_paretoMeasure one_pos one_pos
  let : IsProbabilityMeasure M := by
    change IsProbabilityMeasure (P.prod (U.prod P))
    infer_instance
  let f (n : ℕ) (q : CouplingSpace) := observe T n |b ν a n|
    (W (spliceIncrements (I n q.1) (reversePrefix (I n q.1) q.1) (X n q.2.1) q.2.2))
  let G (r : ℝ) := ((descent false r).restrict T, r)
  let g (q : CouplingSpace) := G (J q.2.1)
  have hmf (n : ℕ) : Measurable (f n) := (measurable_observe _ _ _).comp
    (measurable_walkPath_fun.comp (measurable_splice_reversed n (hX n)))
  have hG : Measurable G := measurable_descent_pair T
  have hfst : MeasurePreserving Prod.fst M P := measurePreserving_fst
  have hmid : MeasurePreserving (fun q : CouplingSpace => q.2.1) M U :=
    (measurePreserving_fst (μ := U) (ν := P)).comp (measurePreserving_snd (μ := P))
  have hsnd : MeasurePreserving (fun q : CouplingSpace => q.2.2) M P :=
    (measurePreserving_snd (μ := U) (ν := P)).comp (measurePreserving_snd (μ := P))
  have hmg : Measurable g := hG.comp (hJ.comp hmid.measurable)
  have hmap : M.map g = JLaw.map G := by
    change M.map (G ∘ J ∘ fun q : CouplingSpace => q.2.1) = _
    rw [← Measure.map_map hG (hJ.comp hmid.measurable), ← Measure.map_map hJ hmid.measurable,
      hmid.map_eq, hJL]
  have hconv : TendstoInMeasure M f atTop g := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    let e := min (ε / 10) (1 / 12)
    have he : 0 < e := lt_min (by positivity) (by positivity)
    have he' : e ≤ 1 / 12 := min_le_right _ _
    have hεe : 9 * e < ε := by linarith [min_le_left (ε / 10) (1 / 12 : ℝ)]
    rw [tendsto_order]
    refine ⟨fun l hl => Eventually.of_forall fun _ => hl.trans_le bot_le, fun η hη => ?_⟩
    have hη5 : 0 < η / 5 := ENNReal.div_pos hη.ne' (by norm_num)
    obtain ⟨K, hK⟩ := exists_nat_gt (max (T : ℝ) ((η / 5).toReal)⁻¹ + 2)
    have hKT : (T : ℝ) ≤ K := by linarith [le_max_left (T : ℝ) ((η / 5).toReal)⁻¹]
    have hK2 : 1 ≤ (K : ℝ) - 1 := by linarith
    have hqTail : M {q : CouplingSpace | (K : ℝ) - 1 < J q.2.1} < η / 5 := by
      have hp : (M.map (J ∘ fun q : CouplingSpace => q.2.1)) = JLaw := by
        rw [← Measure.map_map hJ hmid.measurable, hmid.map_eq, hJL]
      have hset : M {q : CouplingSpace | (K : ℝ) - 1 < J q.2.1} =
          JLaw (Ioi ((K : ℝ) - 1)) := by
        rw [← hp, Measure.map_apply (hJ.comp hmid.measurable) measurableSet_Ioi]
        rfl
      rw [hset]
      by_cases hη' : η = ⊤
      · rw [hη', ENNReal.top_div_of_ne_top (by norm_num)]
        exact measure_lt_top _ _
      · have htpos : 0 < (η / 5).toReal := ENNReal.toReal_pos
          hη5.ne' (ENNReal.div_ne_top hη' (by norm_num))
        have hr : (JLaw.real (Ici ((K : ℝ) - 1))) = 1 / ((K : ℝ) - 1) := by
          simpa using paretoJumpLaw_real_Ici one_pos one_pos hK2
        refine (measure_mono Ioi_subset_Ici_self).trans_lt ?_
        apply (ENNReal.toReal_lt_toReal (measure_ne_top _ _)
          (ENNReal.div_ne_top hη' (by norm_num))).mp
        rw [← measureReal_def, hr]
        apply (div_lt_iff₀ (by linarith : 0 < (K : ℝ) - 1)).mpr
        have hR : ((η / 5).toReal)⁻¹ < (K : ℝ) - 1 := by
          linarith [le_max_right (T : ℝ) ((η / 5).toReal)⁻¹]
        have hs := mul_lt_mul_of_pos_left hR htpos
        rwa [mul_inv_cancel₀ htpos.ne'] at hs
    have hqLow : M {q : CouplingSpace | J q.2.1 < 1} = 0 := by
      have hae := hmid.quasiMeasurePreserving.ae hXJ
      simpa only [not_not] using ae_iff.mp (hae.mono fun _ h => not_lt_of_ge h.1)
    let d (K n : ℕ) (ω : Increments) :=
      a n / |b ν a n| * centeredRadius (ν := ν) (a := a) K n ω
    have hmd (K n : ℕ) : Measurable (d K n) :=
      (measurable_centeredRadius K n).const_mul _
    have hα := measure_error_comp hfst (hmd 1) measurable_const
      (centeredRadius_scaled_inProbability hν ha 1) e he
    have hβ := measure_error_comp hsnd (hmd K) measurable_const
      (centeredRadius_scaled_inProbability hν ha K) e he
    have hk := measure_error_comp hfst
      (fun n => (((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
        (measurable_lastWeakLadder n)).div_const _)) measurable_const
        (ladder_inMeasure hν) e he
    have hjm (n : ℕ) : Measurable (fun u => (X n u : ℝ) / |b ν a n|) :=
      ((measurable_of_countable (fun x : ℤ => (x : ℝ))).comp (hX n)).div_const _
    have hJp := tendstoInMeasure_of_tendsto_ae (fun n => (hjm n).aestronglyMeasurable)
      (hXJ.mono fun _ h => h.2)
    have hj := measure_error_comp hmid hjm hJ hJp e he
    have hB := absCenter_atTop hν ha
    filter_upwards [hα.eventually_lt_const hη5, hβ.eventually_lt_const hη5,
      hk.eventually_lt_const hη5, hj.eventually_lt_const hη5,
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const he,
      hB.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ),
      uniform_drift_bound hν ha 1, uniform_drift_bound hν ha K]
      with n hαn hβn hkn hjn hsmall hBn hn hdn₁ hdnK
    let A := {q : CouplingSpace | e ≤ dist (d 1 n q.1) 0}
    let C := {q : CouplingSpace | e ≤ dist (d K n q.2.2) 0}
    let D := {q : CouplingSpace | e ≤ dist ((I n q.1 : ℝ) / n) 0}
    let E := {q : CouplingSpace | e ≤ dist ((X n q.2.1 : ℝ) / |b ν a n|) (J q.2.1)}
    let F := {q : CouplingSpace | (K : ℝ) - 1 < J q.2.1}
    let Z := {q : CouplingSpace | J q.2.1 < 1}
    have hsub : {q | ε ≤ dist (f n q) (g q)} ⊆ A ∪ (C ∪ (D ∪ (E ∪ (F ∪ Z)))) := by
      intro q hq
      by_contra! hbad
      simp only [A, C, D, E, F, Z, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le,
        not_lt, Real.dist_eq, sub_zero] at hbad
      have hp := splice_close_to_descent hT hKT hn hBn he he' hbad.2.2.2.2.2
        (by linarith [hbad.2.2.2.2.1]) hsmall q.1 q.2.2 (X n q.2.1)
        ((le_abs_self _).trans_lt hbad.2.2.1) hbad.2.2.2.1
        (fun j hj => (hdn₁ q.1 j (by simpa using hj)).trans
          ((le_abs_self _).trans hbad.1.le))
        (fun j hj => (hdnK q.2.2 j hj).trans ((le_abs_self _).trans hbad.2.1.le))
      exact (not_lt_of_ge hq) (hp.trans_lt hεe)
    calc
      M {q | ε ≤ dist (f n q) (g q)} ≤
          M A + (M C + (M D + (M E + (M F + M Z)))) :=
        (measure_mono hsub).trans
          ((measure_union_le _ _).trans (add_le_add_right
            ((measure_union_le _ _).trans (add_le_add_right
              ((measure_union_le _ _).trans (add_le_add_right
                ((measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)) _)) _)) _))
      _ < η := by
        rw [show M Z = 0 from hqLow, add_zero]
        have hlt : M A + (M C + (M D + (M E + M F))) <
            η / 5 + (η / 5 + (η / 5 + (η / 5 + η / 5))) := by
          gcongr
          exact hkn
        refine hlt.trans_le (le_of_eq ?_)
        calc
          _ = 5 * (η / 5) := by ring
          _ = η := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  have hw := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (hconv.tendstoInDistribution (fun n => (hmf n).aemeasurable)).tendsto
  intro φ
  rw [← hmap]
  exact hw φ

end Theorem30

open Theorem30

/-- Theorem 30 (`thm:RW-tail`). -/
theorem theorem30_meander_path_lifetime_proof (hν : HX ν L) (ha : IsNorming ν a) :
    JointTailLimit (meanderLaw ν)
      (fun n ω => walkPathD n |b ν a n| (W ω))
      (fun n ω => ((ζ ω).toNat : ℝ) / n) false := by
  intro m
  let T : ℝ≥0 := (m : ℝ≥0) + 2
  have hT : 2 ≤ (T : ℝ) := by
    dsimp [T]
    push_cast
    exact le_add_of_nonneg_left (Nat.cast_nonneg m)
  let B (n : ℕ) := |b ν a n|
  let F (n : ℕ) := observe T n (B n)
  let G (r : ℝ) := ((descent false r).restrict T, r)
  let P (n : ℕ) := (conditionedPathLaw ν n).map W
  let Q (n : ℕ) := (cauchyThreeBlockLaw ν a n).map W
  let R : ProbabilityMeasure (D (T : ℝ) ℝ × ℝ) :=
    (paretoJumpLaw one_pos one_pos).map G
  have hF (n : ℕ) : Measurable (F n) := measurable_observe _ _ _
  have hTV : Tendsto (fun n => tvDist (P n).toMeasure (Q n).toMeasure) atTop (𝓝 0) :=
    theorem27_meander_tv_proof hν ha
  have hB : Tendsto B atTop atTop :=
    absCenter_atTop hν ha
  obtain ⟨X, J, hX, hJ, hXlaw, hJlaw, hXJ⟩ := tailJump_coupling hν hB
  have hQ : Weakly (fun n => (Q n).toMeasure.map (F n)) R.toMeasure := by
    intro φ
    apply (coupled_limit hν ha T hT hX hJ hJlaw hXJ φ).congr'
    filter_upwards [hXlaw] with n hn
    have hm : Measurable (fun q : CouplingSpace =>
        spliceIncrements (I n q.1) (reversePrefix (I n q.1) q.1) (X n q.2.1) q.2.2) :=
      measurable_splice_reversed n (hX n)
    have hmap := map_reversed_splice hν n (B n) (hX n) hn
    have hrow :
        (couplingMeasure ν).map (fun q : CouplingSpace =>
          spliceIncrements (I n q.1) (reversePrefix (I n q.1) q.1) (X n q.2.1) q.2.2) =
          threeBlockLaw ν a n := by
      change _ = (cauchyThreeBlockLaw ν a n).toMeasure
      erw [hmap]
      rw [cauchyThreeBlockLaw_toMeasure]
      congr 1
      funext k
      rw [oneBigJumpAtLaw_toMeasure, Nat.cast_one, mul_one, iidStepLaw_toMeasure]
      rfl
    have hrow' :
        (couplingMeasure ν).map (fun q : CouplingSpace =>
          F n (W (spliceIncrements (I n q.1) (reversePrefix (I n q.1) q.1)
            (X n q.2.1) q.2.2))) = (Q n).toMeasure.map (F n) := by
      change _ = ((threeBlockLaw ν a n).map W).map (F n)
      rw [Measure.map_map (hF n) measurable_walkPath_fun, ← hrow,
        Measure.map_map ((hF n).comp measurable_walkPath_fun) hm]
      rfl
    exact congrArg (fun M => ∫ x, φ x ∂M) hrow'
  have hP := weakly_transfer_tv P Q F hF R hTV hQ
  change Weakly
    (fun n => (meanderLaw ν n).map (fun ω =>
      ((walkPathD n |b ν a n| (W ω)).restrict T, ((ζ ω).toNat : ℝ) / n)))
    (JLaw.map G)
  intro φ
  apply (hP φ).congr
  intro n
  have hp : (P n).toMeasure.map (F n) =
      (meanderLaw ν n).map (fun ω =>
        ((walkPathD n |b ν a n| (W ω)).restrict T, ((ζ ω).toNat : ℝ) / n)) := by
    change ((meanderLaw ν n).map W).map (F n) = _
    rw [Measure.map_map (hF n) measurable_walkPath_fun]
    rfl
  exact congrArg (fun M => ∫ x, φ x ∂M) hp

end CriticalCauchyCondensation

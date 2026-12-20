module

public import CriticalCauchyCondensation.Defs
import CriticalCauchyCondensation.Proofs.Theorem4.Height
import CriticalCauchyCondensation.Proofs.Theorem4.Geometry
import CriticalCauchyCondensation.Proofs.Theorem30
import CriticalCauchyCondensation.Proofs.Theorem21
import all BGW.Looptrees.TailTreeMaximum
import all BGW.StableTrees.IndexOne.LadderTimesAuxCenter
import BGW.MetricMeasure.WeakPerturbation
import BGW.Probability.TotalVariation.Discrete

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccTheorem4ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTheorem4GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTheorem4MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

open Theorem30

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Theorem4

private def unwalk (w : ℕ → ℤ) : Increments := fun j => w (j + 1) - w j

private theorem measurable_unwalk : Measurable unwalk :=
  measurable_pi_iff.mpr fun j => (measurable_pi_apply (j + 1)).sub (measurable_pi_apply j)

private theorem unwalk_walk : ∀ ω : Increments, unwalk (W ω) = ω := by
  intro ω
  ext j
  simp [unwalk, walkPath_succ]

private theorem raw_tv (hν : HX ν L) (ha : IsNorming ν a) :
    Tendsto (fun n => tvDist (meanderLaw ν n) (threeBlockLaw ν a n)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun n => ?_)
    (theorem27_meander_tv_proof hν ha)
  let P := (conditionedPathLaw ν n).map W
  let Q := (cauchyThreeBlockLaw ν a n).map W
  have h := BGW.Probability.TotalVariation.tvDist_map_le P.toMeasure Q.toMeasure unwalk measurable_unwalk
  have he (M : Measure Increments) : (M.map W).map unwalk = M := by
    rw [Measure.map_map measurable_unwalk measurable_walkPath_fun,
      show unwalk ∘ W = id from funext unwalk_walk, Measure.map_id]
  simpa only [P, Q, ProbabilityMeasure.toMeasure_map, he, meanderLaw, νn] using h

private theorem decoded_law (hμ : Hμ μ L) (n : ℕ) :
    (meanderLaw (stepLaw μ) n).map firstPassagePlaneTree = treeAtLeast μ n := by
  have hm : LocallyFinite.offspringMean μ.toMeasure ≤ 1 := by
    rw [LocallyFinite.offspringMean_toMeasure, hμ.critical]
  exact congrArg ProbabilityMeasure.toMeasure
    (map_firstPassagePlaneTree_conditionedPathLaw μ hm (offspring_ne_one hμ) n)

private theorem coupled_height (hμ : Hμ μ L) (ha : IsNorming (stepLaw μ) a)
    {σ : ℕ → CouplingSpace → Increments} (hσ : ∀ n, Measurable (σ n))
    (hlaw : ∀ᶠ n in atTop, (couplingMeasure (stepLaw μ)).map (σ n) =
      threeBlockLaw (stepLaw μ) a n)
    {e : ℝ} (he : 0 < e) :
    Tendsto (fun n => (couplingMeasure (stepLaw μ)).real {q |
      e * |b (stepLaw μ) a n| < ((firstPassagePlaneTree (σ n q)).treeHeight : ℝ)})
      atTop (𝓝 0) := by
  have hlim := (height_small hμ ha he).add (raw_tv (stepHyp hμ) ha)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (by simpa only [add_zero] using hlim)
  filter_upwards [hlaw] with n hn
  let A : Set PlaneTree := {t | e * |b (stepLaw μ) a n| < (t.treeHeight : ℝ)}
  have hA : MeasurableSet A := (to_countable _).measurableSet
  let P := conditionedPathLaw (stepLaw μ) n
  let Q := cauchyThreeBlockLaw (stepLaw μ) a n
  have h := Theorem21.measureReal_le_add_tvDist Q.toMeasure P.toMeasure
    (firstPassagePlaneTree ⁻¹' A) (hA.preimage measurable_firstPassagePlaneTree)
  rw [tvDist_comm] at h
  have h₁ : (couplingMeasure (stepLaw μ)).real
      {q | e * |b (stepLaw μ) a n| < ((firstPassagePlaneTree (σ n q)).treeHeight : ℝ)} =
      Q.toMeasure.real (firstPassagePlaneTree ⁻¹' A) := by
    rw [Measure.real, Measure.real, ← show (couplingMeasure (stepLaw μ)).map (σ n) =
      Q.toMeasure from hn, Measure.map_apply (hσ n) (hA.preimage measurable_firstPassagePlaneTree)]
    rfl
  have h₂ : (treeAtLeast μ n).real A = P.toMeasure.real (firstPassagePlaneTree ⁻¹' A) := by
    rw [← decoded_law hμ n, Measure.real, Measure.real,
      Measure.map_apply measurable_firstPassagePlaneTree hA]
    rfl
  rw [h₁, h₂]
  exact h

private theorem circle_coupling (hμ : Hμ μ L) (ha : IsNorming (stepLaw μ) a)
    {X : ℕ → ℝ → ℤ} {J : ℝ → ℝ}
    (hX : ∀ n, Measurable (X n)) (hJ : Measurable J)
    (hJL : BGW.Probability.RealCoupling.unitProbability.map J = JLaw)
    (hXJ : ∀ᵐ u ∂BGW.Probability.RealCoupling.unitProbability, 1 ≤ J u ∧
      Tendsto (fun n => (X n u : ℝ) / |b (stepLaw μ) a n|) atTop (𝓝 (J u)))
    (hXlaw : ∀ᶠ n in atTop, BGW.Probability.RealCoupling.unitProbability.map (X n) =
      (tailStepLaw (stepLaw μ) |b (stepLaw μ) a n|).toMeasure) :
    Weakly (fun n => (threeBlockLaw (stepLaw μ) a n).map
      (scaledLoop (1 / |b (stepLaw μ) a n|) ∘ firstPassagePlaneTree)) (JLaw.map circleGH) := by
  let : BorelSpace GHSpace := ⟨rfl⟩
  let ν := stepLaw μ
  let hν := stepHyp hμ
  let B n := |b ν a n|
  let P := walkLaw ν
  let U := BGW.Probability.RealCoupling.unitProbability
  let M := couplingMeasure ν
  let : IsProbabilityMeasure P := by unfold P walkLaw; infer_instance
  let : IsProbabilityMeasure U := inferInstance
  let : IsProbabilityMeasure M := by
    change IsProbabilityMeasure (P.prod (U.prod P))
    infer_instance
  let : IsProbabilityMeasure JLaw := isProbabilityMeasure_paretoMeasure one_pos one_pos
  let σ n (q : CouplingSpace) := reversedSplice n q.1 q.2.2 (X n q.2.1)
  let F n (q : CouplingSpace) := scaledLoop (1 / B n) (firstPassagePlaneTree (σ n q))
  let G (q : CouplingSpace) := circleGH (J q.2.1)
  have hσ (n : ℕ) : Measurable (σ n) := measurable_splice_reversed n (hX n)
  have hF (n : ℕ) : Measurable (F n) := (measurable_of_countable (scaledLoop (1 / B n))).comp
    (measurable_firstPassagePlaneTree.comp (hσ n))
  have hfst : MeasurePreserving Prod.fst M P := measurePreserving_fst
  have hmid : MeasurePreserving (fun q : CouplingSpace => q.2.1) M U :=
    (measurePreserving_fst (μ := U) (ν := P)).comp (measurePreserving_snd (μ := P))
  have hsnd : MeasurePreserving (fun q : CouplingSpace => q.2.2) M P :=
    (measurePreserving_snd (μ := U) (ν := P)).comp (measurePreserving_snd (μ := P))
  have hG : Measurable G := measurable_circleGH.comp (hJ.comp hmid.measurable)
  have hJmap : M.map (J ∘ fun q : CouplingSpace => q.2.1) = JLaw := by
    rw [← Measure.map_map hJ hmid.measurable, hmid.map_eq, hJL]
  have hGmap : M.map G = JLaw.map circleGH := by
    rw [← hJmap, Measure.map_map measurable_circleGH (hJ.comp hmid.measurable)]
    rfl
  have hσlaw : ∀ᶠ n in atTop, M.map (σ n) = threeBlockLaw ν a n := by
    filter_upwards [hXlaw] with n hn
    have hmap := map_reversed_splice hν n (B n) (hX n) hn
    change _ = (cauchyThreeBlockLaw ν a n).toMeasure
    rw [show M.map (σ n) = _ from hmap, cauchyThreeBlockLaw_toMeasure]
    congr 1
    funext k
    rw [oneBigJumpAtLaw_toMeasure, Nat.cast_one, mul_one, iidStepLaw_toMeasure]
    rfl
  have hB : Tendsto B atTop atTop :=
    LadderTimesAux.absCenter_atTop (CauchyFunctionalLimit.indexOneStepLaw hν) hν.centered ha
  have happ : ∀ ε > 0, Tendsto (fun n => M.real {q | ε < dist (F n q) (G q)}) atTop (𝓝 0) := by
    intro ε hε
    let e := min (ε / 13) (1 / 12)
    have he : 0 < e := lt_min (by positivity) (by positivity)
    have he' : e ≤ 1 / 12 := min_le_right _ _
    have hεe : 12 * e < ε := by linarith [min_le_left (ε / 13) (1 / 12 : ℝ)]
    rw [tendsto_order]
    refine ⟨fun l hl => Eventually.of_forall fun _ => hl.trans_le measureReal_nonneg, fun η hη => ?_⟩
    obtain ⟨K, hK⟩ := exists_nat_gt (max (6 / η) 1 + 1)
    have hK2 : 1 ≤ (K : ℝ) - 1 := by linarith [le_max_right (6 / η) (1 : ℝ)]
    let E := {q : CouplingSpace | (K : ℝ) - 1 < J q.2.1}
    have hE : M.real E < η / 6 := by
      have heq : M.real E = JLaw.real (Ioi ((K : ℝ) - 1)) := by
        rw [← hJmap, Measure.real, Measure.real, Measure.map_apply
          (hJ.comp hmid.measurable) measurableSet_Ioi]
        rfl
      rw [heq]
      have h := measureReal_mono (μ := JLaw) (Ioi_subset_Ici_self (a := (K : ℝ) - 1))
        (measure_ne_top _ _)
      rw [show JLaw.real (Ici ((K : ℝ) - 1)) = 1 / ((K : ℝ) - 1) by
        simpa using paretoJumpLaw_real_Ici one_pos one_pos hK2] at h
      refine h.trans_lt ((div_lt_iff₀ (show 0 < (K : ℝ) - 1 by linarith)).mpr ?_)
      have hh : 6 / η < (K : ℝ) - 1 := by linarith [le_max_left (6 / η) (1 : ℝ)]
      have := (div_lt_iff₀ hη).mp hh
      nlinarith
    let d (K n : ℕ) (ω : Increments) :=
      a n / B n * centeredRadius (ν := ν) (a := a) K n ω
    have hmd (K n : ℕ) : Measurable (d K n) :=
      (measurable_centeredRadius K n).const_mul _
    have hα := measure_error_comp hfst (hmd 1) measurable_const
      (centeredRadius_scaled_inProbability hν ha 1) e he
    have hβ := measure_error_comp hsnd (hmd K) measurable_const
      (centeredRadius_scaled_inProbability hν ha K) e he
    have hk := measure_error_comp hfst
      (fun n => ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
        (measurable_lastWeakLadder n)).div_const _) measurable_const
        (ladder_inMeasure hν) e he
    have hjm (n : ℕ) : Measurable (fun u => (X n u : ℝ) / B n) :=
      ((measurable_of_countable (fun x : ℤ => (x : ℝ))).comp (hX n)).div_const _
    have hJp := tendstoInMeasure_of_tendsto_ae (fun n => (hjm n).aestronglyMeasurable)
      (hXJ.mono fun _ h => h.2)
    have hj := measure_error_comp hmid hjm hJ hJp e he
    have real_limit (A : ℕ → Set CouplingSpace)
        (h : Tendsto (fun n => M (A n)) atTop (𝓝 0)) :
        Tendsto (fun n => M.real (A n)) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mpr h
    have hskip := ae_all_neg_one_le_iid_stepLaw μ
    have hgood : ∀ᵐ q ∂M, 1 ≤ J q.2.1 ∧ (∀ j, -1 ≤ q.1 j) ∧ (∀ j, -1 ≤ q.2.2 j) := by
      filter_upwards [hmid.quasiMeasurePreserving.ae hXJ,
        hfst.quasiMeasurePreserving.ae hskip, hsnd.quasiMeasurePreserving.ae hskip]
        with q hq hq₁ hq₂
      exact ⟨hq.1, hq₁, hq₂⟩
    have hmesh := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hB
    filter_upwards [(real_limit _ hα).eventually_lt_const (show 0 < η / 6 by positivity),
      (real_limit _ hβ).eventually_lt_const (show 0 < η / 6 by positivity),
      (real_limit _ hk).eventually_lt_const (show 0 < η / 6 by positivity),
      (real_limit _ hj).eventually_lt_const (show 0 < η / 6 by positivity),
      (coupled_height hμ ha hσ hσlaw he).eventually_lt_const (show 0 < η / 6 by positivity),
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const he,
      hmesh.eventually_lt_const he, hB.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ),
      uniform_drift_bound hν ha 1, uniform_drift_bound hν ha K]
      with n hαn hβn hkn hjn hhn hsmall hmn hBn hn hdn₁ hdnK
    let A := {q : CouplingSpace | e ≤ dist (d 1 n q.1) 0}
    let C := {q : CouplingSpace | e ≤ dist (d K n q.2.2) 0}
    let D := {q : CouplingSpace | e ≤ dist ((I n q.1 : ℝ) / n) 0}
    let V := {q : CouplingSpace | e ≤ dist ((X n q.2.1 : ℝ) / B n) (J q.2.1)}
    let H := {q : CouplingSpace | e * B n < ((firstPassagePlaneTree (σ n q)).treeHeight : ℝ)}
    have hsub : {q | ε < dist (F n q) (G q)} ≤ᵐ[M] A ∪ (C ∪ (D ∪ (V ∪ (H ∪ E)))) := by
      filter_upwards [hgood] with q hq hdist
      by_contra! hbad
      simp only [A, C, D, V, H, E, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le,
        not_lt, Real.dist_eq, sub_zero] at hbad
      obtain ⟨hαq, hβq, hkq, hjq, hhq, hEq⟩ := hbad
      have hxpos : 0 < (X n q.2.1 : ℝ) := by
        rw [← zero_mul (B n), ← lt_div_iff₀ hBn]
        linarith [(abs_lt.mp hjq).1, hq.1]
      have hsq (j : ℕ) : -1 ≤ σ n q j := by
        simp only [σ, reversedSplice, spliceIncrements]
        split_ifs
        · exact hq.2.1 _
        · have hx' : (0 : ℤ) < X n q.2.1 := by exact_mod_cast hxpos
          omega
        · exact hq.2.2 _
      have hp := splice_dist_circle hn hBn he he' hq.1 (by linarith) hsmall hmn.le
        q.1 q.2.2 (X n q.2.1) ((le_abs_self _).trans_lt hkq) hjq
        (fun j hj => (hdn₁ q.1 j (by simpa using hj)).trans
          ((le_abs_self _).trans hαq.le))
        (fun j hj => (hdnK q.2.2 j hj).trans ((le_abs_self _).trans hβq.le)) hsq hhq
      exact (not_lt_of_ge (hp.trans hεe.le)) hdist
    calc
      _ ≤ M.real (A ∪ (C ∪ (D ∪ (V ∪ (H ∪ E))))) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
      _ ≤ M.real A + (M.real C + (M.real D + (M.real V + (M.real H + M.real E)))) :=
        (measureReal_union_le A _).trans (add_le_add le_rfl
          ((measureReal_union_le C _).trans (add_le_add le_rfl
            ((measureReal_union_le D _).trans (add_le_add le_rfl
              ((measureReal_union_le V _).trans (add_le_add le_rfl (measureReal_union_le H E))))))))
      _ < η := by
        change M.real A < _ at hαn
        change M.real C < _ at hβn
        change M.real D < _ at hkn
        change M.real V < _ at hjn
        change M.real H < _ at hhn
        linarith only [hαn, hβn, hkn, hjn, hhn, hE]
  let R : ProbabilityMeasure GHSpace := (paretoJumpLaw one_pos one_pos).map circleGH
  let M' : ProbabilityMeasure CouplingSpace := ⟨M, inferInstance⟩
  have hconst : M'.map G = R := ProbabilityMeasure.toMeasure_injective hGmap
  have hconv := BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability
    (fun _ => M') hF (fun _ => hG) happ
    (show Tendsto (fun _ : ℕ => M'.map G) atTop (𝓝 R) by rw [hconst]; exact tendsto_const_nhds)
  intro f
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv f).congr'
  filter_upwards [hσlaw] with n hn
  have heq : M.map (F n) =
      (threeBlockLaw ν a n).map (scaledLoop (1 / B n) ∘ firstPassagePlaneTree) := by
    rw [← hn, Measure.map_map
      ((measurable_of_countable (scaledLoop (1 / B n))).comp measurable_firstPassagePlaneTree) (hσ n)]
    rfl
  exact congrArg (fun M => ∫ x, f x ∂M) heq

end Theorem4

/-- Theorem 4 (`thm:loop-tail`). -/
theorem theorem4_looptree_proof (hμ : Hμ μ L) (ha : IsNorming (stepLaw μ) a) :
    Weakly (fun n => (treeAtLeast μ n).map (scaledLoop (1 / |b (stepLaw μ) a n|)))
      (JLaw.map circleGH) := by
  let : BorelSpace GHSpace := ⟨rfl⟩
  let ν := stepLaw μ
  let hν := Theorem4.stepHyp hμ
  let B n := |b ν a n|
  let P := conditionedPathLaw ν
  let Q := cauchyThreeBlockLaw ν a
  let F n := scaledLoop (1 / B n) ∘ firstPassagePlaneTree
  let R : ProbabilityMeasure GHSpace := (paretoJumpLaw one_pos one_pos).map circleGH
  have hF (n : ℕ) : Measurable (F n) :=
    (measurable_of_countable (scaledLoop (1 / B n))).comp measurable_firstPassagePlaneTree
  have hB : Tendsto B atTop atTop :=
    LadderTimesAux.absCenter_atTop (CauchyFunctionalLimit.indexOneStepLaw hν) hν.centered ha
  obtain ⟨X, J, hX, hJ, hXlaw, hJlaw, hXJ⟩ := tailJump_coupling hν hB
  have hQ : Weakly (fun n => (Q n).toMeasure.map (F n)) R.toMeasure :=
    Theorem4.circle_coupling hμ ha hX hJ hJlaw hXJ hXlaw
  have hP := weakly_transfer_tv P Q F hF R (Theorem4.raw_tv hν ha) hQ
  intro f
  apply (hP f).congr
  intro n
  have heq : (P n).toMeasure.map (F n) = (treeAtLeast μ n).map (scaledLoop (1 / B n)) := by
    rw [← Theorem4.decoded_law hμ n, Measure.map_map (measurable_of_countable (scaledLoop (1 / B n)))
      measurable_firstPassagePlaneTree]
    rfl
  exact congrArg (fun M => ∫ x, f x ∂M) heq

end CriticalCauchyCondensation

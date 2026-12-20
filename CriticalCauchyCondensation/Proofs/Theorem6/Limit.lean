module

public import CriticalCauchyCondensation.Proofs.Theorem6.Pathwise
public import CriticalCauchyCondensation.Proofs.Theorem6.WalkCoupling
import CriticalCauchyCondensation.Proofs.CauchyJumps
import CriticalCauchyCondensation.Proofs.RankedAtoms
import BGW.Skorokhod.JumpEnumeration
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import CriticalCauchyCondensation.Proofs.Theorem30
import all BGW.StableTrees.IndexOne.LadderTimesAuxCenter
import all BGW.Probability.RandomWalk.WienerHopf

@[expose] public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccTheorem6LimitListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTheorem6LimitGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTheorem6LimitMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

open Theorem30

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Theorem6

private def jumpTime (j : ℕ) (g : DLoc) : ℝ :=
  ((localJumpTimeCover j g).untopD 0 : ℝ≥0)

private theorem measurable_jumpTime (j : ℕ) : Measurable (jumpTime j) :=
  ((localJumpTimeCover_spec.1 j).untopD 0).coe_nnreal_real

private theorem ae_avoid_jumps (Q : Measure DLoc) [IsProbabilityMeasure Q] :
    ∀ᵐ r ∂JLaw, ∀ᵐ g ∂Q, ∀ j, r ≠ jumpTime j g := by
  let : IsProbabilityMeasure JLaw := isProbabilityMeasure_paretoMeasure one_pos one_pos
  let : NullSingletonClass JLaw := ⟨fun r => by
    change paretoMeasure 1 1 {r} = 0
    rw [paretoMeasure, withDensity_apply _ (measurableSet_singleton r)]
    simp⟩
  have hm : MeasurableSet {q : DLoc × ℝ | ∀ j, q.2 ≠ jumpTime j q.1} := by
    convert MeasurableSet.iInter (fun j =>
      (measurableSet_eq_fun (measurable_snd : Measurable (Prod.snd : DLoc × ℝ → ℝ))
        ((measurable_jumpTime j).comp measurable_fst)).compl) using 1
    ext q
    simp
  have hae : ∀ᵐ q ∂Q.prod JLaw, ∀ j, q.2 ≠ jumpTime j q.1 := by
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    exact ae_of_all _ fun g => ae_all_iff.mpr fun j => by
      simpa only [mem_singleton_iff] using (measure_eq_zero_iff_ae_notMem.mp (measure_singleton (jumpTime j g) :
        JLaw {jumpTime j g} = 0))
  exact Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := JLaw) (ν := Q)).quasiMeasurePreserving.ae hae)

private theorem continuousAt_of_avoid_jumps {R : ℝ≥0} (g : DLoc)
    (r : Icc (0 : ℝ) R) (hr : 0 < (r : ℝ)) (h : ∀ j, (r : ℝ) ≠ jumpTime j g) :
    ContinuousAt (g.restrict R) r := by
  have he : Function.leftLim (g.restrict R) r = g.restrict R r := by
    have hz : jumpSize (g.restrict R) r = 0 := by
      rw [jumpSize_restrict]
      unfold CriticalCauchyCondensation.pathJump
      apply sub_eq_zero.mpr
      by_contra hb
      obtain ⟨j, hj⟩ := localJumpTimeCover_spec.2 g ⟨r, r.2.1⟩ hr hb
      exact h j (by rw [jumpTime, hj]; rfl)
    exact (sub_eq_zero.mp hz).symm
  apply continuousAt_iff_continuous_left'_right'.mpr
  refine ⟨?_, (isCadlag (g.restrict R)).isRightContinuous r⟩
  change Tendsto (g.restrict R) (𝓝[<] r) (𝓝 (g.restrict R r))
  simpa only [he] using (isCadlag (g.restrict R)).tendsto_nhdsLT_leftLim r

private theorem measurable_cutPath_fixed (R : ℝ≥0) (r : Icc (0 : ℝ) R) :
    Measurable (fun f => cutPath R f r) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap _ (inferInstance : MeasurableSpace (D (R : ℝ) ℝ)) ≤ _
  rw [measurableSpace_eq_iSup_comap_eval (T := (R : ℝ)) (E := ℝ)
    (S := Set.univ) dense_univ R.coe_nonneg (by simp)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp, Function.comp_def]
  intro t _
  simp only [cutPath_apply]
  exact ((BGW.Skorokhod.measurable_eval _).sub
    (BGW.Skorokhod.measurable_eval _)).comap_le

private theorem measurable_rankVector_fixed {R : ℝ≥0} (r : Icc (0 : ℝ) R) (k : ℕ) :
    Measurable (fun g : DLoc => ((r : ℝ),
      fun i : Fin k => atomRank (jumpAtoms ⟨r, r.2.1⟩ g) i.val)) := by
  apply measurable_const.prodMk
  apply measurable_pi_iff.mpr
  intro i
  simp_rw [← jumpRank_cutPath_eq_atomRank R _ r]
  exact (lipschitz_jumpRank i.val).continuous.measurable.comp
    ((measurable_cutPath_fixed R r).comp (DLoc.measurable_restrict R))

private theorem ae_skipFree (hν : HX ν L) :
    ∀ᵐ ω ∂walkLaw ν, ∀ j, -1 ≤ ω j := by
  apply ae_all_iff.mpr
  intro j
  have hmap : (walkLaw ν).map (fun ω => ω j) = ν := Measure.infinitePi_map_eval _ _
  apply ae_of_ae_map (measurable_pi_apply j).aemeasurable
  rw [hmap]
  simpa only [mem_Iio, not_lt] using measure_eq_zero_iff_ae_notMem.mp hν.skipFree

private def rowVector (ν : Measure ℤ) (a : ℕ → ℝ) (k n : ℕ)
    (x : ℤ) (q : Increments × Increments) : ℝ × (Fin k → ℝ) :=
  degreeVector a ν n k (firstPassagePlaneTree
    (spliceIncrements (I n q.1) (reversedPrefix (I n q.1) q.1) x q.2))

private def swapFirstTwo {A B C : Type*} (q : B × (A × C)) : A × (B × C) :=
  (q.2.1, q.1, q.2.2)

private theorem measurable_swapFirstTwo {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] : Measurable (swapFirstTwo : B × (A × C) → A × (B × C)) :=
  (measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

omit [IsProbabilityMeasure ν] in
private theorem measurable_rowVector (k n : ℕ) {X : ℝ → ℤ} (hX : Measurable X) :
    Measurable (fun p : ℝ × (Increments × Increments) => rowVector ν a k n (X p.1) p.2) := by
  let D := degreeVector a ν n k ∘ firstPassagePlaneTree
  let T (q : CouplingSpace) :=
    spliceIncrements (I n q.1) (reversePrefix (I n q.1) q.1) (X q.2.1) q.2.2
  have hD : Measurable D := (measurable_of_countable _).comp measurable_firstPassagePlaneTree
  have hT : Measurable T := measurable_splice_reversed n hX
  change Measurable ((D ∘ T) ∘ swapFirstTwo)
  exact (hD.comp hT).comp measurable_swapFirstTwo

private theorem rank_integral (Q : ProbabilityMeasure DLoc) (hQ : IsCauchyProcess Q.toMeasure)
    {R : ℝ≥0} (r : Icc (0 : ℝ) R) (hr : 0 < (r : ℝ))
    {k : ℕ} (φ : BoundedContinuousFunction (ℝ × (Fin k → ℝ)) ℝ) :
    (∫ g, φ ((r : ℝ), fun i : Fin k => atomRank (jumpAtoms ⟨r, r.2.1⟩ g) i.val)
      ∂Q.toMeasure) =
      ∫ e, φ ((r : ℝ), rankedAtoms k r e) ∂Measure.pi (fun _ : Fin k => expOne) := by
  let V (g : DLoc) (i : Fin k) := atomRank (jumpAtoms ⟨r, r.2.1⟩ g) i.val
  let T (v : Fin k → ℝ) := φ ((r : ℝ), v)
  have hV : Measurable V := measurable_snd.comp (measurable_rankVector_fixed r k)
  have hT : Measurable T := φ.continuous.measurable.comp (measurable_const.prodMk measurable_id)
  have hR : Measurable (rankedAtoms k r) := by
    apply measurable_pi_iff.mpr
    intro i
    unfold rankedAtoms
    fun_prop
  have hRank : Q.toMeasure.map V = (Measure.pi (fun _ : Fin k => expOne)).map (rankedAtoms k r) :=
    ranked_atoms_poisson_proof hr (cauchy_jumps_poisson_proof hQ ⟨r, r.2.1⟩) k
  change (∫ g, T (V g) ∂Q.toMeasure) = _
  rw [← integral_map hV.aemeasurable hT.aestronglyMeasurable, hRank,
    integral_map hR.aemeasurable hT.aestronglyMeasurable]

omit [IsProbabilityMeasure ν] in
private theorem measurable_rowVector_fixed (k n : ℕ) (x : ℤ) :
    Measurable (rowVector ν a k n x) := by
  let T (q : CouplingSpace) :=
    spliceIncrements (I n q.1) (reversePrefix (I n q.1) q.1) x q.2.2
  let D := degreeVector a ν n k ∘ firstPassagePlaneTree
  let ι (q : Increments × Increments) : CouplingSpace := (q.1, 0, q.2)
  have hι : Measurable ι := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hT : Measurable T := measurable_splice_reversed n (X := fun _ => x) measurable_const
  have hD : Measurable D := (measurable_of_countable _).comp measurable_firstPassagePlaneTree
  change Measurable (D ∘ T ∘ ι)
  exact hD.comp (hT.comp hι)

set_option maxHeartbeats 500000 in
private theorem conditional_integral_limit (hν : HX ν L) (ha : IsNorming ν a)
    (Q : ProbabilityMeasure DLoc) (hQ : IsCauchyProcess Q.toMeasure)
    {x : ℕ → ℤ} {r : ℝ} (hr : 1 ≤ r)
    (hx : Tendsto (fun n => (x n : ℝ) / |b ν a n|) atTop (𝓝 r))
    (havoid : ∀ᵐ g ∂Q.toMeasure, ∀ j, r ≠ jumpTime j g)
    {k : ℕ} (φ : BoundedContinuousFunction (ℝ × (Fin k → ℝ)) ℝ) :
    Tendsto (fun n => ∫ q, φ (rowVector ν a k n (x n) q) ∂(walkLaw ν).prod (walkLaw ν))
      atTop (𝓝 (∫ e, φ (r, rankedAtoms k r e) ∂Measure.pi (fun _ : Fin k => expOne))) := by
  obtain ⟨K, hK⟩ := exists_nat_gt r
  let R : ℝ≥0 := K
  let r' : Icc (0 : ℝ) R := ⟨r, by linarith, by exact_mod_cast hK.le⟩
  obtain ⟨M, ω, hmω, hω, hlimlaw, hωlim⟩ := exists_walkCoupling hν ha Q hQ R
  let P := walkLaw ν
  let : IsProbabilityMeasure P := by unfold P walkLaw; infer_instance
  let N : Measure (WalkSample × WalkSample) := M.toMeasure.prod M.toMeasure
  let : IsProbabilityMeasure N := by unfold N; infer_instance
  let F (n : ℕ) (p : WalkSample × WalkSample) :=
    rowVector ν a k n (x n) (ω n p.1, ω n p.2)
  let G (g : DLoc) := (r, fun i : Fin k => atomRank (jumpAtoms ⟨r, by linarith⟩ g) i.val)
  have hG : Measurable G := measurable_rankVector_fixed r' k
  have hmrow (n : ℕ) : Measurable (rowVector ν a k n (x n)) :=
    measurable_rowVector_fixed k n (x n)
  have hF (n : ℕ) : Measurable (F n) := by
    change Measurable (rowVector ν a k n (x n) ∘ Prod.map (ω n) (ω n))
    exact (hmrow n).comp ((hmω n).prodMap (hmω n))
  have hskip : ∀ᵐ p ∂M.toMeasure, ∀ n j, -1 ≤ ω n p j := by
    apply ae_all_iff.mpr
    intro n
    apply ae_of_ae_map (p := fun v : Increments => ∀ j, -1 ≤ v j) (hmω n).aemeasurable
    rw [hω n]
    exact ae_skipFree hν
  let g (p : WalkSample) := p.1.2
  have hmG : Measurable g := measurable_snd.comp measurable_fst
  have hsafe : ∀ᵐ p ∂M.toMeasure, ∀ j, r ≠ jumpTime j (g p) := by
    apply ae_of_ae_map (p := fun f : DLoc => ∀ j, r ≠ jumpTime j f) hmG.aemeasurable
    change ∀ᵐ f ∂M.toMeasure.map (fun p : WalkSample => p.1.2), _
    rw [hlimlaw]
    exact havoid
  have hfst : MeasurePreserving Prod.fst N M.toMeasure := measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd N M.toMeasure := measurePreserving_snd
  have hlim : ∀ᵐ p ∂N, Tendsto (fun n => F n p) atTop (𝓝 (G (g p.2))) := by
    filter_upwards [hfst.quasiMeasurePreserving.ae hskip, hsnd.quasiMeasurePreserving.ae hskip,
      hfst.quasiMeasurePreserving.ae hωlim, hsnd.quasiMeasurePreserving.ae hωlim,
      hsnd.quasiMeasurePreserving.ae hsafe] with p ha₁ hb₁ ha₂ hb₂ hg
    exact tendsto_spliceDegreeVector hν ha hr hK ha₁ hb₁ ha₂ hb₂ hx
      (continuousAt_of_avoid_jumps (g p.2) r' (by linarith) hg) k
  have hN (n : ℕ) : N.map (Prod.map (ω n) (ω n)) = P.prod P := by
    dsimp only [N]
    rw [← Measure.map_prod_map _ _ (hmω n) (hmω n), hω n]
  have hEval (n : ℕ) : (∫ p, φ (F n p) ∂N) =
      ∫ p, φ (rowVector ν a k n (x n) p) ∂P.prod P := by
    rw [← hN n]
    exact (integral_map ((hmω n).prodMap (hmω n)).aemeasurable
      (φ.continuous.measurable.comp (hmrow n)).aestronglyMeasurable).symm
  have hglaw : N.map (g ∘ Prod.snd) = Q.toMeasure := by
    rw [← Measure.map_map hmG measurable_snd, hsnd.map_eq]
    exact hlimlaw
  have hEvalLim : (∫ p, φ (G (g p.2)) ∂N) =
       ∫ e, φ (r, rankedAtoms k r e) ∂Measure.pi (fun _ : Fin k => expOne) := by
    calc
      (∫ p, φ (G (g p.2)) ∂N) = ∫ y, φ (G y) ∂N.map (g ∘ Prod.snd) :=
        (integral_map (hmG.comp measurable_snd).aemeasurable
          (φ.continuous.measurable.comp hG).aestronglyMeasurable).symm
      _ = ∫ e, φ (r, rankedAtoms k r e) ∂Measure.pi (fun _ : Fin k => expOne) := by
        rw [hglaw]
        exact rank_integral Q hQ r' (by linarith : 0 < r) φ
  rw [← hEvalLim]
  have hconv : Tendsto (fun n => ∫ p, φ (F n p) ∂N) atTop
      (𝓝 (∫ p, φ (G (g p.2)) ∂N)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖)
    · intro n
      exact (φ.continuous.measurable.comp (hF n)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ fun p => φ.norm_coe_le_norm (F n p)
    · exact hlim.mono fun _ h => φ.continuous.continuousAt.tendsto.comp h
  exact hconv.congr hEval

private theorem map_swapFirstTwo {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (P : Measure A) (U : Measure B) (V : Measure C)
    [IsProbabilityMeasure P] [IsProbabilityMeasure U] [IsProbabilityMeasure V] :
    (U.prod (P.prod V)).map swapFirstTwo =
      P.prod (U.prod V) := by
  let e : (B × A) × C ≃ᵐ B × A × C := MeasurableEquiv.prodAssoc
  let f : (A × B) × C ≃ᵐ A × B × C := MeasurableEquiv.prodAssoc
  rw [← (measurePreserving_prodAssoc U P V).map_eq]
  rw [Measure.map_map measurable_swapFirstTwo e.measurable]
  change ((U.prod P).prod V).map (f ∘ Prod.map Prod.swap id) = _
  rw [← Measure.map_map f.measurable (measurable_swap.prodMap measurable_id),
    ← Measure.map_prod_map _ _ measurable_swap measurable_id, Measure.prod_swap,
    Measure.map_id, (measurePreserving_prodAssoc P U V).map_eq]

theorem threeBlock_degrees (hν : HX ν L) (ha : IsNorming ν a) (k : ℕ) :
    Weakly (fun n => (threeBlockLaw ν a n).map
      (degreeVector a ν n k ∘ firstPassagePlaneTree)) (tailDegreeLimit k) := by
  let P := walkLaw ν
  let U := BGW.Probability.RealCoupling.unitProbability
  let E := Measure.pi (fun _ : Fin k => expOne)
  let : IsProbabilityMeasure P := by unfold P walkLaw; infer_instance
  let : IsProbabilityMeasure U := inferInstance
  let : IsProbabilityMeasure JLaw := isProbabilityMeasure_paretoMeasure one_pos one_pos
  let : IsProbabilityMeasure expOne := isProbabilityMeasure_expMeasure one_pos
  let : IsProbabilityMeasure E := inferInstance
  let B n := |b ν a n|
  have hB : Tendsto B atTop atTop :=
    LadderTimesAux.absCenter_atTop (CauchyFunctionalLimit.indexOneStepLaw hν) hν.centered ha
  obtain ⟨X, J, hX, hJ, hXL, hJL, hXJ⟩ := tailJump_coupling hν hB
  obtain ⟨Q, hQ⟩ := CauchyFunctionalLimit.exists_process
  let Qₚ : ProbabilityMeasure DLoc := ⟨Q, hQ.1⟩
  let F (n : ℕ) (p : ℝ × (Increments × Increments)) := rowVector ν a k n (X n p.1) p.2
  have hF (n : ℕ) : Measurable (F n) := measurable_rowVector k n (hX n)
  have heq : ∀ᶠ n in atTop, (U.prod (P.prod P)).map (F n) =
      (threeBlockLaw ν a n).map (degreeVector a ν n k ∘ firstPassagePlaneTree) := by
    filter_upwards [hXL] with n hn
    let T (q : Increments × ℝ × Increments) :=
      spliceIncrements (I n q.1) (reversePrefix (I n q.1) q.1) (X n q.2.1) q.2.2
    let D := degreeVector a ν n k ∘ firstPassagePlaneTree
    have hT : Measurable T := measurable_splice_reversed n (hX n)
    have hD : Measurable D := (measurable_of_countable _).comp measurable_firstPassagePlaneTree
    have hm : (P.prod (U.prod P)).map T = threeBlockLaw ν a n := by
      change (couplingMeasure ν).map T = (cauchyThreeBlockLaw ν a n).toMeasure
      rw [show (couplingMeasure ν).map T = _ from map_reversed_splice hν n (B n) (hX n) hn,
        cauchyThreeBlockLaw_toMeasure]
      congr 1
      funext j
      rw [oneBigJumpAtLaw_toMeasure, Nat.cast_one, mul_one, iidStepLaw_toMeasure]
      rfl
    change (U.prod (P.prod P)).map ((D ∘ T) ∘ swapFirstTwo) = _
    rw [← Measure.map_map (hD.comp hT) measurable_swapFirstTwo, map_swapFirstTwo,
      ← Measure.map_map hD hT, hm]
  intro φ
  let A (p : ℝ × (Fin k → ℝ)) := (p.1, rankedAtoms k p.1 p.2)
  have hA : Measurable A := by
    apply measurable_fst.prodMk
    apply measurable_pi_iff.mpr
    intro i
    unfold rankedAtoms
    fun_prop
  let f (n : ℕ) (u : ℝ) := ∫ q, φ (F n (u, q)) ∂P.prod P
  let g (r : ℝ) := ∫ e, φ (A (r, e)) ∂E
  have hi {Ω : Type 0} [MeasurableSpace Ω] {M : Measure Ω} [IsFiniteMeasure M]
      {D : Ω → ℝ × (Fin k → ℝ)} (hD : Measurable D) :
      Integrable (fun p => φ (D p)) M :=
    (integrable_const ‖φ‖).mono' (φ.continuous.measurable.comp hD).aestronglyMeasurable
      (ae_of_all _ fun p => φ.norm_coe_le_norm (D p))
  have hgMeas : Measurable g :=
    (StronglyMeasurable.integral_prod_right' (φ.continuous.measurable.comp hA).stronglyMeasurable).measurable
  have htarget : (∫ y, φ y ∂tailDegreeLimit k) = ∫ u, g (J u) ∂U := by
    rw [← integral_map hJ.aemeasurable hgMeas.aestronglyMeasurable, hJL]
    change (∫ y, φ y ∂(JLaw.prod E).map A) = ∫ r, g r ∂JLaw
    rw [integral_map hA.aemeasurable φ.continuous.aestronglyMeasurable,
      integral_prod _ (hi hA)]
  have hrows : ∀ᶠ n in atTop, (∫ y, φ y ∂(threeBlockLaw ν a n).map
      (degreeVector a ν n k ∘ firstPassagePlaneTree)) = ∫ u, f n u ∂U := by
    filter_upwards [heq] with n hn
    rw [← hn, integral_map (hF n).aemeasurable φ.continuous.aestronglyMeasurable,
      integral_prod _ (hi (hF n))]
  rw [htarget]
  refine (tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖) ?_ ?_ ?_ ?_).congr'
    (hrows.mono fun _ h => h.symm)
  · intro n
    exact (hi (M := U.prod (P.prod P)) (hF n)).integral_prod_left.aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards with u
    calc
      ‖f n u‖ ≤ ∫ q, ‖φ (F n (u, q))‖ ∂P.prod P := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Increments × Increments, ‖φ‖ ∂P.prod P :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
          (ae_of_all _ fun q => φ.norm_coe_le_norm (F n (u, q)))
      _ = ‖φ‖ := by simp
  · have hJavoid : ∀ᵐ u ∂U, ∀ᵐ g ∂Q, ∀ j, J u ≠ jumpTime j g := by
      let : IsProbabilityMeasure Q := hQ.1
      apply ae_of_ae_map (p := fun r => ∀ᵐ g ∂Q, ∀ j, r ≠ jumpTime j g) hJ.aemeasurable
      rw [hJL]
      exact ae_avoid_jumps Q
    filter_upwards [hXJ, hJavoid] with u hu hgu
    exact conditional_integral_limit hν ha Qₚ hQ hu.1 hu.2 hgu φ

end Theorem6
end CriticalCauchyCondensation

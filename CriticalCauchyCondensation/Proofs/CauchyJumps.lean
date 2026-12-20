module

public import CriticalCauchyCondensation.Defs
public import BGW.StableTrees.StableJumpCompensation
import CriticalCauchyCondensation.Proofs.CauchyJumps.Maximum
import CriticalCauchyCondensation.Proofs.CauchyJumps.Norming
import CriticalCauchyCondensation.Proofs.CauchyJumps.Windows
import CriticalCauchyCondensation.Proofs.CauchyJumps.PoissonWindow
import BGW.Probability.PoissonCharacterizationExpectation
import BGW.StableTrees.LadderJumpEstimateAux
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import BGW.Fragmentation.BrownianMarkedCutsAux

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccCauchyJumpsListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccCauchyJumpsGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccCauchyJumpsMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}

variable [IsProbabilityMeasure ν]

namespace CauchyJumps

open BGW.Probability

private def realTime (p : ℝ≥0 × ℝ) : ℝ × ℝ := ((p.1 : ℝ), p.2)

private theorem measurable_realTime : Measurable realTime :=
  (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd

private theorem eq_map_window (r : ℝ≥0) (f : DLoc) :
    jumpAtoms r f = (windowRestrict 0 r (physicalJumpMeasure f)).map realTime := by
  classical
  ext A hA
  rw [Measure.map_apply measurable_realTime hA,
    windowRestrict, Measure.restrict_apply (measurable_realTime hA),
    physicalJumpMeasure_apply f ((measurable_realTime hA).inter
      (measurableSet_Ioc.prod MeasurableSet.univ))]
  let S : Set (physicalJumpSet f) := {s | (s : ℝ≥0) ∈ Ioc 0 r}
  let e : {t : ℝ≥0 // 0 < t ∧ t ≤ r ∧ 0 < pathJump f t} ≃ S :=
    { toFun := fun t => ⟨⟨t.1, t.2.2.2⟩, t.2.1, t.2.2.1⟩
      invFun := fun t => ⟨t.1.1, t.2.1, t.2.2, t.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [jumpAtoms, Measure.sum_apply _ hA]
  simp_rw [Measure.dirac_apply' _ hA]
  let g (s : physicalJumpSet f) := A.indicator (1 : (ℝ × ℝ) → ℝ≥0∞)
    (realTime (s, physicalJumpSize f s))
  calc
    _ = ∑' s : S, g s := e.tsum_eq (fun s : S => g s)
    _ = ∑' s : physicalJumpSet f, S.indicator g s := tsum_subtype S g
    _ = _ := by
      apply tsum_congr
      intro s
      have hmem : (s : ℝ≥0) ∈ Ioc 0 r ↔ s ∈ S := Iff.rfl
      by_cases hs : s ∈ S <;> by_cases h : realTime (s, physicalJumpSize f s) ∈ A <;>
        simp [g, hs, h, hmem]

private theorem measurable_jumpAtoms (r : ℝ≥0) : Measurable (jumpAtoms r) := by
  rw [show jumpAtoms r = fun f => (windowRestrict 0 r (physicalJumpMeasure f)).map realTime
    from funext (eq_map_window r)]
  exact (Measure.measurable_map _ measurable_realTime).comp
    (measurable_windowRestrict measurable_physicalJumpMeasure 0 r)

private theorem finiteRate_positive (P : Measure DLoc) {u : ℝ} (hu : 0 < u) :
    IsFiniteRate P physicalJumpMeasure (Ioi u) := by
  refine ⟨measurableSet_Ioi, fun t => ae_of_all _ fun f => ?_⟩
  rw [physicalJumpMeasure_eq_encard f (measurableSet_Ioc.prod measurableSet_Ioi)]
  apply ENat.toENNReal_lt_top.mpr
  apply Set.Finite.encard_lt_top
  apply (finite_setOf_jump_gt_cadlag f.2 hu t).subset
  intro s hs
  exact ⟨hs.2.1.2, hs.2.2.trans_le (le_abs_self _)⟩

private def markIntensity : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (1 / x^2))

local instance cccJumpTimeSigmaFinite : SigmaFinite BGW.Probability.lebNN := sigmaFinite_lebNN

private theorem markIntensity_sfinite : SFinite markIntensity := by
  unfold markIntensity
  infer_instance

private theorem map_window_intensity (r : ℝ≥0) :
    (((BGW.Probability.lebNN.prod markIntensity).restrict
      (Ioc 0 r ×ˢ (univ : Set ℝ))).map realTime) = atomIntensity r := by
  let _ : SFinite markIntensity := markIntensity_sfinite
  let coeTime : ℝ≥0 → ℝ := (↑)
  have he : MeasurableEmbedding coeTime := MeasurableEmbedding.subtype_coe measurableSet_Ici
  have hcoe : (BGW.Probability.lebNN.restrict (Ioc 0 r)).map coeTime =
      volume.restrict (Icc 0 (r : ℝ)) := by
    have hpre : coeTime ⁻¹' Ioc 0 (r : ℝ) = Ioc 0 r := by
      ext t
      simp [coeTime, NNReal.coe_pos]
    rw [← hpre, ← Measure.restrict_map he.measurable measurableSet_Ioc,
      BGW.Probability.lebNN, he.map_comap, Measure.restrict_restrict measurableSet_Ioc]
    have hrange : range coeTime = Ici (0 : ℝ) := Subtype.range_coe
    rw [hrange, inter_eq_left.mpr (fun x hx => hx.1.le)]
    apply Measure.restrict_congr_set
    have hn : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({0} : Set ℝ) :=
      ae_iff.mpr (by simp)
    filter_upwards [hn] with x hx
    simp only [mem_singleton_iff] at hx
    simp [lt_iff_le_and_ne, hx, ne_comm]
  rw [← Measure.restrict_prod_eq_prod_univ]
  change ((BGW.Probability.lebNN.restrict (Ioc 0 r)).prod markIntensity).map
    (Prod.map coeTime id) = _
  rw [← Measure.map_prod_map _ _ he.measurable measurable_id, Measure.map_id, hcoe]
  rfl


private theorem markIntensity_tail {u : ℝ} (hu : 0 < u) :
    markIntensity (Ioi u) = ENNReal.ofReal (1 / u) := by
  rw [markIntensity, withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hu.le)]
  have he : (fun x : ℝ => ENNReal.ofReal (1 / x^2)) =ᵐ[volume.restrict (Ioi u)]
      fun x => ENNReal.ofReal (x ^ (-2 : ℝ)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num,
      Real.rpow_neg (hu.trans hx).le, Real.rpow_natCast, one_div]
  rw [lintegral_congr_ae he, ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hu) ?_,
    integral_Ioi_rpow_of_lt (by norm_num) hu]
  · congr 1
    norm_num [Real.rpow_neg_one]
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    exact Real.rpow_nonneg (hu.trans hx).le _

-- The pathwise description of the maximum is adapted from BGW.StableTrees.StableJumpCompensation.
private theorem zero_count_eq_max (r : ℝ≥0) {u : ℝ} (hu : 0 < u) :
    {f | physicalJumpMeasure f (Ioc 0 r ×ˢ Ioi u) = 0} =
      DLoc.restrict r ⁻¹' {f | maxJump f ≤ u} := by
  ext f
  let : Nonempty (Icc (0 : ℝ) (r : ℝ)) := ⟨⟨0, le_rfl, r.2⟩⟩
  change physicalJumpMeasure f (Ioc 0 r ×ˢ Ioi u) = 0 ↔ maxJump (DLoc.restrict r f) ≤ u
  rw [physicalJumpMeasure_eq_encard f (measurable_box measurableSet_Ioi),
    ENat.toENNReal_eq_zero, encard_eq_zero]
  constructor
  · intro h
    apply ciSup_le
    intro s
    rw [leftLim_restrict_ladder, eval_restrict_ladder]
    apply max_le ?_ hu.le
    by_contra! hsu
    let t : ℝ≥0 := ⟨s, s.2.1⟩
    have ht : 0 < t := pos_iff_ne_zero.mpr fun hz =>
      zero_notMem_physicalJumpSet f (hz ▸ hu.trans hsu)
    have hmem : t ∈ {s | s ∈ physicalJumpSet f ∧
        (s, physicalJumpSize f s) ∈ Ioc 0 r ×ˢ Ioi u} :=
      ⟨hu.trans hsu, ⟨ht, s.2.2⟩, hsu⟩
    rw [h] at hmem
    exact hmem
  · intro h
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    let t : Icc (0 : ℝ) (r : ℝ) := ⟨s, s.2, hs.2.1.2⟩
    have hsup := le_ciSup (bddAbove_maxJump (DLoc.restrict r f)) t
    have hΔ := (le_max_left _ _).trans (hsup.trans h)
    rw [eval_restrict_ladder, leftLim_restrict_ladder] at hΔ
    exact (not_le_of_gt hs.2.2) hΔ

private theorem rate_tail {P : Measure DLoc} (hP : IsCauchyProcess P)
    (hξ : IsTimeSimpleLevy P physicalJumpMeasure) {u : ℝ} (hu : 0 < u) :
    markRate P physicalJumpMeasure (Ioi u) = markIntensity (Ioi u) := by
  let _ : IsProbabilityMeasure P := hP.1
  obtain ⟨Q, hQ, L, a, hν, ha⟩ := exists_indexOne_norming
  let _ : IsProbabilityMeasure Q := hQ
  have h := prob_noMark_window hξ (finiteRate_positive P hu) 1
  rw [zero_count_eq_max 1 hu, ← Measure.map_apply (DLoc.measurable_restrict 1)
    (measurableSet_le lipschitzWith_two_maxJump.continuous.measurable measurable_const),
    maxJump_cdf_of_norming hν ha hP (by norm_num) hu] at h
  have he := congrArg ENNReal.toReal h
  have hreal : (markRate P physicalJumpMeasure (Ioi u)).toReal = 1 / u := by
    simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), NNReal.coe_one, one_mul] at he
    exact (neg_injective (Real.exp_injective he)).symm
  rw [markIntensity_tail hu, ← hreal,
    ENNReal.ofReal_toReal (markRate_lt_top hξ (finiteRate_positive P hu)).ne]

private def timeWindow (r : ℝ≥0) : Measure ℝ≥0 :=
  BGW.Probability.lebNN.restrict (Ioc 0 r)

private theorem timeWindow_Iic (r t : ℝ≥0) :
    timeWindow r (Iic t) = ((min t r : ℝ≥0) : ℝ≥0∞) := by
  have he : Iic t ∩ Ioc 0 r = Ioc 0 (min t r) := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]
    tauto
  rw [timeWindow, Measure.restrict_apply measurableSet_Iic, he,
    BGW.Probability.lebNN_Ioc, tsub_zero]

private theorem mean_cutoff {P : Measure DLoc} (hP : IsCauchyProcess P)
    (hξ : IsTimeSimpleLevy P physicalJumpMeasure) (r : ℝ≥0) (n : ℕ) :
    P.bind (fun f => (physicalJumpMeasure f).restrict (cutWindow r n)) =
      (timeWindow r).prod (markIntensity.restrict (Ioi (cutoff n))) := by
  let _ : IsProbabilityMeasure P := hP.1
  let τ := timeWindow r
  let marks : Measure ℝ := markIntensity.restrict (Ioi (cutoff n))
  have hτ : τ.FiniteSpanningSetsIn (range (Iic : ℝ≥0 → Set ℝ≥0)) :=
    { set := fun j => Iic (j : ℝ≥0)
      set_mem := fun j => ⟨j, rfl⟩
      finite := fun j => by rw [timeWindow_Iic]; exact ENNReal.coe_lt_top
      spanning := eq_univ_of_forall (fun t => by
        obtain ⟨j, hj⟩ := exists_nat_gt t
        exact mem_iUnion.mpr ⟨j, hj.le⟩) }
  have hmarks : marks.FiniteSpanningSetsIn (range (Ioi : ℝ → Set ℝ)) :=
    { set := fun j => Ioi (-(j : ℝ))
      set_mem := fun j => ⟨-j, rfl⟩
      finite := fun j => by
        change (markIntensity.restrict (Ioi (cutoff n))) (Ioi (-(j : ℝ))) < ⊤
        rw [Measure.restrict_apply measurableSet_Ioi]
        apply (measure_mono inter_subset_right).trans_lt
        rw [markIntensity_tail (cutoff_pos n)]
        exact ENNReal.ofReal_lt_top
      spanning := eq_univ_of_forall (fun x => by
        obtain ⟨j, hj⟩ := exists_nat_gt (-x)
        exact mem_iUnion.mpr ⟨j, show -(j : ℝ) < x by linarith⟩) }
  symm
  apply Measure.prod_eq_generateFrom
    ((BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic (α := ℝ≥0))).symm)
    ((BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioi (α := ℝ))).symm)
    isPiSystem_Iic isPiSystem_Ioi hτ hmarks
  rintro _ ⟨t, rfl⟩ _ ⟨u, rfl⟩
  have hu : 0 < max u (cutoff n) := (cutoff_pos n).trans_le (le_max_right _ _)
  have he : (Iic t ×ˢ Ioi u) ∩ cutWindow r n =
      Ioc 0 (min t r) ×ˢ Ioi (max u (cutoff n)) := by
    ext x
    simp only [cutWindow, mem_inter_iff, mem_prod, mem_Iic, mem_Ioi, mem_Ioc,
      le_min_iff, max_lt_iff]
    tauto
  rw [Measure.bind_apply (measurableSet_Iic.prod measurableSet_Ioi)
    (measurable_restrict_pointMeasure hξ.measurable (measurableSet_cutWindow r n)).aemeasurable]
  simp only [Measure.restrict_apply (measurableSet_Iic.prod measurableSet_Ioi), he]
  have hcount := lintegral_count_window hξ (finiteRate_positive P hu)
    (show (0 : ℝ≥0) ≤ min t r from bot_le)
  rw [hcount, tsub_zero, rate_tail hP hξ hu]
  change _ = timeWindow r (Iic t) * (markIntensity.restrict (Ioi (cutoff n))) (Ioi u)
  rw [timeWindow_Iic, Measure.restrict_apply measurableSet_Ioi, Ioi_inter_Ioi]

private theorem mean_positive {P : Measure DLoc} (hP : IsCauchyProcess P)
    (hξ : IsTimeSimpleLevy P physicalJumpMeasure) (r : ℝ≥0)
    {A : Set MarkedTime} (hA : MeasurableSet A) :
    (∫⁻ f, physicalJumpMeasure f (A ∩ (Ioc 0 r ×ˢ Ioi (0 : ℝ))) ∂P) =
      ((timeWindow r).prod markIntensity) A := by
  let _ : SFinite markIntensity := markIntensity_sfinite
  let V (n : ℕ) := A ∩ cutWindow r n
  have hm : Monotone V := fun _ _ hnm => inter_subset_inter_right _ (monotone_cutWindow r hnm)
  have hU : (⋃ n, V n) = A ∩ (Ioc 0 r ×ˢ Ioi (0 : ℝ)) := by
    simp only [V, ← inter_iUnion, iUnion_cutWindow]
  have h₁ (n : ℕ) :
      ∫⁻ f, physicalJumpMeasure f (V n) ∂P = (BGW.Probability.lebNN.prod markIntensity) (V n) := by
    have h := congrArg (fun m : Measure MarkedTime => m A) (mean_cutoff hP hξ r n)
    rw [Measure.bind_apply hA
      (measurable_restrict_pointMeasure hξ.measurable (measurableSet_cutWindow r n)).aemeasurable,
      timeWindow, Measure.prod_restrict, Measure.restrict_apply hA] at h
    simpa only [V, cutWindow, Measure.restrict_apply hA] using h
  calc
    _ = ∫⁻ f, ⨆ n, physicalJumpMeasure f (V n) ∂P := by
      apply lintegral_congr
      intro f
      rw [← hU, hm.measure_iUnion]
    _ = ⨆ n, ∫⁻ f, physicalJumpMeasure f (V n) ∂P :=
      lintegral_iSup (fun n => measurable_count hξ.measurable
        (hA.inter (measurableSet_cutWindow r n))) (fun _ _ hnm _ => measure_mono (hm hnm))
    _ = (BGW.Probability.lebNN.prod markIntensity)
        (A ∩ (Ioc 0 r ×ˢ Ioi (0 : ℝ))) := by
      simp_rw [h₁]
      rw [← hm.measure_iUnion, hU]
    _ = _ := ?_
  rw [timeWindow, Measure.restrict_prod_eq_prod_univ, Measure.restrict_apply hA]
  have hzero : (BGW.Probability.lebNN.prod markIntensity)
      ((univ : Set ℝ≥0) ×ˢ Iic 0) = 0 := by
    rw [Measure.prod_prod]
    have hz : markIntensity (Iic 0) = 0 := by
      apply withDensity_absolutelyContinuous _
      rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi]
      simp
    rw [hz, mul_zero]
  apply measure_congr
  have hae : ∀ᵐ p ∂(BGW.Probability.lebNN.prod markIntensity), 0 < p.2 := by
    rw [ae_iff]
    have he : {p : MarkedTime | ¬ 0 < p.2} = univ ×ˢ Iic (0 : ℝ) := by
      ext p
      simp [not_lt]
    rw [he]
    exact hzero
  filter_upwards [hae] with p hp
  simp [hp]

private theorem timeWindow_sigmaFinite (r : ℝ≥0) : SigmaFinite (timeWindow r) := by
  unfold timeWindow
  infer_instance

private theorem window_prm {P : Measure DLoc} (hP : IsCauchyProcess P)
    (r : ℝ≥0) : BGW.Probability.IsPoissonRandomMeasure P (jumpAtoms r) (atomIntensity r) := by
  let _ : IsProbabilityMeasure P := hP.1
  let _ : SFinite markIntensity := markIntensity_sfinite
  let _ : SigmaFinite (timeWindow r) := timeWindow_sigmaFinite r
  have hξ := isTimeSimpleLevy_cauchy hP
  let η := (timeWindow r).prod markIntensity
  have hη : η = η.restrict (Ioc 0 r ×ˢ Ioi (0 : ℝ)) := by
    have hmark : markIntensity.restrict (Ioi 0) = markIntensity := by
      rw [markIntensity, restrict_withDensity measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi, inter_self]
    have htime : (timeWindow r).restrict (Ioc 0 r) = timeWindow r := by
      rw [timeWindow, Measure.restrict_restrict measurableSet_Ioc, inter_self]
    rw [← Measure.prod_restrict, htime, hmark]
  have h := prm_positive_window hξ r η (fun n => finiteRate_positive P (cutoff_pos n))
    (fun _ hA => mean_positive hP hξ r hA) hη
  have hm := BGW.Fragmentation.MarkedPoissonCuts.prm_map h realTime measurable_realTime
  have hηmap : η.map realTime = atomIntensity r := by
    change ((BGW.Probability.lebNN.restrict (Ioc 0 r)).prod markIntensity).map realTime = _
    rw [Measure.restrict_prod_eq_prod_univ]
    exact map_window_intensity r
  rw [hηmap] at hm
  have hj (f : DLoc) :
      (physicalJumpMeasure f).restrict (Ioc 0 r ×ˢ Ioi (0 : ℝ)) =
        windowRestrict 0 r (physicalJumpMeasure f) := by
    have hs : (physicalJumpMeasure f).restrict (univ ×ˢ Ioi (0 : ℝ)) =
        physicalJumpMeasure f := by
      apply Measure.restrict_eq_self_of_ae_mem
      rw [ae_iff]
      have he : {p : MarkedTime | p ∉ univ ×ˢ Ioi (0 : ℝ)} = univ ×ˢ Iic (0 : ℝ) := by
        ext p
        simp [not_lt]
      rw [he]
      exact physicalJumpMeasure_prod_Iic_zero f
    rw [windowRestrict, ← hs, Measure.restrict_restrict
      (measurableSet_Ioc.prod (MeasurableSet.univ : MeasurableSet (univ : Set ℝ))),
      prod_inter_prod, inter_univ, univ_inter]
    rw [Measure.restrict_restrict (measurableSet_Ioc.prod measurableSet_Ioi),
      prod_inter_prod, inter_univ, inter_self]
  apply BGW.Fragmentation.MarkedPoissonCuts.prm_congr_ae hm (jumpAtoms r) (measurable_jumpAtoms r)
  exact ae_of_all _ fun f => by rw [hj, eq_map_window]

end CauchyJumps

/-- Theorem 3 (`thm:degrees-local`) and Theorem 6 (`thm:degrees-tail`). -/
theorem cauchy_jumps_poisson_proof {P : Measure DLoc} (hP : IsCauchyProcess P)
    (r : ℝ≥0) : BGW.Probability.IsPoissonRandomMeasure P (jumpAtoms r) (atomIntensity r) :=
  CauchyJumps.window_prm hP r

end CriticalCauchyCondensation

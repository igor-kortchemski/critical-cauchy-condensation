module

public import CriticalCauchyCondensation.Defs
public import BGW.Skorokhod.Jump
import CriticalCauchyCondensation.Proofs.CauchyFunctionalLimit
import all BGW.StableTrees.StableJumpCompensationAux
import Mathlib.MeasureTheory.Measure.Portmanteau

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccMaximumListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccMaximumGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccMaximumMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}

variable [IsProbabilityMeasure ν]

namespace CauchyJumps

open CauchyFunctionalLimit BGW.Probability.RealWalk BGW.StableTrees.Attraction

private theorem row_tail (hν : HX ν L) (ha : IsNorming ν a) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℕ => (n : ℝ) * (rowLaw ν a n : Measure ℝ).real (Ioi u))
      atTop (𝓝 (1 / u)) := by
  let F (n : ℕ) (v : ℝ) := (n : ℝ) * ν.real {z : ℤ | v * a n < (z : ℝ)}
  let G (n : ℕ) := (n : ℝ) * (rowLaw ν a n : Measure ℝ).real (Ioi u)
  have ht (v : ℝ) (hv : 0 < v) := (indexOneStepLaw hν).tendsto_rescaled_strictTail ha hv
  have hc := (tendsto_step_centering hν ha).const_add u
  simp only [add_zero] at hc
  have hscale := (indexOneStepLaw hν).tendsto_scale_atTop ha
  have he : ∀ᶠ n in atTop, G n = F n (u + truncMean ν (a n) / a n) := by
    filter_upwards [hscale.eventually_gt_atTop 0] with n hn
    have hpre : (fun z : ℤ => ((z : ℝ) - truncMean ν (a n)) / a n) ⁻¹' Ioi u =
        {z : ℤ | (u + truncMean ν (a n) / a n) * a n < (z : ℝ)} := by
      ext z
      simp only [mem_preimage, mem_Ioi, mem_ofPred_eq]
      rw [lt_div_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne', lt_sub_iff_add_lt]
    simp only [G, F, rowLaw, ProbabilityMeasure.coe_mk, measureReal_def]
    rw [Measure.map_apply (measurable_of_countable _) measurableSet_Ioi, hpre]

  have hanti : ∀ᶠ n in atTop, Antitone (F n) := by
    filter_upwards [hscale.eventually_gt_atTop 0] with n hn x y hxy
    exact mul_le_mul_of_nonneg_left
      (measureReal_mono (fun _ hz => (mul_le_mul_of_nonneg_right hxy hn.le).trans_lt hz)
        (measure_ne_top _ _)) (Nat.cast_nonneg n)
  have hcont : ContinuousAt (fun v : ℝ => 1 / v) u :=
    continuousAt_const.div continuousAt_id hu.ne'
  apply tendsto_order.2
  constructor
  · intro l hl
    have hu' : {v : ℝ | l < 1 / v} ∩ Ioi 0 ∈ 𝓝[>] u :=
      nhdsWithin_le_nhds (inter_mem (hcont.eventually (Ioi_mem_nhds hl)) (Ioi_mem_nhds hu))
    let _ : NeBot (𝓝[>] u) := nhdsGT_neBot_of_exists_gt ⟨u + 1, lt_add_one u⟩
    obtain ⟨v, hv, huv⟩ := (Filter.Eventually.and hu' self_mem_nhdsWithin).exists
    have hcomp := hc.eventually_lt_const (show u < v from huv)
    filter_upwards [(ht v hv.2).eventually (Ioi_mem_nhds hv.1), hcomp, he, hanti]
      with n hn hn' hen ha'
    change l < G n
    rw [hen]
    exact (show l < F n v from hn).trans_le (ha' hn'.le)
  · intro l hl
    have hu' : {v : ℝ | 1 / v < l} ∩ Ioi 0 ∈ 𝓝[<] u :=
      nhdsWithin_le_nhds (inter_mem (hcont.eventually (Iio_mem_nhds hl)) (Ioi_mem_nhds hu))
    let _ : NeBot (𝓝[<] u) := nhdsLT_neBot_of_exists_lt ⟨0, hu⟩
    obtain ⟨v, hv, hvu⟩ := (Filter.Eventually.and hu' self_mem_nhdsWithin).exists
    have hcomp := hc.eventually_const_lt (show v < u from hvu)
    filter_upwards [(ht v hv.2).eventually (Iio_mem_nhds hv.1), hcomp, he, hanti]
      with n hn hn' hen ha'
    change G n < l
    rw [hen]
    exact (ha' hn'.le).trans_lt (show F n v < l from hn)

-- The iid step maximum argument is adapted from BGW.StableTrees.StableJumpCompensationAux.
set_option backward.isDefEq.respectTransparency false in
private theorem tendsto_row_maximum (hν : HX ν L) (ha : IsNorming ν a) (T : ℝ≥0)
    {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n => (rowStepPathLaw (ν := ν) (a := a) T n : Measure (D (T : ℝ) ℝ))
      {f | maxJump f ≤ u}) atTop (𝓝 (ENNReal.ofReal (Real.exp (-((T : ℝ) / u))))) := by
  let p (n : ℕ) := (rowLaw ν a n : Measure ℝ).real (Ioi u)
  have hpow := Real.tendsto_one_add_pow_exp_of_tendsto
    (show Tendsto (fun n : ℕ => (n : ℝ) * -p n) atTop (𝓝 (-(1 / u))) by
      simpa only [mul_neg] using (row_tail hν ha hu).neg)
  have hratio : Tendsto (fun n : ℕ => (⌊(n : ℝ) * (T : ℝ)⌋₊ : ℝ) / n) atTop (𝓝 (T : ℝ)) := by
    have ht := (tendsto_nat_floor_mul_div_atTop (R := ℝ) T.2).comp tendsto_natCast_atTop_atTop
    exact ht.congr (fun n => by
      change ((⌊(T : ℝ) * (n : ℝ)⌋₊ : ℕ) : ℝ) / n = _
      rw [mul_comm (T : ℝ) (n : ℝ)])
  have hlim := hpow.rpow hratio (Or.inl (Real.exp_ne_zero _))
  rw [← Real.exp_mul, show -(1 / u) * (T : ℝ) = -((T : ℝ) / u) by ring] at hlim
  apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : 1 + -p n = (rowLaw ν a n : Measure ℝ).real (Iic u) := by
    dsimp [p]
    rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi, sub_eq_add_neg]
  have hpos : 0 ≤ 1 + -p n := he ▸ measureReal_nonneg
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  change ENNReal.ofReal (((1 + -p n) ^ n) ^ ((⌊(n : ℝ) * (T : ℝ)⌋₊ : ℝ) / n)) = _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos, mul_div_cancel₀ _ hnR,
    Real.rpow_natCast, ENNReal.ofReal_pow hpos, he, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have h := (measure_maxJump_stepPathLaw (ν := rowLaw ν a n) (B := fun _ => 1)
    (T := (T : ℝ)) T.2 hu.le hn one_pos).symm
  simpa only [rowStepPathLaw, mul_one] using h

theorem maxJump_cdf_of_norming (hν : HX ν L) (ha : IsNorming ν a)
    {P : Measure DLoc} (hP : IsCauchyProcess P) {T : ℝ≥0} (hT : 0 < (T : ℝ))
    {u : ℝ} (hu : 0 < u) :
    (P.map (DLoc.restrict T)) {f | maxJump f ≤ u} =
      ENNReal.ofReal (Real.exp (-((T : ℝ) / u))) := by
  let R : ProbabilityMeasure DLoc := ⟨P, hP.1⟩
  let Q := R.map (DLoc.restrict T)
  let F (v : ℝ) : Set (D (T : ℝ) ℝ) := {f | maxJump f ≤ v}
  let G (v : ℝ) : Set (D (T : ℝ) ℝ) := {f | maxJump f < v}
  let c (v : ℝ) := ENNReal.ofReal (Real.exp (-((T : ℝ) / v)))
  change (Q : Measure _) (F u) = c u
  have hconv := tendsto_rowStepPathLaw hν ha (P := R) hP hT
  have hlim (v : ℝ) (hv : 0 < v) := tendsto_row_maximum hν ha T hv
  have hlow : c u ≤ (Q : Measure _) (F u) := by
    have hl := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hconv
      (isClosed_le lipschitzWith_two_maxJump.continuous continuous_const : IsClosed (F u))
    rwa [(hlim u hu).limsup_eq] at hl
  refine le_antisymm ?_ hlow
  have hupp (v : ℝ) (huv : u < v) : (Q : Measure _) (F u) ≤ c v := by
    have hsub : F u ⊆ G v := fun _ hx => lt_of_le_of_lt hx huv
    have hsub' : G v ⊆ F v := fun f hx => show maxJump f ≤ v from le_of_lt hx
    have hg := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hconv
      (isOpen_lt lipschitzWith_two_maxJump.continuous continuous_const : IsOpen (G v))
    calc
      _ ≤ (Q : Measure _) (G v) := measure_mono hsub
      _ ≤ _ := hg
      _ ≤ atTop.liminf (fun n => (rowStepPathLaw (ν := ν) (a := a) T n : Measure _) (F v)) :=
        Filter.liminf_le_liminf (Eventually.of_forall fun _ => measure_mono hsub')
      _ = c v := (hlim v (hu.trans huv)).liminf_eq
  have hc : ContinuousAt c u := by
    unfold c
    exact ENNReal.continuous_ofReal.continuousAt.comp
      (Real.continuous_exp.continuousAt.comp (continuousAt_const.div continuousAt_id hu.ne').neg)
  apply ge_of_tendsto (hc.continuousWithinAt : ContinuousWithinAt c (Ioi u) u)
  filter_upwards [self_mem_nhdsWithin] with v hv using hupp v hv

end CauchyJumps
end CriticalCauchyCondensation

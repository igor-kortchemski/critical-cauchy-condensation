module

public import CriticalCauchyCondensation.Proofs.Theorem6.Ranks
public import BGW.StableTrees.LongExtractionCutContinuity
import BGW.Skorokhod.StepApprox

@[expose] public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccTheorem6WindowListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTheorem6WindowGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTheorem6WindowMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Theorem6

def zeroTime {R : ℝ} (hR : 0 ≤ R) : Icc (0 : ℝ) R := ⟨0, le_rfl, hR⟩

private theorem leftFilter_neBot {R : ℝ} (t : Icc (0 : ℝ) R) (ht : 0 < (t : ℝ)) :
    (𝓝[<] t).NeBot :=
  nhdsLT_neBot_of_exists_lt ⟨zeroTime (t.2.1.trans t.2.2), ht⟩

private theorem leftLim_zeroTime {R : ℝ} (hR : 0 ≤ R) (f : D R ℝ) :
    Function.leftLim f (zeroTime hR) = f (zeroTime hR) :=
  leftLim_eq_of_isBot (fun t => t.2.1)

theorem jumpSize_zeroTime {R : ℝ} (hR : 0 ≤ R) (f : D R ℝ) :
    jumpSize f (zeroTime hR) = 0 := by
  simp [jumpSize, leftLim_zeroTime]

private theorem continuousAt_zeroTime {R : ℝ} (hR : 0 ≤ R) (f : D R ℝ) :
    ContinuousAt f (zeroTime hR) := by
  apply continuousAt_iff_continuous_left'_right'.mpr
  constructor
  · change Tendsto f (𝓝[<] zeroTime hR) (𝓝 (f (zeroTime hR)))
    simpa only [leftLim_zeroTime] using
      (isCadlag f).tendsto_nhdsLT_leftLim (zeroTime hR)
  · exact (isCadlag f).isRightContinuous _

def cutPath (R : ℝ≥0) (f : D (R : ℝ) ℝ) (r : Icc (0 : ℝ) R) : D (R : ℝ) ℝ :=
  translatedStoppedCut R f (zeroTime R.coe_nonneg) r r.2.1

theorem cutPath_apply (R : ℝ≥0) (f : D (R : ℝ) ℝ) (r t : Icc (0 : ℝ) R) :
    cutPath R f r t =
      f ⟨min (t : ℝ) r, le_min t.2.1 r.2.1, (min_le_left _ _).trans t.2.2⟩ -
        f (zeroTime R.coe_nonneg) := by
  simpa only [cutPath, zeroTime, zero_add] using
    translatedStoppedCut_apply R f (zeroTime R.coe_nonneg) r
      (show zeroTime R.coe_nonneg ≤ r from r.2.1) t

theorem jumpSize_cutPath (R : ℝ≥0) (f : D (R : ℝ) ℝ) (r t : Icc (0 : ℝ) R) :
    jumpSize (cutPath R f r) t = if t ≤ r then jumpSize f t else 0 := by
  by_cases ht : (t : ℝ) = 0
  · have ht' : t = zeroTime R.coe_nonneg := Subtype.ext ht
    subst t
    simp [jumpSize_zeroTime, show zeroTime R.coe_nonneg ≤ r from r.2.1]
  have hpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
  let : (𝓝[<] t).NeBot := leftFilter_neBot t hpos
  by_cases htr : t ≤ r
  · have heq (s : Icc (0 : ℝ) R) (hs : s ≤ r) :
        cutPath R f r s = f s - f (zeroTime R.coe_nonneg) := by
      rw [cutPath_apply]
      congr 2
      exact Subtype.ext (min_eq_left hs)
    have hlim : Function.leftLim (cutPath R f r) t =
        Function.leftLim f t - f (zeroTime R.coe_nonneg) := by
      apply leftLim_eq_of_tendsto
      refine ((isCadlag f).tendsto_nhdsLT_leftLim t |>.sub tendsto_const_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (heq s (hs.le.trans htr)).symm
    rw [jumpSize, heq t htr, hlim, ite_eq_left htr, jumpSize]
    ring
  · have hrt : r < t := lt_of_not_ge htr
    have heq (s : Icc (0 : ℝ) R) (hs : r ≤ s) :
        cutPath R f r s = f r - f (zeroTime R.coe_nonneg) := by
      rw [cutPath_apply]
      congr 2
      exact Subtype.ext (min_eq_right hs)
    have hlim : Function.leftLim (cutPath R f r) t = f r - f (zeroTime R.coe_nonneg) := by
      apply leftLim_eq_of_tendsto
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(Ioi_mem_nhds hrt : Ioi r ∈ 𝓝 t) |> mem_nhdsWithin_of_mem_nhds]
        with s hs
      exact (heq s hs.le).symm
    rw [jumpSize, heq t hrt.le, hlim, sub_self, ite_eq_right htr]

theorem tendsto_cutPath (R : ℝ≥0) {u : ℕ → D (R : ℝ) ℝ} {f : D (R : ℝ) ℝ}
    (hu : Tendsto u atTop (𝓝 f)) {s : ℕ → Icc (0 : ℝ) R} {r : Icc (0 : ℝ) R}
    (hr₀ : 0 < (r : ℝ)) (hrR : (r : ℝ) < R)
    (hs : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 (r : ℝ)))
    (hr : ContinuousAt f r) :
    Tendsto (fun n => cutPath R (u n) (s n)) atTop (𝓝 (cutPath R f r)) := by
  apply tendsto_translatedStoppedCut R hu (fun _ => zeroTime R.coe_nonneg) s
    (fun n => (s n).2.1) hr₀ tendsto_const_nhds hs (continuousAt_zeroTime _ _) hr
  have h : cutPath R f r =ᶠ[𝓝 (⟨R, R.coe_nonneg, le_rfl⟩ : Icc (0 : ℝ) R)]
      fun _ => f r - f (zeroTime R.coe_nonneg) := by
    filter_upwards [Ioi_mem_nhds (show r < (⟨R, R.coe_nonneg, le_rfl⟩ : Icc (0 : ℝ) R)
      from hrR)] with t ht
    rw [cutPath_apply]
    congr 2
    exact Subtype.ext (min_eq_right ht.le)
  exact continuousAt_const.congr h.symm

theorem jumpSize_restrict (R : ℝ≥0) (f : DLoc) (t : Icc (0 : ℝ) R) :
    jumpSize (f.restrict R) t = CriticalCauchyCondensation.pathJump f ⟨t, t.2.1⟩ := by
  unfold jumpSize CriticalCauchyCondensation.pathJump
  change f.val ⟨t, t.2.1⟩ - _ = f.val ⟨t, t.2.1⟩ - _
  congr 1
  by_cases ht : (t : ℝ) = 0
  · have hbot : IsBot t := fun s => by change (t : ℝ) ≤ s; rw [ht]; exact s.2.1
    have hbot' : IsBot (⟨t, t.2.1⟩ : ℝ≥0) := fun s => by
      change (t : ℝ) ≤ s
      rw [ht]
      exact s.2
    rw [leftLim_eq_of_isBot hbot, leftLim_eq_of_isBot (f := f.val) hbot']
    rfl
  · let : (𝓝[<] t).NeBot := leftFilter_neBot t (lt_of_le_of_ne t.2.1 (Ne.symm ht))
    let inc : Icc (0 : ℝ) R → ℝ≥0 := fun s => ⟨s, s.2.1⟩
    have hc : Continuous inc := continuous_subtype_val.subtype_mk _
    apply leftLim_eq_of_tendsto
    apply (f.property.tendsto_nhdsLT_leftLim (inc t)).comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hs

theorem jumpRank_cutPath_eq_atomRank (R : ℝ≥0) (f : DLoc)
    (r : Icc (0 : ℝ) R) (i : ℕ) :
    jumpRank i (cutPath R (f.restrict R) r) = atomRank (jumpAtoms ⟨r, r.2.1⟩ f) i := by
  classical
  unfold jumpRank rank atomRank
  congr 1
  ext x
  change (0 < x ∧ (∃ e : Fin (i + 1) ↪ Icc (0 : ℝ) R,
    ∀ j, x ≤ jumpSize (cutPath R (f.restrict R) r) (e j))) ↔
    0 < x ∧ ((i + 1 : ℕ) : ℝ≥0∞) ≤ jumpAtoms ⟨r, r.2.1⟩ f (univ ×ˢ Ici x)
  apply and_congr_right
  intro hx
  let S := {t : Icc (0 : ℝ) R | x ≤ jumpSize (cutPath R (f.restrict R) r) t}
  let A := {t : ℝ≥0 // 0 < t ∧ t ≤ (⟨r, r.2.1⟩ : ℝ≥0) ∧
                         0 < CriticalCauchyCondensation.pathJump f t}
  let B : Set A := {t | x ≤ CriticalCauchyCondensation.pathJump f t.1}
  have hS (t : Icc (0 : ℝ) R) :
      t ∈ S ↔ 0 < (t : ℝ) ∧ t ≤ r ∧ x ≤ CriticalCauchyCondensation.pathJump f ⟨t, t.2.1⟩ := by
    change x ≤ jumpSize (cutPath R (f.restrict R) r) t ↔ _
    rw [jumpSize_cutPath]
    split_ifs with h
    · rw [jumpSize_restrict]
      refine ⟨fun ht => ⟨?_, h, ht⟩, fun ht => ht.2.2⟩
      by_contra! hzero
      have ht0 : t = zeroTime R.coe_nonneg := Subtype.ext (le_antisymm hzero t.2.1)
      have hz := jumpSize_zeroTime R.coe_nonneg (f.restrict R)
      rw [← ht0, jumpSize_restrict] at hz
      linarith
    · exact ⟨fun ht => (hx.not_ge ht).elim, fun ht => (h ht.2.1).elim⟩
  let e : S ≃ B :=
    { toFun := fun t =>
        let h := (hS t.1).mp t.2
        ⟨⟨⟨t.1, t.1.2.1⟩, h.1, h.2.1, hx.trans_le h.2.2⟩, h.2.2⟩
      invFun := fun u =>
        let t : Icc (0 : ℝ) R := ⟨u.1.1, u.1.1.2, u.1.2.2.1.trans r.2.2⟩
        ⟨t, (hS t).mpr ⟨u.1.2.1, u.1.2.2.1, u.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hmass : jumpAtoms ⟨r, r.2.1⟩ f (univ ×ˢ Ici x) = (S.encard : ℝ≥0∞) := by
    change (Measure.sum (fun t : A => Measure.dirac
      ((t.1 : ℝ), CriticalCauchyCondensation.pathJump f t.1))) (univ ×ˢ Ici x) = _
    rw [Measure.sum_apply _ (MeasurableSet.univ.prod measurableSet_Ici)]
    simp only [Measure.dirac_apply' _ (MeasurableSet.univ.prod measurableSet_Ici)]
    change (∑' t : A, (univ ×ˢ Ici x).indicator (fun _ => (1 : ℝ≥0∞))
      ((t.1 : ℝ), CriticalCauchyCondensation.pathJump f t.1)) = _
    have heq : (fun t : A => (univ ×ˢ Ici x).indicator (fun _ => (1 : ℝ≥0∞))
        ((t.1 : ℝ), CriticalCauchyCondensation.pathJump f t.1)) =
        B.indicator (fun _ => 1) := by
      funext t
      simp only [indicator, mem_prod, mem_univ, mem_Ici, true_and, B, Set.mem_ofPred_eq]
    rw [heq, ← tsum_subtype, ENNReal.tsum_set_one, ← ENat.card_coe_set_eq,
      ← ENat.card_congr e, ENat.card_coe_set_eq]
  rw [hmass, ← ENat.toENNReal_coe, ENat.toENNReal_le,
    Set.le_encard_iff_exists_fin_injective]
  exact ⟨fun ⟨e, he⟩ => ⟨e, he, e.injective⟩, fun ⟨g, hg, hi⟩ => ⟨⟨g, hi⟩, hg⟩⟩

end Theorem6
end CriticalCauchyCondensation

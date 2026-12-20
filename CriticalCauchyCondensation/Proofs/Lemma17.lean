module

public import CriticalCauchyCondensation.Proofs.BergerTheorem24
public import CriticalCauchyCondensation.Proofs.Lemma17.Ladder
public import CriticalCauchyCondensation.Proofs.BergerLemma43
public import CriticalCauchyCondensation.Proofs.BergerLemma73
public import CriticalCauchyCondensation.Proofs.Corollary14
public import BGW.LocallyFinite.ExcursionLaw
public import BGW.LocallyFinite.Normalization
public import BGW.StableTrees.IndexOne.ArmendarizLoulakisAux
public import BGW.StableTrees.IndexOne.BergerLocalLimit
public import BGW.StableTrees.IndexOne.ConcentrationAux

import all BGW.StableTrees.IndexOne.LadderTimesAuxCenter
import CriticalCauchyCondensation.Proofs.CauchyFunctionalLimit

/-!
# Proof of Lemma 17

The local-limit and centering inputs are Berger's Theorem 2.4, Lemma 4.3 and
Lemma 7.3.  The remaining arguments are Kemperman's formula, a discrete
Karamata tail sum, and Corollary 14(iii).
-/

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccLemma17ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccLemma17GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccLemma17MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Lemma17

open BGW.StableTrees.IndexOne.LadderTimesAux
open BGW.StableTrees.IndexOne.ArmendarizLoulakisAux

/-- The tail formulation of the index-one hypothesis follows from the local one. -/
private theorem hx_of_hxLoc (hν : HXLoc ν L) : HX ν L := by
  have hlocal : Tendsto (fun k : ℕ => ν.real {z : ℤ | z = (k : ℤ)} /
      (L k / (k : ℝ) ^ 2)) atTop (𝓝 1) := by
    simpa only [Asymptotic, Set.ofPred_eq_eq_singleton] using hν.localMass
  exact ⟨hν.skipFree, hν.integrable, hν.centered, hν.slow,
    nonstrictTail_div_local_tendsto_one ν hν.slow.pos hν.slow.measurable
      hν.slow.variation hlocal⟩

private theorem eventually_ne_zero_of_tendsto_div_one {ι : Type*} {l : Filter ι}
    {f g : ι → ℝ} (h : Tendsto (fun i => f i / g i) l (𝓝 1)) :
    ∀ᶠ i in l, g i ≠ 0 := by
  filter_upwards [h.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with i hi
  intro hzero
  simp [hzero] at hi

private theorem atTop_div_of_div_nhds_zero {f g : ℕ → ℝ}
    (h : Tendsto (fun n => f n / g n) atTop (𝓝 0))
    (hf : ∀ᶠ n in atTop, 0 < f n) (hg : ∀ᶠ n in atTop, 0 < g n) :
    Tendsto (fun n => g n / f n) atTop atTop := by
  have hp : Tendsto (fun n => f n / g n) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨h, ?_⟩
    filter_upwards [hf, hg] with n hfn hgn
    exact div_pos hfn hgn
  apply hp.inv_tendsto_nhdsGT_zero.congr'
  filter_upwards [hf] with n hn
  exact inv_div (f n) (g n)

/-- Berger's local limit at the centered endpoint `-1`. -/
private theorem walk_neg_one_asymptotic (hν : HXLoc ν L) (ha : IsNorming ν a) :
    Asymptotic atTop (fun n : ℕ => intWalkProb ν n (-1))
      (fun n => (n : ℝ) * L |b ν a n| / (b ν a n)^2) := by
  let B : ℕ → ℝ := fun n => |b ν a n|
  let x : ℕ → ℕ := fun n => ⌈B n⌉₊ - 1
  have hX := hx_of_hxLoc hν
  have hs : IsIndexOneStepLaw ν := CauchyFunctionalLimit.indexOneStepLaw hX
  have hcenter := berger_lemma73_center_proof hX ha
  have hBtop : Tendsto B atTop atTop := absCenter_atTop hs hν.centered ha
  have hAtop := hs.tendsto_scale_atTop ha
  have hba : Tendsto (fun n => b ν a n) atTop atBot := hcenter.2
  have hceil : Tendsto (fun n : ℕ => (⌈B n⌉₊ : ℝ) / B n) atTop (𝓝 1) :=
    tendsto_nat_ceil_div_atTop.comp hBtop
  have hxB : Tendsto (fun n : ℕ => (x n : ℝ) / B n) atTop (𝓝 1) := by
    have hsub := hceil.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hBtop)
    rw [sub_zero] at hsub
    apply hsub.congr'
    filter_upwards [hBtop.eventually_ge_atTop 1] with n hn
    have hB0 : 0 < B n := zero_lt_one.trans_le hn
    have hc : 1 ≤ ⌈B n⌉₊ := Nat.one_le_ceil_iff.mpr hB0
    dsimp [x]
    rw [Nat.cast_sub hc, Nat.cast_one]
    field_simp [hB0.ne']
  have hBtop' : Tendsto (fun n : ℕ => B n / a n) atTop atTop := by
    apply atTop_div_of_div_nhds_zero (a_div_absCenter hs hν.centered ha)
    exact hAtop.eventually_gt_atTop 0
    exact hBtop.eventually_gt_atTop 0
  have hxTop : Tendsto (fun n : ℕ => (x n : ℝ)) atTop atTop := by
    have hmul := hBtop.atTop_mul_pos zero_lt_one hxB
    apply hmul.congr'
    filter_upwards [hBtop.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  have hxa : Tendsto (fun n : ℕ => (x n : ℝ) / a n) atTop atTop := by
    have hmul := hBtop'.atTop_mul_pos zero_lt_one hxB
    apply hmul.congr'
    filter_upwards [hBtop.eventually_gt_atTop 0, hAtop.eventually_gt_atTop 0] with n hB ha
    field_simp [hB.ne', ha.ne']
  have hlocal := berger_theorem24_local_proof hν ha (fun n => (x n : ℤ)) (by
    simpa only [Int.cast_natCast] using hxa)
  have hLratio : Tendsto (fun n : ℕ => L (x n) / L (B n)) atTop (𝓝 1) := by
    have h := BGW.StableTrees.Attraction.TailTransfer.slow_ratio_tendsto hν.slow.measurable
      (fun y hy => (hν.slow.pos y hy).le) hν.slow.variation one_pos hBtop hxB
    apply h.congr'
    filter_upwards [hBtop.eventually_gt_atTop 0] with n hn
    rw [div_mul_cancel₀ _ hn.ne']
  have hmodel : Tendsto (fun n : ℕ =>
      ((n : ℝ) * L (x n) / (x n : ℝ)^2) /
        ((n : ℝ) * L (B n) / (b ν a n)^2)) atTop (𝓝 1) := by
    have hsquare := (hxB.inv₀ one_ne_zero).pow 2
    simp only [inv_one] at hsquare
    have hmul := hLratio.mul hsquare
    simp only [one_pow, mul_one] at hmul
    apply hmul.congr'
    filter_upwards [hBtop.eventually_gt_atTop 0, hxTop.eventually_gt_atTop 0,
      eventually_gt_atTop (0 : ℕ)] with n hB hx hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    dsimp [B, x] at *
    field_simp [hn', hB.ne', hx.ne', sq_abs (b ν a n)]
    rw [sq_abs]
  have h := hlocal.mul hmodel
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [hBtop.eventually_ge_atTop 1, hxTop.eventually_gt_atTop 0,
    hba.eventually_lt_atBot 0, eventually_gt_atTop (0 : ℕ)] with n hB hx hb hn
  have hceil0 : 1 ≤ ⌈B n⌉₊ := Nat.one_le_ceil_iff.mpr (zero_lt_one.trans_le hB)
  have hc : (⌈B n⌉₊ : ℤ) = -⌊b ν a n⌋ := by
    dsimp only [B]
    rw [Int.natCast_ceil_eq_ceil (abs_nonneg _), abs_of_neg hb, Int.ceil_neg]
  have hend : ⌊b ν a n⌋ + (x n : ℤ) = -1 := by
    dsimp [x]
    rw [Nat.cast_sub hceil0, Nat.cast_one, hc]
    omega
  rw [hend]
  dsimp [B]
  have hB0 : 0 < B n := zero_lt_one.trans_le hB
  have hLx : L (x n) ≠ 0 := (hν.slow.pos _ hx).ne'
  have hLB : L |b ν a n| ≠ 0 := (hν.slow.pos _ (by simpa only [B] using hB0)).ne'
  simp only [Int.cast_natCast]
  field_simp [hB0.ne', hx.ne', (show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne'),
    hLx, hLB, sq_abs (b ν a n)]

/-- The exact entrance estimate, by Kemperman's formula. -/
theorem entrance17_asymptotic (hν : HXLoc ν L) (ha : IsNorming ν a) :
    Asymptotic atTop (fun n : ℕ => (walkLaw ν).real {ω | ζ ω = n})
      (fun n => L |b ν a n| / (b ν a n)^2) := by
  have h := walk_neg_one_asymptotic hν ha
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [← kemperman17_real hν.skipFree n]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hn']

end Lemma17

/-- Lemma 17 (`lem:estimateslocal`). -/
theorem lemma17_entrance_asymptotics_proof (hν : HXLoc ν L) (ha : IsNorming ν a) :
    Asymptotic atTop (fun n : ℕ => (walkLaw ν).real {ω | ζ ω = n})
        (fun n => L |b ν a n| / (b ν a n)^2) ∧
    Asymptotic atTop (survivalTail ν) (fun n => n * L |b ν a n| / (b ν a n)^2) := by
  have hatom := Lemma17.entrance17_asymptotic hν ha
  exact ⟨hatom, Lemma17.survival17_asymptotic hν ha hatom⟩

/-- Lemma 17 (`lem:estimateslocal`). -/
theorem lemma17_ladder_asymptotics_proof (hν : HXLoc ν L) (ha : IsNorming ν a) :
    Asymptotic atTop (weakLadderTail ν) (fun n => ellStar L |b ν a n|) ∧
    Asymptotic atTop (fun n => ellStar L |b ν a n|) (fun n => ellStar L (a n)) := by
  exact Lemma17.ladder17_asymptotic hν ha (Lemma17.entrance17_asymptotic hν ha)

end CriticalCauchyCondensation

module

public import CriticalCauchyCondensation.Proofs.CauchyFunctionalLimit
-- The level index used to transfer Proposition 15 is private in the library module.
import all BGW.StableTrees.IndexOne.MeanderTV

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccProposition15ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccProposition15GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccProposition15MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Proposition15

private theorem eventually_weakLadderTail_pos (hν : HX ν L) :
    ∀ᶠ n : ℕ in atTop, 0 < weakLadderTail ν n := by
  let a := canonicalA ν
  have hs := CauchyFunctionalLimit.indexOneStepLaw hν
  have ha : IsNorming ν a := tendsto_mul_tail_tailQuantile ν hs
  have hW := cauchy_firstLadder_tail_asymp hs hν.centered hν.slow.pos
    hν.slow.measurable hν.slow.variation hν.tail ha
  filter_upwards [hW.eventually_const_lt (show (0 : ℝ) < 1 by norm_num)] with n hn
  exact pos_of_mul_pos_left hn (cauchyLambda_pos ν n).le

/-- The two slowly varying ladder scales have asymptotic ratio one. -/
private theorem scale_ratio (hν : HX ν L) {Λ : ℝ → ℝ}
    (htail : Asymptotic atTop (weakLadderTail ν) (fun n => 1 / Λ n)) :
    Tendsto (fun n : ℕ => Λ n / cauchyLambda ν n) atTop (𝓝 1) := by
  let a := canonicalA ν
  have hs := CauchyFunctionalLimit.indexOneStepLaw hν
  have ha : IsNorming ν a := tendsto_mul_tail_tailQuantile ν hs
  have hW := cauchy_firstLadder_tail_asymp hs hν.centered hν.slow.pos
    hν.slow.measurable hν.slow.variation hν.tail ha
  have ht : Tendsto (fun n : ℕ => weakLadderTail ν n * Λ n) atTop (𝓝 1) := by
    simpa only [Asymptotic, one_div, div_inv_eq_mul] using htail
  have h := ht.div hW one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_weakLadderTail_pos hν] with n hn
  change (weakLadderTail ν n * Λ n) / (weakLadderTail ν n * cauchyLambda ν n) =
    Λ n / cauchyLambda ν n
  field_simp [hn.ne', (cauchyLambda_pos ν n).ne']

/-- The last-ladder mass at a canonical level has limit equal to that level. -/
private theorem level_mass (hν : HX ν L) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => cauchyLambda ν (k n) / cauchyLambda ν n) atTop (𝓝 x) ∧
      Tendsto (fun n : ℕ => (walkLaw ν).real {ω | I n ω ≤ k n}) atTop (𝓝 x) := by
  classical
  let a := canonicalA ν
  have hs := CauchyFunctionalLimit.indexOneStepLaw hν
  have ha : IsNorming ν a := tendsto_mul_tail_tailQuantile ν hs
  let k := cauchyLambdaLevel ν x
  obtain ⟨hk, hko, hratio⟩ := cauchyLambdaLevel_properties hs hν.centered hν.slow.pos
    hν.slow.measurable hν.slow.variation hν.tail ha hx0 hx1
  have hle := cauchy_lastLadder_le_asymp hs hν.centered hν.slow.pos hν.slow.measurable
    hν.slow.variation hν.tail ha hk hko
  have hprod := hle.mul hratio
  rw [one_mul] at hprod
  refine ⟨k, hk, hko, hratio, ?_⟩
  apply hprod.congr'
  filter_upwards [] with n
  change ((walkLaw ν).real {ω | I n ω ≤ k n} /
    (cauchyLambda ν (k n) / cauchyLambda ν n)) *
      (cauchyLambda ν (k n) / cauchyLambda ν n) = (walkLaw ν).real {ω | I n ω ≤ k n}
  exact div_mul_cancel₀ _ (div_ne_zero (cauchyLambda_pos ν (k n)).ne'
    (cauchyLambda_pos ν n).ne')

/-- The next canonical level has asymptotically the same scale. -/
private theorem canonical_succ_ratio (hν : HX ν L) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) :
    Tendsto (fun n : ℕ => cauchyLambda ν (k n + 1) / cauchyLambda ν (k n)) atTop (𝓝 1) := by
  let a := canonicalA ν
  have hs := CauchyFunctionalLimit.indexOneStepLaw hν
  have ha : IsNorming ν a := tendsto_mul_tail_tailQuantile ν hs
  have hsv := slowlyVarying_cauchyLambda hs hν.centered hν.slow.pos hν.slow.measurable
    hν.slow.variation hν.tail ha
  have hkR : Tendsto (fun n : ℕ => (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk
  -- Adapted from `cauchyLambdaLevel_properties` in BGW's `MeanderTV.lean`.
  have hinv : Tendsto (fun n : ℕ => (k n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hkR
  have hr : Tendsto (fun n : ℕ => ((k n : ℝ) + 1) / (k n : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [hkR.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  have h := BGW.StableTrees.Attraction.TailTransfer.slow_ratio_tendsto
    (monotone_cauchyLambda ν).measurable (fun y _ => (cauchyLambda_pos ν y).le)
    hsv one_pos hkR hr
  apply h.congr'
  filter_upwards [hkR.eventually_gt_atTop 0] with n hn
  rw [div_mul_cancel₀ _ hn.ne']

set_option linter.unusedVariables false in
/-- Proposition 15 (`prop:In`). -/
theorem ladder_cdf (hν : HX ν L) {Λ : ℝ → ℝ} (hΛ : Slow Λ)
    (hc : Continuous Λ) (hm : Monotone Λ)
    (htail : Asymptotic atTop (weakLadderTail ν) (fun n => 1 / Λ n)) :
    ∀ x ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n : ℕ => (walkLaw ν).real {ω | Λ (I n ω) / Λ n ≤ x}) atTop (𝓝 x) := by
  intro x hx
  obtain ⟨hx0, hx1⟩ := hx
  have : IsProbabilityMeasure (walkLaw ν) := by
    unfold walkLaw
    infer_instance
  have hratio := scale_ratio hν htail
  have hlevel_ratio {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {y : ℝ}
      (hR : Tendsto (fun n : ℕ => cauchyLambda ν (k n) / cauchyLambda ν n) atTop (𝓝 y)) :
      Tendsto (fun n : ℕ => Λ (k n) / Λ n) atTop (𝓝 y) := by
    have hkΛ := hratio.comp hk
    have h := (hkΛ.mul hR).div hratio one_ne_zero
    simp only [one_mul, div_one, Function.comp_apply] at h
    apply h.congr'
    filter_upwards [hk.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℕ)] with n hkpos hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    change ((Λ (k n) / cauchyLambda ν (k n)) *
      (cauchyLambda ν (k n) / cauchyLambda ν n)) / (Λ n / cauchyLambda ν n) = Λ (k n) / Λ n
    field_simp [(cauchyLambda_pos ν (k n)).ne', (cauchyLambda_pos ν n).ne',
      (hΛ.pos n hnpos).ne']
  rw [tendsto_order]
  constructor
  · intro b hb
    let y := (max b 0 + x) / 2
    have hmax : max b 0 < x := max_lt hb hx0
    have hy0 : 0 < y := by dsimp [y]; linarith [le_max_right b 0]
    have hyx : y < x := by dsimp [y]; linarith
    have hy1 : y < 1 := lt_trans hyx hx1
    have hby : b < y := by dsimp [y]; linarith [le_max_left b 0]
    obtain ⟨k, hk, hko, hR, hmass⟩ := level_mass hν hy0 hy1
    have hΛk := hlevel_ratio hk hR
    filter_upwards [hmass.eventually_const_lt hby, hΛk.eventually_lt_const hyx,
      eventually_gt_atTop (0 : ℕ)] with n hmn hkn hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    apply hmn.trans_le
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    have hmono : Λ (I n ω) ≤ Λ (k n) := hm (by exact_mod_cast hω)
    have hle : Λ (I n ω) / Λ n ≤ Λ (k n) / Λ n :=
      div_le_div_of_nonneg_right hmono (hΛ.pos n hnpos).le
    exact hle.trans hkn.le
  · intro b hb
    let y := (x + min b 1) / 2
    have hmin : x < min b 1 := lt_min hb hx1
    have hy0 : 0 < y := by dsimp [y]; linarith
    have hxy : x < y := by dsimp [y]; linarith
    have hy1 : y < 1 := by dsimp [y]; linarith [min_le_right b 1]
    have hyb : y < b := by dsimp [y]; linarith [min_le_left b 1]
    obtain ⟨k, hk, hko, hR, hmass⟩ := level_mass hν hy0 hy1
    have hk1 : Tendsto (fun n => k n + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_succ (k n)) hk
    have hstep := canonical_succ_ratio hν hk
    have hR1 : Tendsto (fun n : ℕ => cauchyLambda ν (k n + 1) / cauchyLambda ν n)
        atTop (𝓝 y) := by
      have h := hstep.mul hR
      rw [one_mul] at h
      apply h.congr'
      filter_upwards [] with n
      field_simp [(cauchyLambda_pos ν (k n)).ne']
    have hR1' : Tendsto (fun n : ℕ => cauchyLambda ν ↑(k n + 1) / cauchyLambda ν n)
        atTop (𝓝 y) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hR1
    have hnext := hlevel_ratio hk1 hR1'
    have hΛk1 : Tendsto (fun n : ℕ => Λ (k n + 1) / Λ n) atTop (𝓝 y) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hnext
    filter_upwards [hmass.eventually_lt_const hyb, hΛk1.eventually_const_lt hxy,
      eventually_gt_atTop (0 : ℕ)] with n hmn hkn hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    apply lt_of_le_of_lt ?_ hmn
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    by_contra hnot
    have hkI : k n + 1 ≤ I n ω := Nat.add_one_le_iff.mpr (Nat.lt_of_not_ge hnot)
    have hmono : Λ (k n + 1) ≤ Λ (I n ω) := hm (by exact_mod_cast hkI)
    have hle : Λ (k n + 1) / Λ n ≤ Λ (I n ω) / Λ n :=
      div_le_div_of_nonneg_right hmono (hΛ.pos n hnpos).le
    exact (not_lt_of_ge (hle.trans hω)) hkn

end Proposition15

/-- Proposition 15 (`prop:In`). -/
theorem proposition15_ladder_cdf_proof (hν : HX ν L) {Λ : ℝ → ℝ} (hΛ : Slow Λ)
    (hc : Continuous Λ) (hm : Monotone Λ)
    (htail : Asymptotic atTop (weakLadderTail ν) (fun n => 1 / Λ n)) :
    ∀ x ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n : ℕ => (walkLaw ν).real {ω | Λ (I n ω) / Λ n ≤ x}) atTop (𝓝 x) :=
  Proposition15.ladder_cdf hν hΛ hc hm htail

/-- Proposition 15 (`prop:In`). -/
theorem proposition15_ladder_sublinear_proof (hν : HX ν L) :
    InProbabilityZero (fun _ => walkLaw ν) (fun n ω => (I n ω : ℝ) / n) := by
  intro ε hε
  let a := canonicalA ν
  have hs := CauchyFunctionalLimit.indexOneStepLaw hν
  have ha : IsNorming ν a := tendsto_mul_tail_tailQuantile ν hs
  have h := cauchy_lastLadder_div_tendsto_zero hs hν.centered hν.slow.pos
    hν.slow.measurable hν.slow.variation hν.tail ha hε
  apply h.congr'
  filter_upwards [] with n
  congr 2
  ext ω
  change (ε < (I n ω : ℝ) / (n : ℝ)) ↔ (ε < |(I n ω : ℝ) / (n : ℝ)|)
  rw [abs_of_nonneg (show 0 ≤ (I n ω : ℝ) / (n : ℝ) by positivity)]

end CriticalCauchyCondensation

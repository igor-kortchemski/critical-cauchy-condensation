module

public import CriticalCauchyCondensation.Defs
public import BGW.StableTrees.IndexOne.LadderTimes

import all BGW.StableTrees.IndexOne.LadderTimesAuxRegular
import all BGW.StableTrees.IndexOne.LadderTimesAuxCenter

/-! The slowly varying model entering the discrete Karamata argument in Lemma 17. -/

public section
noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccLemma17ModelListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccLemma17ModelGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccLemma17ModelMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Lemma17

open BGW.StableTrees.IndexOne.LadderTimesAux
open BGW.StableTrees.IndexOne.ArmendarizLoulakisAux

theorem integratedTail17_pos (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hsum : Summable (fun k : ℕ => L k / (k : ℝ))) (x : ℝ) :
    0 < indexOneIntegratedTail L x := by
  unfold indexOneIntegratedTail
  have hs : Summable (fun j : ℕ => L (⌊x⌋₊ + j) / ((⌊x⌋₊ + j : ℕ) : ℝ)) := by
    simpa only [Nat.cast_add, add_comm] using (summable_nat_add_iff ⌊x⌋₊).2 hsum
  refine hs.tsum_pos (fun j => ?_) 1 ?_
  · by_cases hj : ⌊x⌋₊ + j = 0
    · simp [hj]
    · exact div_nonneg (hLpos _ (by exact_mod_cast Nat.pos_of_ne_zero hj)).le
        (Nat.cast_nonneg _)
  · have hk : (0 : ℝ) < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by positivity
    exact div_pos (hLpos _ (by positivity)) hk

theorem measurable17_integratedTail (hL : Measurable L) :
    Measurable (indexOneIntegratedTail L) := by
  unfold indexOneIntegratedTail
  apply Measurable.tsum
  intro j
  have hm : Measurable (fun x : ℝ => (⌊x⌋₊ + j : ℕ)) := Nat.measurable_floor.add_const j
  have hc : Measurable (fun n : ℕ => (n : ℝ)) := Measurable.of_discrete
  simpa only [Function.comp_def, Nat.cast_add, Pi.div_def] using
    (hL.comp (hc.comp hm)).div (hc.comp hm)

private theorem slowlyVarying17_integratedTail (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0) (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1)) :
    SlowlyVarying (indexOneIntegratedTail L) := by
  have hsum := integratedTail_summable hν hLpos hLtail
  have hM := slowlyVarying_upperMean hν hmean hLpos hLmeas hLsv hLtail
  have hMJ := upperMean_div_integratedTail hν hLpos hLmeas hLsv hLtail
  intro c hc
  have hleft := hMJ.comp (tendsto_id.const_mul_atTop hc)
  have h := (hM c hc).mul (hMJ.div hleft one_ne_zero)
  simp only [div_one, mul_one, Function.comp_def, id_eq] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hcx : 0 < c * x := mul_pos hc hx
  have hM0 := (upperMean_pos hν x).ne'
  have hMc0 := (upperMean_pos hν (c * x)).ne'
  have hJ0 := (integratedTail17_pos hLpos hsum x).ne'
  have hJc0 := (integratedTail17_pos hLpos hsum (c * x)).ne'
  simp only [Pi.div_apply]
  field_simp [hM0, hMc0, hJ0, hJc0]

private theorem ratio_comp17 {F R : ℝ → ℝ} (hFmeas : Measurable F)
    (hFnn : ∀ x, 0 < x → 0 ≤ F x) (hFsv : SlowlyVarying F)
    (hRtop : Tendsto R atTop atTop) (hRreg : IsRegVaryAtTop R 1)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x => F (R (c * x)) / F (R x)) atTop (𝓝 1) := by
  have hr : Tendsto (fun x => R (c * x) / R x) atTop (𝓝 c) := by
    simpa only [Real.rpow_one] using hRreg c hc
  have h := BGW.StableTrees.Attraction.TailTransfer.slow_ratio_tendsto hFmeas hFnn hFsv hc
    hRtop hr
  apply h.congr'
  filter_upwards [hRtop.eventually_gt_atTop 0] with x hx
  rw [div_mul_cancel₀ _ hx.ne']

/-- `L(|b_x|) / ℓ*(|b_x|)^2`, extended to a regularly varying real argument. -/
noncomputable def model17 (ν : Measure ℤ) (L : ℝ → ℝ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  L (realAbsCenter ν a x) / (indexOneIntegratedTail L (realAbsCenter ν a x))^2

omit [IsProbabilityMeasure ν] in
theorem model17_pos (hν : IsIndexOneStepLaw ν) (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    {x : ℝ} (_hx : 0 < x) : 0 < model17 ν L a x := by
  have hR : 0 < realAbsCenter ν a x := zero_lt_one.trans_le (le_max_left _ _)
  exact div_pos (hLpos _ hR) (sq_pos_of_pos (integratedTail17_pos hLpos
    (integratedTail_summable hν hLpos hLtail) _))

omit [IsProbabilityMeasure ν] in
theorem model17_measurable (_hν : IsIndexOneStepLaw ν) (hLmeas : Measurable L) :
    Measurable (model17 ν L a) := by
  exact (hLmeas.comp realAbsCenter_measurable).div
    (((measurable17_integratedTail hLmeas).comp realAbsCenter_measurable).pow_const 2)

theorem model17_slowlyVarying (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0) (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    SlowlyVarying (model17 ν L a) := by
  have hJsv := slowlyVarying17_integratedTail hν hmean hLpos hLmeas hLsv hLtail
  have hJmeas := measurable17_integratedTail hLmeas
  have hRtop := realAbsCenter_atTop hν hmean ha
  have hRreg := realAbsCenter_regVary hν hmean hLpos hLmeas hLsv hLtail ha
  intro c hc
  have hLratio := ratio_comp17 hLmeas (fun x hx => (hLpos x hx).le) hLsv hRtop hRreg hc
  have hJratio := ratio_comp17 hJmeas (fun x _ => (integratedTail17_pos hLpos
    (integratedTail_summable hν hLpos hLtail) x).le) hJsv hRtop hRreg hc
  have hJinv := (hJratio.inv₀ one_ne_zero).pow 2
  simp only [inv_one] at hJinv
  have h := hLratio.mul hJinv
  simp only [one_pow, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hR : 0 < realAbsCenter ν a x := zero_lt_one.trans_le (le_max_left _ _)
  have hRc : 0 < realAbsCenter ν a (c * x) := zero_lt_one.trans_le (le_max_left _ _)
  have hJ0 := (integratedTail17_pos hLpos (integratedTail_summable hν hLpos hLtail)
    (realAbsCenter ν a x)).ne'
  have hJc0 := (integratedTail17_pos hLpos (integratedTail_summable hν hLpos hLtail)
    (realAbsCenter ν a (c * x))).ne'
  dsimp [model17]
  field_simp [(hLpos _ hR).ne', (hLpos _ hRc).ne', hJ0, hJc0]


theorem model17_nat_eq (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    (fun n : ℕ => model17 ν L a n) =ᶠ[atTop]
      (fun n : ℕ => L |b ν a n| / (ellStar L |b ν a n|)^2) := by
  filter_upwards [realAbsCenter_nat_eq hν hmean ha] with n hn
  exact congrArg (fun y => L y / (ellStar L y)^2) hn

end Lemma17
end CriticalCauchyCondensation

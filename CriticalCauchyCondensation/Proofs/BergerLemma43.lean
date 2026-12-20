module

public import CriticalCauchyCondensation.Defs
import CriticalCauchyCondensation.Proofs.CauchyFunctionalLimit

import all BGW.StableTrees.IndexOne.LadderTimesAuxCenter

/-!
# Proof of Lemma 4.3 of Berger (arXiv:1706.07924)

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
local instance cccBergerLemma43ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccBergerLemma43GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccBergerLemma43MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}

variable [IsProbabilityMeasure ν]

open BGW.StableTrees.IndexOne.LadderTimesAux

private theorem integratedTail_pos43 (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hsum : Summable (fun k : ℕ => L k / (k : ℝ))) (x : ℝ) : 0 < indexOneIntegratedTail L x := by
  unfold indexOneIntegratedTail
  have hs : Summable (fun j : ℕ => L (⌊x⌋₊ + j) / ((⌊x⌋₊ + j : ℕ) : ℝ)) := by
    simpa only [Nat.cast_add, add_comm] using (summable_nat_add_iff ⌊x⌋₊).2 hsum
  refine hs.tsum_pos (fun j => ?_) 1 ?_
  · by_cases hj : ⌊x⌋₊ + j = 0
    · simp [hj]
    · exact div_nonneg (hpos _ (by exact_mod_cast Nat.pos_of_ne_zero hj)).le
        (Nat.cast_nonneg _)
  · have hk : (0 : ℝ) < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by positivity
    exact div_pos (hpos _ (by positivity)) hk

private theorem ratio_cancel43 {ma my ja jy : ℝ}
    (hma : ma ≠ 0) (hmy : my ≠ 0) (hja : ja ≠ 0) (hjy : jy ≠ 0) :
    (my / jy) / (ma / ja) / (my / ma) = ja / jy := by
  field_simp

private theorem one_sub_sub_div43 {ma my : ℝ} (hma : ma ≠ 0) :
    1 - (ma - my) / ma = my / ma := by
  field_simp
  ring

/-- The local normalization in terms of `L`, rather than the upper tail. -/
private theorem normalized_local43 (hstep : IsIndexOneStepLaw ν) (hν : HX ν L)
    (ha : IsNorming ν a) :
    Tendsto (fun n : ℕ => (n : ℝ) * L (a n) / a n) atTop (𝓝 1) := by
  have haTop := hstep.tendsto_scale_atTop ha
  have h := ha.div (hν.tail.comp haTop) one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [haTop.eventually_gt_atTop 0] with n hn
  have hL0 := hν.slow.pos (a n) hn
  have hT0 := LadderTimesAux.rightTail_pos hstep (a n)
  dsimp only [Function.comp_def]
  simp only [Pi.div_apply]
  field_simp [hn.ne', hL0.ne', hT0.ne']

/-- The annular upper-mean estimate remains effective at the growing multiple
`n * ℓ*(a_n) / a_n`; its error is the square root of a vanishing quantity. -/
private theorem upperMean_at_integrated_scale43 (hstep : IsIndexOneStepLaw ν)
    (hν : HX ν L) (ha : IsNorming ν a) :
    Tendsto (fun n : ℕ => upperMean ν ((n : ℝ) * ellStar L (a n)) /
      upperMean ν (a n)) atTop (𝓝 1) := by
  let M : ℝ → ℝ := upperMean ν
  let J : ℝ → ℝ := ellStar L
  let y : ℕ → ℝ := fun n => (n : ℝ) * J (a n)
  have hpos := hν.slow.pos
  have hmeas := hν.slow.measurable
  have hsv := hν.slow.variation
  have htail := hν.tail
  have haTop := hstep.tendsto_scale_atTop ha
  have hsum := LadderTimesAux.integratedTail_summable hstep hpos htail
  have hJpos (x : ℝ) : 0 < J x := integratedTail_pos43 hpos hsum x
  have hMpos (x : ℝ) : 0 < M x := LadderTimesAux.upperMean_pos hstep x
  have hMJ : Tendsto (fun x : ℝ => M x / J x) atTop (𝓝 1) :=
    LadderTimesAux.upperMean_div_integratedTail hstep hpos hmeas hsv htail
  have hMJa := hMJ.comp haTop
  have hLJ := (LadderTimesAux.local_div_integratedTail hstep hpos hmeas hsv htail).comp haTop
  have hnL := normalized_local43 hstep hν ha
  have haNL : Tendsto (fun n : ℕ => a n / ((n : ℝ) * L (a n))) atTop (𝓝 1) := by
    have h := hnL.inv₀ one_ne_zero
    simpa only [inv_one, inv_div] using h
  have hay : Tendsto (fun n : ℕ => a n / y n) atTop (𝓝 0) := by
    have h := haNL.mul hLJ
    rw [one_mul] at h
    apply h.congr'
    filter_upwards [haTop.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hn hn0
    have hn0' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
    have hJ0 := hJpos (a n)
    have hL0 := hpos _ hn
    dsimp only [y]
    simp only [Function.comp_apply, J]
    change a n / ((n : ℝ) * L (a n)) * (L (a n) / ellStar L (a n)) =
      a n / ((n : ℝ) * ellStar L (a n))
    field_simp [hn0', hn.ne', hJ0.ne', hL0.ne']
  have hypos : ∀ᶠ n in atTop, 0 < y n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_pos (by exact_mod_cast hn) (hJpos _)
  have hayle : ∀ᶠ n in atTop, a n ≤ y n := by
    filter_upwards [hay.eventually (Iio_mem_nhds zero_lt_one), hypos] with n hn hyn
    exact ((div_lt_one hyn).1 hn).le
  have hyTop : Tendsto y atTop atTop :=
    tendsto_atTop_mono' atTop hayle haTop
  have hJM : Tendsto (fun x : ℝ => J x / M x) atTop (𝓝 1) := by
    simpa only [inv_one, inv_div] using hMJ.inv₀ one_ne_zero
  have hr : Tendsto (fun n : ℕ => a n * J (a n) /
      ((n : ℝ) * (M (a n)) ^ 2)) atTop (𝓝 0) := by
    have hprod := (haNL.mul hLJ).mul ((hJM.comp haTop).mul (hJM.comp haTop))
    simp only [one_mul, mul_one] at hprod
    apply hprod.congr'
    filter_upwards [haTop.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hn hn0
    have hn0' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
    have hL0 := hpos _ hn
    have hJ0 := hJpos (a n)
    have hM0 := hMpos (a n)
    simp only [Function.comp_apply, J]
    change a n / ((n : ℝ) * L (a n)) * (L (a n) / ellStar L (a n)) *
      ((ellStar L (a n) / M (a n)) * (ellStar L (a n) / M (a n))) =
        a n * ellStar L (a n) / ((n : ℝ) * (M (a n)) ^ 2)
    field_simp [hn0', hn.ne', hL0.ne', hJ0.ne', hM0.ne']
  have hstrict := hstep.tendsto_rescaled_strictTail ha one_pos
  simp only [one_mul, div_one] at hstrict
  obtain ⟨C, A, hC, hA, hAnn⟩ := hstep.truncMean_sub_le_annular
  have hlim : Tendsto (fun n : ℕ => (C * (a n * ν.real {z : ℤ | a n < (z : ℝ)}) *
      Real.sqrt (y n / a n)) / M (a n)) atTop (𝓝 0) := by
    have h := (hstrict.mul hr.sqrt).const_mul C
    simp only [Real.sqrt_zero, mul_zero] at h
    apply h.congr'
    filter_upwards [haTop.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hn hn0
    have hn0' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
    have hM0 := hMpos (a n)
    have hsq : Real.sqrt (a n * J (a n) / ((n : ℝ) * (M (a n)) ^ 2)) =
        Real.sqrt (a n * J (a n) / (n : ℝ)) / M (a n) := by
      rw [Real.sqrt_div (mul_nonneg hn.le (hJpos _).le),
        Real.sqrt_div (mul_nonneg hn.le (hJpos _).le),
        Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hM0.le, div_div]
    have hsqrt : (n : ℝ) * Real.sqrt (a n * J (a n) / (n : ℝ)) =
        a n * Real.sqrt (y n / a n) := by
      dsimp only [y]
      rw [show a n * J (a n) / (n : ℝ) =
        (a n / (n : ℝ)) ^ 2 * ((n : ℝ) * J (a n) / a n) by
          field_simp [hn0', hn.ne']]
      rw [Real.sqrt_mul (sq_nonneg (a n / (n : ℝ))),
        Real.sqrt_sq (div_nonneg hn.le (by positivity))]
      field_simp [hn0']
    rw [hsq]
    dsimp only [y] at hsqrt ⊢
    field_simp [hn0', hn.ne', hM0.ne']
    calc
      (n : ℝ) * ν.real {z : ℤ | a n < (z : ℝ)} *
          Real.sqrt (a n * J (a n) * (n : ℝ)⁻¹) =
        ν.real {z : ℤ | a n < (z : ℝ)} *
          ((n : ℝ) * Real.sqrt (a n * J (a n) / (n : ℝ))) := by
            rw [div_eq_mul_inv]
            ring
      _ = ν.real {z : ℤ | a n < (z : ℝ)} *
          (a n * Real.sqrt ((n : ℝ) * J (a n) / a n)) := by rw [hsqrt]
      _ = a n * ν.real {z : ℤ | a n < (z : ℝ)} *
          Real.sqrt ((n : ℝ) * J (a n) / a n) := by
            simp only [div_eq_mul_inv]
            ring
  have hdiff : Tendsto (fun n : ℕ => (M (a n) - M (y n)) / M (a n)) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ hlim
    · filter_upwards [hayle] with n hn
      exact div_nonneg (sub_nonneg.mpr (LadderTimesAux.upperMean_antitone hstep hn)) (hMpos _).le
    · filter_upwards [haTop.eventually_ge_atTop A, hayle] with n hn hny
      have ha1 := hA.trans hn
      have h := hAnn (a n) (y n) hn hny
      rw [LadderTimesAux.truncMean_eq_neg_upperMean hstep hν.centered ha1,
        LadderTimesAux.truncMean_eq_neg_upperMean hstep hν.centered (ha1.trans hny),
        neg_sub_neg] at h
      exact div_le_div_of_nonneg_right h (hMpos _).le
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff
  rw [sub_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun n => by
    change 1 - (M (a n) - M (y n)) / M (a n) = M (y n) / M (a n)
    exact one_sub_sub_div43 (hMpos (a n)).ne'

/-- Berger, Lemma 4.3. -/
theorem berger_lemma43_integrated_tail_proof (hν : HX ν L) (ha : IsNorming ν a) :
    Asymptotic atTop (fun n => ellStar L (a n)) (fun n => ellStar L (n * ellStar L (a n))) ∧
    Asymptotic atTop (fun n => ellStar L (a n)) (fun n => ellStar L |b ν a n|) := by
  let M : ℝ → ℝ := upperMean ν
  let J : ℝ → ℝ := ellStar L
  let y : ℕ → ℝ := fun n => (n : ℝ) * J (a n)
  let B : ℕ → ℝ := LadderTimesAux.absCenter ν a
  have hstep := CauchyFunctionalLimit.indexOneStepLaw hν
  have hpos := hν.slow.pos
  have hmeas := hν.slow.measurable
  have hsv := hν.slow.variation
  have htail := hν.tail
  have haTop := hstep.tendsto_scale_atTop ha
  have hsum := LadderTimesAux.integratedTail_summable hstep hpos htail
  have hJpos (x : ℝ) : 0 < J x := integratedTail_pos43 hpos hsum x
  have hMpos (x : ℝ) : 0 < M x := LadderTimesAux.upperMean_pos hstep x
  have hMJ : Tendsto (fun x : ℝ => M x / J x) atTop (𝓝 1) :=
    LadderTimesAux.upperMean_div_integratedTail hstep hpos hmeas hsv htail
  have hMJa := hMJ.comp haTop
  have hnorm := normalized_local43 hstep hν ha
  have hLJ := (LadderTimesAux.local_div_integratedTail hstep hpos hmeas hsv htail).comp haTop
  have haNL : Tendsto (fun n : ℕ => a n / ((n : ℝ) * L (a n))) atTop (𝓝 1) := by
    simpa only [inv_one, inv_div] using hnorm.inv₀ one_ne_zero
  have hay : Tendsto (fun n : ℕ => a n / y n) atTop (𝓝 0) := by
    have h := haNL.mul hLJ
    rw [one_mul] at h
    apply h.congr'
    filter_upwards [haTop.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hn hn0
    have hn0' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
    have hL0 := hpos _ hn
    have hJ0 := hJpos (a n)
    dsimp only [y]
    simp only [Function.comp_apply, J]
    change a n / ((n : ℝ) * L (a n)) * (L (a n) / ellStar L (a n)) =
      a n / ((n : ℝ) * ellStar L (a n))
    field_simp [hn0', hn.ne', hJ0.ne', hL0.ne']
  have hypos : ∀ᶠ n in atTop, 0 < y n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_pos (by exact_mod_cast hn) (hJpos _)
  have hayle : ∀ᶠ n in atTop, a n ≤ y n := by
    filter_upwards [hay.eventually (Iio_mem_nhds zero_lt_one), hypos] with n hn hyn
    exact ((div_lt_one hyn).1 hn).le
  have hyTop : Tendsto y atTop atTop := tendsto_atTop_mono' atTop hayle haTop
  have hMy := upperMean_at_integrated_scale43 hstep hν ha
  have hfirst : Asymptotic atTop (fun n => J (a n)) (fun n => J (y n)) := by
    have h := (hMJ.comp hyTop).div hMJa one_ne_zero |>.div hMy one_ne_zero
    simp only [div_one] at h
    apply h.congr'
    filter_upwards [] with n
    simp only [Pi.div_apply, Function.comp_apply]
    change (M (y n) / J (y n)) / (M (a n) / J (a n)) /
      (M (y n) / M (a n)) = J (a n) / J (y n)
    exact ratio_cancel43 (hMpos (a n)).ne' (hMpos (y n)).ne'
      (hJpos (a n)).ne' (hJpos (y n)).ne'
  have hBTop : Tendsto B atTop atTop := LadderTimesAux.absCenter_atTop hstep hν.centered ha
  have hMB := LadderTimesAux.upperMean_at_absCenter hstep hν.centered ha
  have hsecond : Asymptotic atTop (fun n => J (a n)) (fun n => J (B n)) := by
    have h := (hMJ.comp hBTop).div hMJa one_ne_zero |>.div hMB one_ne_zero
    simp only [div_one] at h
    apply h.congr'
    filter_upwards [] with n
    simp only [Pi.div_apply, Function.comp_apply]
    change (M (B n) / J (B n)) / (M (a n) / J (a n)) /
      (M (B n) / M (a n)) = J (a n) / J (B n)
    exact ratio_cancel43 (hMpos (a n)).ne' (hMpos (B n)).ne'
      (hJpos (a n)).ne' (hJpos (B n)).ne'
  exact ⟨hfirst, hsecond⟩

end CriticalCauchyCondensation

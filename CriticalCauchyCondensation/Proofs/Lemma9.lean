module

public import CriticalCauchyCondensation.Defs
public import BGW.StableTrees.SurvivalRegularity
import BGW.Analysis.RegularVariation.SlowVariation
import BGW.LocallyFinite.ForestHeight
import BGW.StableTrees.SurvivalDynamics

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccLemma9ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccLemma9GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccLemma9MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

open BGW.StableTrees.Survival BGW.LocallyFinite

private theorem sq_mul_offspringTail_tendsto_atTop (hμ : Hμ μ L) :
    Tendsto (fun m : ℕ => (m : ℝ) ^ 2 * μ.toMeasure.real (Ici m)) atTop atTop := by
  have hslow := SlowVariation.slow_rpow_mul_tendsto_atTop hμ.slow.measurable
    (fun x hx => (hμ.slow.pos x hx).le) hμ.slow.variation (ε := 1) zero_lt_one
  have hlin : Tendsto (fun m : ℕ => (m : ℝ) * L m) atTop atTop := by
    simpa only [Function.comp_def, Real.rpow_one] using hslow.comp tendsto_natCast_atTop_atTop
  have hhalf : ∀ᶠ m : ℕ in atTop, (1 / 2 : ℝ) <
      μ.toMeasure.real (Ici m) / (L m / m) := by
    exact hμ.tail.eventually (Ioi_mem_nhds (by norm_num))
  apply tendsto_atTop_mono' atTop (f₁ := fun m : ℕ => (1 / 2 : ℝ) * ((m : ℝ) * L m))
  · filter_upwards [hhalf, eventually_gt_atTop (0 : ℕ)] with m hratio hm
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have h := (lt_div_iff₀ (div_pos (hμ.slow.pos _ hm') hm')).mp hratio
    have h' : L m / 2 < μ.toMeasure.real (Ici m) * m := by
      apply (div_lt_iff₀ hm').mp
      calc
        (L m / 2) / (m : ℝ) = (1 / 2) * (L m / m) := by ring
        _ < _ := h
    calc
      (1 / 2 : ℝ) * ((m : ℝ) * L m) = (m : ℝ) * (L m / 2) := by ring
      _ ≤ (m : ℝ) * (μ.toMeasure.real (Ici m) * m) :=
        mul_le_mul_of_nonneg_left h'.le hm'.le
      _ = _ := by ring
  · exact hlin.const_mul_atTop (by norm_num)

theorem Lemma9.offspringTail_le_defect (hc : IsCritical μ) {u : ℝ}
    (hu : u ∈ Icc 0 1) {m : ℕ} (hm : 2 ≤ (m : ℝ) * u) :
    μ.toMeasure.real (Ici m) ≤ offspringDefect μ u := by
  have hg (k : ℕ) : 0 ≤ (1 - u) ^ k - 1 + (k : ℝ) * u := by
    have h := one_add_mul_sub_le_pow (a := 1 - u) (by linarith [hu.2]) k
    linarith
  have hw : Summable (fun k : ℕ => ((k : ℝ≥0∞) * μ k).toReal) := by
    apply ENNReal.summable_toReal
    rw [hc]
    exact ENNReal.one_ne_top
  have hs : Summable (fun k : ℕ => (μ k).toReal * ((1 - u) ^ k - 1 + (k : ℝ) * u)) := by
    apply Summable.of_nonneg_of_le (fun k => mul_nonneg ENNReal.toReal_nonneg (hg k)) _ hw
    intro k
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_comm (k : ℝ) (μ k).toReal]
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    have hpow := pow_le_one₀ (sub_nonneg.mpr hu.2) (show 1 - u ≤ 1 by linarith [hu.1])
      (n := k)
    have hku := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) k) hu.2
    linarith
  rw [offspringDefect_eq_tsum μ hc hu.1 hu.2, Measure.real, PMF.toMeasure_apply_eq_tsum,
    ENNReal.tsum_toReal_eq (fun k => ne_top_of_le_ne_top (μ.apply_ne_top k)
      (indicator_apply_le (fun _ => le_rfl)))]
  apply Summable.tsum_le_tsum _ _ hs
  · intro k
    by_cases hk : m ≤ k
    · have hku := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk : (m : ℝ) ≤ k) hu.1
      have hp := pow_nonneg (sub_nonneg.mpr hu.2) k
      simp only [indicator_of_mem (show k ∈ Ici m from hk)]
      exact le_mul_of_one_le_right ENNReal.toReal_nonneg (by linarith)
    · simp only [indicator_of_notMem (show k ∉ Ici m from hk), ENNReal.toReal_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (hg k)
  · apply ENNReal.summable_toReal
    rw [← PMF.toMeasure_apply_eq_tsum]
    exact measure_ne_top _ _

-- The contribution from offspring counts above 2/u suffices for the quadratic bound.
private theorem eventually_defect_ge_mul_sq (hμ : Hμ μ L) {q : ℕ → ℝ}
    (hq : Tendsto q atTop (𝓝 0)) (hqpos : ∀ n, 0 < q n) (hqle : ∀ n, q n ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ n in atTop, C * (q n) ^ 2 ≤ offspringDefect μ (q n) := by
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((sq_mul_offspringTail_tendsto_atTop hμ).eventually_ge_atTop (9 * C))
  have hsmall : ∀ᶠ n in atTop, q n < 2 / ((M : ℝ) + 1) :=
    hq.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hsmall] with n hn
  let m := ⌈2 / q n⌉₊
  have hml : 2 / q n ≤ (m : ℝ) := Nat.le_ceil _
  have hmu : (m : ℝ) < 2 / q n + 1 := Nat.ceil_lt_add_one (div_nonneg (by norm_num) (hqpos n).le)
  have hprod : 2 ≤ (m : ℝ) * q n := (div_le_iff₀ (hqpos n)).mp hml
  have hMle : M ≤ m := by
    have h := (lt_div_iff₀ (show 0 < (M : ℝ) + 1 by positivity)).mp hn
    have h' : (M : ℝ) + 1 < 2 / q n :=
      (lt_div_iff₀ (hqpos n)).2 (by simpa only [mul_comm] using h)
    exact_mod_cast (show (M : ℝ) ≤ m by linarith)
  have hprod' : (m : ℝ) * q n ≤ 3 := by
    have h := mul_lt_mul_of_pos_right hmu (hqpos n)
    rw [add_mul, div_mul_cancel₀ _ (hqpos n).ne', one_mul] at h
    linarith [hqle n]
  have hmpos : 0 < (m : ℝ) := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h (hqpos n).le]
  have hsq : (m : ℝ) ^ 2 * (q n) ^ 2 ≤ 9 := by
    rw [← mul_pow]
    nlinarith [mul_nonneg (sub_nonneg.mpr hprod') (show 0 ≤ (m : ℝ) * q n + 3 by positivity)]
  have hb : (m : ℝ) ^ 2 * (C * (q n) ^ 2) ≤ (m : ℝ) ^ 2 * μ.toMeasure.real (Ici m) := by
    calc
      _ = C * ((m : ℝ) ^ 2 * (q n) ^ 2) := by ring
      _ ≤ C * 9 := mul_le_mul_of_nonneg_left hsq hC
      _ ≤ _ := by simpa only [mul_comm C] using hM m hMle
  exact (le_of_mul_le_mul_left hb (sq_pos_of_pos hmpos)).trans
    (Lemma9.offspringTail_le_defect hμ.critical ⟨(hqpos n).le, hqle n⟩ hprod)

private theorem survival_mul_tendsto_zero (hμ : Hμ μ L) (hne : μ 1 ≠ 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * survivalProb μ n) atTop (𝓝 0) := by
  let q := survivalProb μ
  have hqpos := survivalProb_pos hμ.critical hne
  have hqle (n : ℕ) : q n ≤ 1 := (survivalProb_mem_Icc μ n).2
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := 4 / ε
  have hC : 0 < C := div_pos (by norm_num) hε
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (eventually_defect_ge_mul_sq hμ (tendsto_survivalProb_zero hμ.critical hne) hqpos hqle hC.le)
  have hstep (n : ℕ) (hn : N ≤ n) : (q n)⁻¹ + C ≤ (q (n + 1))⁻¹ := by
    have hden := mul_pos (hqpos n) (hqpos (n + 1))
    have hmono := antitone_survivalProb μ (Nat.le_succ n)
    have hbound : C * (q n * q (n + 1)) ≤ q n - q (n + 1) := by
      rw [survivalProb_sub_succ]
      exact (mul_le_mul_of_nonneg_left
        (by rw [pow_two]; exact mul_le_mul_of_nonneg_left hmono (hqpos n).le) hC.le).trans (hN n hn)
    have h := (le_div_iff₀ hden).2 hbound
    rw [sub_div, div_mul_cancel_left₀ (hqpos n).ne',
      div_mul_cancel_right₀ (hqpos (n + 1)).ne'] at h
    linarith
  have hlinear (k : ℕ) : C * (k : ℝ) ≤ (q (N + k))⁻¹ := by
    induction k with
    | zero => simpa using inv_nonneg.mpr (hqpos N).le
    | succ k ih =>
        rw [Nat.cast_succ, mul_add, mul_one]
        exact (add_le_add ih le_rfl).trans (hstep (N + k) (Nat.le_add_right N k))
  filter_upwards [eventually_ge_atTop (2 * N)] with n hn
  have hNn : N ≤ n := by omega
  have hlin : C * ((n - N : ℕ) : ℝ) ≤ (q n)⁻¹ := by
    simpa only [Nat.add_sub_of_le hNn] using hlinear (n - N)
  have hhalf : (n : ℝ) ≤ 2 * ((n - N : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2 * (n - N) by omega)
  have hb : C * ((n : ℝ) * q n) ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hhalf hC.le) (hqpos n).le
    have h' := mul_le_mul_of_nonneg_right hlin (hqpos n).le
    rw [inv_mul_cancel₀ (hqpos n).ne'] at h'
    nlinarith
  have hsmall := (le_div_iff₀ hC).2 (show (n : ℝ) * q n * C ≤ 2 by simpa [mul_comm C] using hb)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (hqpos n).le)]
  apply hsmall.trans_lt
  apply (div_lt_iff₀ hC).2
  dsimp [C]
  rw [mul_div_cancel₀ _ hε.ne']
  norm_num

theorem Lemma9.treeLaw_height_eq_survival (hc : IsCritical μ) (hne : μ 1 ≠ 1) (n : ℕ) :
    (treeLaw μ).real {t | n ≤ t.treeHeight} = survivalProb μ n := by
  have hcrit : ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure ≤ 1 := by
    rw [lintegral_countable']
    simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using hc.le
  have hne' : μ.toMeasure {1} ≠ 1 := by
    simpa only [PMF.toMeasure_apply_singleton μ 1 (measurableSet_singleton 1)] using hne
  have hfin := bienaymeLaw_finiteVertices_eq_one μ.toMeasure hcrit hne'
  have hae : ∀ᵐ t ∂bienaymeLaw μ.toMeasure, FiniteVertices t :=
    (mem_ae_iff_prob_eq_one measurableSet_finiteVertices).2 hfin
  rw [treeLaw, survivalProb, Measure.real, Measure.real,
    Measure.map_apply measurable_finiteTreeOrLeaf (by exact trivial)]
  congr 1
  apply measure_congr
  filter_upwards [hae] with t ht
  obtain ⟨s, rfl⟩ : t ∈ range PlaneTree.toLocallyFinite := by
    simpa only [range_toLocallyFinite, mem_ofPred_eq] using ht
  apply propext
  change (n ≤ (finiteTreeOrLeaf s.toLocallyFinite).treeHeight) ↔
    s.toLocallyFinite ∉ extinctBy n
  rw [finiteTreeOrLeaf_toLocallyFinite, toLocallyFinite_mem_extinctBy_iff, not_lt]

/-- Lemma 9 (`lem:HeightBGW`). -/
theorem lemma9_height_tail_proof (hμ : Hμ μ L) :
    Tendsto (fun n : ℕ => (n : ℝ) * (treeLaw μ).real {t | n ≤ t.treeHeight})
      atTop (𝓝 0) := by
  have hne : μ 1 ≠ 1 := by
    intro h
    have hone : μ.toMeasure ({1} : Set ℕ) = 1 := by
      simpa only [PMF.toMeasure_apply_singleton μ 1 (measurableSet_singleton 1)] using h
    obtain ⟨m, hm, htail⟩ :=
      ((eventually_ge_atTop (2 : ℕ)).and
        ((sq_mul_offspringTail_tendsto_atTop hμ).eventually_ge_atTop 1)).exists
    have hnull : μ.toMeasure (Ici m) = 0 := by
      apply measure_mono_null (t := ({1} : Set ℕ)ᶜ)
      · intro k hk hk1
        have hkm : m ≤ k := hk
        have he : k = 1 := mem_singleton_iff.mp hk1
        omega
      · exact (prob_compl_eq_zero_iff (measurableSet_singleton 1)).2 hone
    norm_num [Measure.real, hnull] at htail
  simpa only [Lemma9.treeLaw_height_eq_survival hμ.critical hne] using survival_mul_tendsto_zero hμ hne

end CriticalCauchyCondensation

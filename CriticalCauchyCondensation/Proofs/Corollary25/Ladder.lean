module

public import CriticalCauchyCondensation.Proofs.Proposition15
public import BGW.StableTrees.IndexOne.LadderTimes

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccCorollary25LadderListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccCorollary25LadderGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccCorollary25LadderMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation
namespace Corollary25

variable {ν : Measure ℤ} {L : ℝ → ℝ}
variable [IsProbabilityMeasure ν]

private theorem weakTail_pos (hν : HX ν L) (k : ℕ) : 0 < weakLadderTail ν k := by
  let a := canonicalA ν
  have hs := CauchyFunctionalLimit.indexOneStepLaw hν
  have ha : IsNorming ν a := tendsto_mul_tail_tailQuantile ν hs
  have hW := cauchy_firstLadder_tail_asymp hs hν.centered hν.slow.pos
    hν.slow.measurable hν.slow.variation hν.tail ha
  have hev : ∀ᶠ n : ℕ in atTop, 0 < weakLadderTail ν n := by
    filter_upwards [hW.eventually_const_lt zero_lt_one] with n hn
    exact pos_of_mul_pos_left hn (cauchyLambda_pos ν n).le
  obtain ⟨j, hj, hjk⟩ := (hev.and (eventually_ge_atTop k)).exists
  exact hj.trans_le (antitone_weakLadderTail ν hjk)

theorem ladderScale_pos (hν : HX ν L) (x : ℝ) : 0 < ladderScale ν x :=
  one_div_pos.mpr (weakTail_pos hν _)

private theorem ladder_tail_asymptotic (hν : HX ν L) :
    Asymptotic atTop (weakLadderTail ν) (fun n => 1 / cauchyLambda ν n) := by
  let a := canonicalA ν
  have hs := CauchyFunctionalLimit.indexOneStepLaw hν
  have ha : IsNorming ν a := tendsto_mul_tail_tailQuantile ν hs
  simpa only [Asymptotic, div_eq_mul_inv, one_mul, inv_inv] using
    cauchy_firstLadder_tail_asymp hs hν.centered hν.slow.pos hν.slow.measurable
      hν.slow.variation hν.tail ha

private theorem cauchyLambda_succ_ratio (hν : HX ν L) :
    Tendsto (fun n : ℕ => cauchyLambda ν (n + 1 : ℕ) / cauchyLambda ν n) atTop (𝓝 1) := by
  let a := canonicalA ν
  have hs := CauchyFunctionalLimit.indexOneStepLaw hν
  have ha : IsNorming ν a := tendsto_mul_tail_tailQuantile ν hs
  have hΛ := slowlyVarying_cauchyLambda hs hν.centered hν.slow.pos hν.slow.measurable
    hν.slow.variation hν.tail ha
  have hsucc : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have h := (tendsto_natCast_div_add_atTop (𝕜 := ℝ) 1).inv₀ one_ne_zero
    simpa only [inv_div, inv_one, Nat.cast_add, Nat.cast_one] using h
  have h := BGW.StableTrees.Attraction.TailTransfer.slow_ratio_tendsto
    (monotone_cauchyLambda ν).measurable (fun y _ => (cauchyLambda_pos ν y).le)
    hΛ one_pos tendsto_natCast_atTop_atTop hsucc
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

/-- The discrete ladder scale of the statement is asymptotic to `cauchyLambda`. -/
private theorem ladderScale_ratio (hν : HX ν L) :
    Tendsto (fun n : ℕ => ladderScale ν n / cauchyLambda ν n) atTop (𝓝 1) := by
  have hW := ladder_tail_asymptotic hν
  have hW' := hW.comp (tendsto_sub_atTop_nat 1)
  have hs := cauchyLambda_succ_ratio hν
  have hs' := hs.comp (tendsto_sub_atTop_nat 1)
  have hprod := hW'.mul hs'
  rw [one_mul] at hprod
  have hinv := hprod.inv₀ one_ne_zero
  have hinv1 : Tendsto (fun x =>
      (((fun i => weakLadderTail ν i / (fun n => 1 / cauchyLambda ν n) i) ∘ fun a => a - 1) x *
        ((fun n => cauchyLambda ν (n + 1 : ℕ) / cauchyLambda ν n) ∘ fun a => a - 1) x)⁻¹)
      atTop (𝓝 1) := by simpa only [inv_one] using hinv
  apply hinv1.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [Function.comp_apply]
  have hsub : n - 1 + 1 = n := by omega
  rw [hsub]
  simp only [ladderScale, Nat.floor_natCast]
  field_simp [(weakTail_pos hν (n - 1)).ne', (cauchyLambda_pos ν (n - 1 : ℕ)).ne',
    (cauchyLambda_pos ν n).ne']
  exact div_self (cauchyLambda_pos ν (n - 1 : ℕ)).ne'

private theorem base_ladder_cdf (hν : HX ν L) :
    ∀ x ∈ Ioo (0 : ℝ) 1, Tendsto (fun n : ℕ => (walkLaw ν).real
      {ω | cauchyLambda ν (I n ω) / cauchyLambda ν n ≤ x}) atTop (𝓝 x) := by
  let a := canonicalA ν
  have hs := CauchyFunctionalLimit.indexOneStepLaw hν
  have ha : IsNorming ν a := tendsto_mul_tail_tailQuantile ν hs
  have hΛ : Slow (cauchyLambda ν) :=
    ⟨fun x _ => cauchyLambda_pos ν x, (monotone_cauchyLambda ν).measurable,
      slowlyVarying_cauchyLambda hs hν.centered hν.slow.pos hν.slow.measurable
        hν.slow.variation hν.tail ha⟩
  exact proposition15_ladder_cdf_proof hν hΛ (continuous_cauchyLambda ν)
    (monotone_cauchyLambda ν) (ladder_tail_asymptotic hν)

/-- The normalized last-ladder index tends to infinity in probability. -/
private theorem small_index_mass (hν : HX ν L) (K : ℕ) :
    Tendsto (fun n : ℕ => (walkLaw ν).real {ω | I n ω < K}) atTop (𝓝 0) := by
  let : IsProbabilityMeasure (walkLaw ν) := by unfold walkLaw; infer_instance
  have htop := (tendsto_cauchyLambda_atTop (CauchyFunctionalLimit.indexOneStepLaw hν)
    hν.centered).comp tendsto_natCast_atTop_atTop
  rw [tendsto_order]
  constructor
  · intro b hb
    exact Eventually.of_forall fun _ => hb.trans_le measureReal_nonneg
  · intro b hb
    let y := min b 1 / 2
    have hy0 : 0 < y := by dsimp [y]; positivity
    have hy1 : y < 1 := by dsimp [y]; linarith [min_le_right b 1]
    have hyb : y < b := by dsimp [y]; linarith [min_le_left b 1]
    filter_upwards [(base_ladder_cdf hν y ⟨hy0, hy1⟩).eventually_lt_const hyb,
      htop.eventually_gt_atTop (cauchyLambda ν K / y),
      eventually_gt_atTop (0 : ℕ)] with n hm hn hn'
    apply (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans_lt hm
    change cauchyLambda ν (I n ω) / cauchyLambda ν n ≤ y
    have hIK : I n ω ≤ K := Nat.le_of_lt hω
    have hnum : cauchyLambda ν (I n ω) ≤ cauchyLambda ν K :=
      monotone_cauchyLambda ν (by exact_mod_cast hIK)
    have hden : cauchyLambda ν K / cauchyLambda ν n < y :=
      (div_lt_iff₀ (cauchyLambda_pos ν n)).mpr (by
        change cauchyLambda ν K / y < cauchyLambda ν n at hn
        have hh := (div_lt_iff₀ hy0).mp hn
        nlinarith)
    exact ((div_le_div_of_nonneg_right hnum (cauchyLambda_pos ν n).le).trans_lt hden).le

private theorem scale_neighborhood (hν : HX ν L) {Q : ℝ} (hQ : 1 < Q) :
    ∃ δ > 0, ∃ K : ℕ, (1 + δ) / (1 - δ) = Q ∧
      δ < 1 ∧ ∀ k ≥ K, 1 - δ < ladderScale ν k / cauchyLambda ν k ∧
        ladderScale ν k / cauchyLambda ν k < 1 + δ := by
  let δ := (Q - 1) / (Q + 1)
  have hQ0 : 0 < Q + 1 := by linarith
  have hδ0 : 0 < δ := div_pos (by linarith) hQ0
  have hδ1 : δ < 1 := (div_lt_one hQ0).mpr (by linarith)
  have hden : 1 - δ ≠ 0 := by linarith
  have hval : (1 + δ) / (1 - δ) = Q := by
    field_simp [hden]
    dsimp [δ]
    field_simp [hQ0.ne']
    ring
  have hlo : 1 - δ < 1 := by linarith
  have hhi : 1 < 1 + δ := by linarith
  have hev := (ladderScale_ratio hν).eventually (Ioo_mem_nhds hlo hhi)
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  exact ⟨δ, hδ0, K, hval, hδ1, hK⟩

private theorem div_lt_of_neighborhood {q p δ Q : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hval : (1 + δ) / (1 - δ) = Q) (hp : 1 - δ < p) (hq : q < 1 + δ) :
    q / p < Q := by
  have hp0 : 0 < p := by linarith
  calc
    q / p < (1 + δ) / p := div_lt_div_of_pos_right hq hp0
    _ ≤ (1 + δ) / (1 - δ) := div_le_div_of_nonneg_left (by linarith) (by linarith) hp.le
    _ = Q := hval

private theorem inv_div_lt_of_neighborhood {q p δ Q : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hQ : 1 < Q) (hval : (1 + δ) / (1 - δ) = Q)
    (hp0 : 0 < p) (hq : 1 - δ < q) (hp : p < 1 + δ) : Q⁻¹ < q / p := by
  have hq0 : 0 < q := by linarith
  have hr : p / q < Q := div_lt_of_neighborhood hδ hδ1 hval hq hp
  have h := (div_lt_iff₀ hq0).mp hr
  have hmul : Q⁻¹ * p < q := by
    calc
      Q⁻¹ * p < Q⁻¹ * (Q * q) :=
        mul_lt_mul_of_pos_left h (inv_pos.mpr (by linarith))
      _ = q := by field_simp [show Q ≠ 0 by linarith]
  exact (lt_div_iff₀ hp0).mpr hmul

private theorem discrete_div_cauchy_eq (hν : HX ν L) (n : ℕ) (ω : Increments) :
    ladderScale ν (I n ω) / ladderScale ν n =
      (cauchyLambda ν (I n ω) / cauchyLambda ν n) *
        ((ladderScale ν (I n ω) / cauchyLambda ν (I n ω)) /
          (ladderScale ν n / cauchyLambda ν n)) := by
  field_simp [(ladderScale_pos hν n).ne', (ladderScale_pos hν (I n ω)).ne',
    (cauchyLambda_pos ν n).ne', (cauchyLambda_pos ν (I n ω)).ne']

/-- The successive discrete ladder scales have ratio one. -/
theorem ladderScale_pred_ratio (hν : HX ν L) :
    Tendsto (fun n : ℕ => ladderScale ν (n - 1 : ℕ) / ladderScale ν n) atTop (𝓝 1) := by
  have hforward := (cauchyLambda_succ_ratio hν).comp (tendsto_sub_atTop_nat 1)
  have hback := hforward.inv₀ one_ne_zero
  have hΛ' : Tendsto (fun n : ℕ => cauchyLambda ν (n - 1 : ℕ) /
      cauchyLambda ν ((n - 1) + 1 : ℕ)) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, inv_div, inv_one, Nat.cast_add, Nat.cast_one] using hback
  have hΛ : Tendsto (fun n : ℕ => cauchyLambda ν (n - 1 : ℕ) / cauchyLambda ν n)
      atTop (𝓝 1) := by
    apply hΛ'.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [Nat.sub_add_cancel hn]
  have hshift := (ladderScale_ratio hν).comp (tendsto_sub_atTop_nat 1)
  have hprod := (hshift.mul hΛ).div (ladderScale_ratio hν) one_ne_zero
  simp only [one_mul, div_one] at hprod
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [Function.comp_apply]
  change ((ladderScale ν (n - 1 : ℕ) / cauchyLambda ν (n - 1 : ℕ)) *
    (cauchyLambda ν (n - 1 : ℕ) / cauchyLambda ν n)) /
    (ladderScale ν n / cauchyLambda ν n) = ladderScale ν (n - 1 : ℕ) / ladderScale ν n
  field_simp [(ladderScale_pos hν n).ne', (ladderScale_pos hν (n - 1 : ℕ)).ne',
    (cauchyLambda_pos ν n).ne', (cauchyLambda_pos ν (n - 1 : ℕ)).ne']
  exact mul_div_cancel_right₀ _ (cauchyLambda_pos ν (n - 1 : ℕ)).ne'

/-- The discrete ladder scale of the statement, adapted from the companion tail-index argument. -/
theorem ladder_cdf_discrete (hν : HX ν L) :
    ∀ x ∈ Ioo (0 : ℝ) 1, Tendsto (fun n : ℕ => (walkLaw ν).real
      {ω | ladderScale ν (I n ω) / ladderScale ν n ≤ x}) atTop (𝓝 x) := by
  let : IsProbabilityMeasure (walkLaw ν) := by unfold walkLaw; infer_instance
  intro x hx
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨hx0, hx1⟩ := hx
    let y := (max b 0 + x) / 2
    have hmax : max b 0 < x := max_lt hb hx0
    have hy0 : 0 < y := by dsimp [y]; linarith [le_max_right b 0]
    have hyx : y < x := by dsimp [y]; linarith
    have hy1 : y < 1 := hyx.trans hx1
    have hby : b < y := by dsimp [y]; linarith [le_max_left b 0]
    let Q := (1 + x / y) / 2
    have hxy : 1 < x / y := (one_lt_div hy0).mpr hyx
    have hQ : 1 < Q := by dsimp [Q]; linarith
    have hQx : Q < x / y := by dsimp [Q]; linarith
    have hyQx : y * Q < x := by
      have hh := (lt_div_iff₀ hy0).mp hQx
      nlinarith
    obtain ⟨δ, hδ, K, hval, hδ1, hK⟩ := scale_neighborhood hν hQ
    have hdiff := (base_ladder_cdf hν y ⟨hy0, hy1⟩).sub (small_index_mass hν K)
    rw [sub_zero] at hdiff
    filter_upwards [hdiff.eventually_const_lt hby, eventually_ge_atTop K] with n hm hn
    have hsub : {ω | cauchyLambda ν (I n ω) / cauchyLambda ν n ≤ y} ⊆
        {ω | ladderScale ν (I n ω) / ladderScale ν n ≤ x} ∪ {ω | I n ω < K} := by
      intro ω hω
      by_cases hbad : I n ω < K
      · exact Or.inr hbad
      · apply Or.inl
        change ladderScale ν (I n ω) / ladderScale ν n ≤ x
        have hqI := hK (I n ω) (Nat.le_of_not_gt hbad)
        have hqn := hK n hn
        have hr := div_lt_of_neighborhood hδ hδ1 hval hqn.1 hqI.2
        rw [discrete_div_cauchy_eq hν]
        calc
          _ ≤ y * Q := mul_le_mul hω hr.le
            (div_nonneg (div_nonneg (ladderScale_pos hν _).le (cauchyLambda_pos ν _).le)
              (div_nonneg (ladderScale_pos hν _).le (cauchyLambda_pos ν _).le)) hy0.le
          _ ≤ x := hyQx.le
    have hm' := (measureReal_mono (μ := walkLaw ν) hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    linarith
  · intro b hb
    obtain ⟨hx0, hx1⟩ := hx
    let y := (x + min b 1) / 2
    have hmin : x < min b 1 := lt_min hb hx1
    have hy0 : 0 < y := by dsimp [y]; linarith
    have hxy : x < y := by dsimp [y]; linarith
    have hy1 : y < 1 := by dsimp [y]; linarith [min_le_right b 1]
    have hyb : y < b := by dsimp [y]; linarith [min_le_left b 1]
    let Q := (1 + y / x) / 2
    have hyx : 1 < y / x := (one_lt_div hx0).mpr hxy
    have hQ : 1 < Q := by dsimp [Q]; linarith
    have hQy : Q < y / x := by dsimp [Q]; linarith
    have hxQy : x * Q < y := by
      have hh := (lt_div_iff₀ hx0).mp hQy
      nlinarith
    obtain ⟨δ, hδ, K, hval, hδ1, hK⟩ := scale_neighborhood hν hQ
    have hsum := (base_ladder_cdf hν y ⟨hy0, hy1⟩).add (small_index_mass hν K)
    rw [add_zero] at hsum
    filter_upwards [hsum.eventually_lt_const hyb, eventually_ge_atTop K] with n hm hn
    have hsub : {ω | ladderScale ν (I n ω) / ladderScale ν n ≤ x} ⊆
        {ω | cauchyLambda ν (I n ω) / cauchyLambda ν n ≤ y} ∪ {ω | I n ω < K} := by
      intro ω hω
      by_cases hbad : I n ω < K
      · exact Or.inr hbad
      · apply Or.inl
        change cauchyLambda ν (I n ω) / cauchyLambda ν n ≤ y
        have hqI := hK (I n ω) (Nat.le_of_not_gt hbad)
        have hqn := hK n hn
        have hr := inv_div_lt_of_neighborhood hδ hδ1 hQ hval
          (div_pos (ladderScale_pos hν _) (cauchyLambda_pos ν _)) hqI.1 hqn.2
        have hRp : 0 < (ladderScale ν (I n ω) / cauchyLambda ν (I n ω)) /
            (ladderScale ν n / cauchyLambda ν n) :=
          div_pos (div_pos (ladderScale_pos hν _) (cauchyLambda_pos ν _))
            (div_pos (ladderScale_pos hν _) (cauchyLambda_pos ν _))
        have heq := discrete_div_cauchy_eq hν n ω
        have hA : cauchyLambda ν (I n ω) / cauchyLambda ν n =
            (ladderScale ν (I n ω) / ladderScale ν n) /
              ((ladderScale ν (I n ω) / cauchyLambda ν (I n ω)) /
                (ladderScale ν n / cauchyLambda ν n)) := by
          calc
            _ = ((cauchyLambda ν (I n ω) / cauchyLambda ν n) *
                ((ladderScale ν (I n ω) / cauchyLambda ν (I n ω)) /
                  (ladderScale ν n / cauchyLambda ν n))) /
                ((ladderScale ν (I n ω) / cauchyLambda ν (I n ω)) /
                  (ladderScale ν n / cauchyLambda ν n)) :=
              (mul_div_cancel_right₀ _ hRp.ne').symm
            _ = _ := by rw [← heq]
        rw [hA]
        have hlt : (ladderScale ν (I n ω) / ladderScale ν n) /
            ((ladderScale ν (I n ω) / cauchyLambda ν (I n ω)) /
              (ladderScale ν n / cauchyLambda ν n)) < x * Q := by
          calc
            _ ≤ x / ((ladderScale ν (I n ω) / cauchyLambda ν (I n ω)) /
                (ladderScale ν n / cauchyLambda ν n)) :=
              div_le_div_of_nonneg_right hω hRp.le
            _ < x / Q⁻¹ := div_lt_div_of_pos_left hx0 (inv_pos.mpr (by linarith)) hr
            _ = x * Q := by field_simp [show Q ≠ 0 by linarith]
        exact hlt.le.trans hxQy.le
    have hm' := (measureReal_mono (μ := walkLaw ν) hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    linarith

end Corollary25
end CriticalCauchyCondensation

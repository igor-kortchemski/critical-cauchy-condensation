module

public import CriticalCauchyCondensation.Proofs.Corollary25.Ladder
public import CriticalCauchyCondensation.Proofs.Corollary25.Transfer
public import CriticalCauchyCondensation.Proofs.Corollary25.Reverse

/-!
# Proof of Corollary 25

The finite-count transport follows Proposition 8 and the cycle lemma. The final
limits use Proposition 15, Theorem 21 and Corollary 22, following `cor:U-local`.
-/

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccCorollary25ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccCorollary25GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccCorollary25MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation
namespace Corollary25

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

open BGW.StableTrees.Attraction (integrable_stepLaw mean_stepLaw stepLaw_lt_neg_one)
open BGW.StableTrees.Attraction.TailTransfer (slow_ratio_tendsto)

private theorem step_atom (μ : PMF ℕ) (k : ℕ) :
    stepLaw μ {(k : ℤ) - 1} = μ k := by
  rw [stepLaw, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    ← PMF.toMeasure_apply_singleton μ k (measurableSet_singleton _)]
  congr 1
  ext j
  simp

set_option maxHeartbeats 800000 in
private theorem hxLoc_of_offspring (hμ : HμLoc μ L) : HXLoc (stepLaw μ) L := by
  refine ⟨stepLaw_lt_neg_one μ, integrable_stepLaw hμ.critical, mean_stepLaw hμ.critical,
    hμ.slow, ?_⟩
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    refine ((tendsto_inv_atTop_zero.comp hn).const_add 1).congr' ?_ |>.trans_eq (by norm_num)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp only [Function.comp_apply]
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
  have hL := slow_ratio_tendsto hμ.slow.measurable (fun x hx => (hμ.slow.pos x hx).le)
    hμ.slow.variation one_pos hn hr
  have hs : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have H := (((hμ.localMass.comp hs).mul hL).div (hr.pow 2) (by norm_num))
  simp only [one_mul, one_pow, div_one] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn'
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn'
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hatom := step_atom μ (n + 1)
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hatom
  change _ = (stepLaw μ).real {(n : ℤ)} / (L n / (n : ℝ)^2)
  rw [Measure.real, hatom]
  dsimp only [Function.comp_apply]
  change (((μ (n + 1)).toReal / (L ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ)) ^ 2) *
    (L (((n : ℝ) + 1) / n * n) / L n)) / (((n : ℝ) + 1) / n) ^ 2) =
      (μ (n + 1)).toReal / (L n / (n : ℝ) ^ 2)
  rw [div_mul_cancel₀ _ hn0.ne', Nat.cast_add, Nat.cast_one]
  field_simp [hn0.ne', h1.ne', (hμ.slow.pos _ hn0).ne', (hμ.slow.pos _ h1).ne']

private theorem hx_of_offspringLoc (hμ : HμLoc μ L) : HX (stepLaw μ) L := by
  let h := hxLoc_of_offspring hμ
  refine ⟨h.skipFree, h.integrable, h.centered, h.slow, ?_⟩
  have hlocal : Tendsto (fun k : ℕ => (stepLaw μ).real {z : ℤ | z = (k : ℤ)} /
      (L k / (k : ℝ) ^ 2)) atTop (𝓝 1) := by
    simpa only [Asymptotic, Set.ofPred_eq_eq_singleton] using h.localMass
  exact nonstrictTail_div_local_tendsto_one (stepLaw μ) h.slow.pos h.slow.measurable
    h.slow.variation hlocal

private theorem tree_tendsto_of_vz (hν : HXLoc (stepLaw μ) L)
    (F : ℕ → Set ℕ) (y : ℝ)
    (h : Tendsto (fun n => (walkLaw (stepLaw μ)).real {ω | Vz n ω ∈ F n}) atTop (𝓝 y)) :
    Tendsto (fun n => (treeExact μ n).real {t | Ustar t ∈ F n}) atTop (𝓝 y) := by
  let : IsProbabilityMeasure (stepLaw μ) := inferInstance
  have htv := theorem21_excursion_tv_proof hν
  have hdist : Tendsto (fun n => dist ((treeExact μ n).real {t | Ustar t ∈ F n})
      ((walkLaw (stepLaw μ)).real {ω | Vz n ω ∈ F n})) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ htv
    exact Eventually.of_forall fun n => tree_vz_dist_le μ n (F n)
  exact h.congr_dist (by simpa only [dist_comm] using hdist)

private theorem vz_tendsto_of_hat (hν : HXLoc ν L) (F : ℕ → Set ℕ) (y : ℝ)
    (h : Tendsto (fun n => (walkLaw ν).real {ω | hatI n ω ∈ F n}) atTop (𝓝 y)) :
    Tendsto (fun n => (walkLaw ν).real {ω | Vz n ω ∈ F n}) atTop (𝓝 y) := by
  let _ : IsProbabilityMeasure (walkLaw ν) := isProbabilityMeasure_walkLaw_proof
  have hbad : Tendsto (fun n => (walkLaw ν).real (uniqueForcedJump n)ᶜ) atTop (𝓝 0) := by
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub (corollary22_forced_jump_proof hν)
    rw [sub_self] at hh
    apply hh.congr'
    filter_upwards [] with n
    rw [measureReal_compl (by
      have he : uniqueForcedJump n = ⋂ i : Fin (n - 1), {ω | ω i < -1 - W ω (n - 1)} := by
        ext ω
        simp [uniqueForcedJump, Fin.forall_iff]
      rw [he]
      exact MeasurableSet.iInter fun i =>
        measurableSet_lt (measurable_pi_apply i.val) (measurable_const.sub (measurable_walkPath _)))]
    rw [probReal_univ]
  have hdist : Tendsto (fun n => dist ((walkLaw ν).real {ω | Vz n ω ∈ F n})
      ((walkLaw ν).real {ω | hatI n ω ∈ F n})) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hbad
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact vz_hatI_dist_le hν hn (F n)
  apply h.congr_dist
  simpa only [dist_comm] using hdist

/-- The reversed index CDF with the fixed denominator `n`. -/
private theorem hat_cdf (hν : HX ν L) (x : ℝ) (hx : x ∈ Ioo 0 1) :
    Tendsto (fun n : ℕ => (walkLaw ν).real
      {ω | ladderScale ν (hatI n ω) / ladderScale ν n ≤ x}) atTop (𝓝 x) := by
  obtain ⟨hx0, hx1⟩ := hx
  let P := walkLaw ν
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_walkLaw_proof
  have hratio := ladderScale_pred_ratio hν
  rw [tendsto_order]
  constructor
  · intro b hb
    let y := (max b 0 + x) / 2
    have hmax : max b 0 < x := max_lt hb hx0
    have hy0 : 0 < y := by dsimp [y]; linarith [le_max_right b 0]
    have hyx : y < x := by dsimp [y]; linarith
    have hy1 : y < 1 := hyx.trans hx1
    have hby : b < y := by dsimp [y]; linarith [le_max_left b 0]
    let q := (1 + x / y) / 2
    have hq : q < x / y := by dsimp [q]; linarith [(one_lt_div hy0).mpr hyx]
    have hq0 : 1 < q := by dsimp [q]; linarith [(one_lt_div hy0).mpr hyx]
    have hyq : y * q < x := by
      have hh := (lt_div_iff₀ hy0).mp hq
      nlinarith
    have hbase := (ladder_cdf_discrete hν y ⟨hy0, hy1⟩).comp (tendsto_sub_atTop_nat 1)
    filter_upwards [hbase.eventually_const_lt hby, hratio.eventually_lt_const hq0,
      eventually_gt_atTop (1 : ℕ)] with n hm hr hn
    have hsub : {ω | ladderScale ν (I (n - 1) ω) /
        ladderScale ν (n - 1 : ℕ) ≤ y} ⊆
        {ω | ladderScale ν (I (n - 1) ω) / ladderScale ν n ≤ x} := by
      intro ω hω
      change ladderScale ν (I (n - 1) ω) / ladderScale ν (n - 1 : ℕ) ≤ y at hω
      change ladderScale ν (I (n - 1) ω) / ladderScale ν n ≤ x
      have hr0 : 0 < ladderScale ν (n - 1 : ℕ) / ladderScale ν n :=
        div_pos (ladderScale_pos hν _) (ladderScale_pos hν _)
      have heq : ladderScale ν (I (n - 1) ω) / ladderScale ν n =
          (ladderScale ν (I (n - 1) ω) / ladderScale ν (n - 1 : ℕ)) *
            (ladderScale ν (n - 1 : ℕ) / ladderScale ν n) := by
        field_simp [(ladderScale_pos hν n).ne', (ladderScale_pos hν (n - 1 : ℕ)).ne']
        rw [mul_div_cancel_right₀ _ (ladderScale_pos hν (n - 1 : ℕ)).ne']
      rw [heq]
      apply le_of_lt
      calc
        _ ≤ y * (ladderScale ν (n - 1 : ℕ) / ladderScale ν n) :=
          mul_le_mul_of_nonneg_right hω hr0.le
        _ < y * q := mul_lt_mul_of_pos_left hr hy0
        _ < x := hyq
    calc
      b < P.real {ω | ladderScale ν (I (n - 1) ω) /
          ladderScale ν (n - 1 : ℕ) ≤ y} := hm
      _ ≤ P.real {ω | ladderScale ν (I (n - 1) ω) / ladderScale ν n ≤ x} :=
        measureReal_mono hsub (measure_ne_top _ _)
      _ = P.real {ω | ladderScale ν (hatI n ω) / ladderScale ν n ≤ x} := by
        symm
        exact real_hatI_event hn {k | ladderScale ν k / ladderScale ν n ≤ x}
  · intro b hb
    let y := (x + min b 1) / 2
    have hmin : x < min b 1 := lt_min hb hx1
    have hy0 : 0 < y := by dsimp [y]; linarith
    have hxy : x < y := by dsimp [y]; linarith
    have hy1 : y < 1 := by dsimp [y]; linarith [min_le_right b 1]
    have hyb : y < b := by dsimp [y]; linarith [min_le_left b 1]
    let q := (1 + x / y) / 2
    have hq0 : 0 < q := by dsimp [q]; positivity
    have hq1 : q < 1 := by dsimp [q]; linarith [(div_lt_one hy0).mpr hxy]
    have hqxy : x / y < q := by dsimp [q]; linarith [(div_lt_one hy0).mpr hxy]
    have hxq : x / q < y := by
      rw [div_lt_iff₀ hq0]
      have hh : x < q * y := (div_lt_iff₀ hy0).mp hqxy
      nlinarith
    have hbase := (ladder_cdf_discrete hν y ⟨hy0, hy1⟩).comp (tendsto_sub_atTop_nat 1)
    filter_upwards [hbase.eventually_lt_const hyb, hratio.eventually_const_lt hq1,
      eventually_gt_atTop (1 : ℕ)] with n hm hq hn
    have hsub : {ω | ladderScale ν (I (n - 1) ω) / ladderScale ν n ≤ x} ⊆
        {ω | ladderScale ν (I (n - 1) ω) /
          ladderScale ν (n - 1 : ℕ) ≤ y} := by
      intro ω hω
      change ladderScale ν (I (n - 1) ω) / ladderScale ν n ≤ x at hω
      change ladderScale ν (I (n - 1) ω) / ladderScale ν (n - 1 : ℕ) ≤ y
      have hr0 : 0 < ladderScale ν (n - 1 : ℕ) / ladderScale ν n :=
        div_pos (ladderScale_pos hν _) (ladderScale_pos hν _)
      have heq : ladderScale ν (I (n - 1) ω) / ladderScale ν (n - 1 : ℕ) =
          (ladderScale ν (I (n - 1) ω) / ladderScale ν n) /
            (ladderScale ν (n - 1 : ℕ) / ladderScale ν n) := by
        field_simp [(ladderScale_pos hν n).ne', (ladderScale_pos hν (n - 1 : ℕ)).ne']
      rw [heq]
      apply le_of_lt
      calc
        _ ≤ x / (ladderScale ν (n - 1 : ℕ) / ladderScale ν n) :=
          div_le_div_of_nonneg_right hω hr0.le
        _ < x / q := div_lt_div_of_pos_left hx0 hq0 hq
        _ < y := hxq
    calc
      P.real {ω | ladderScale ν (hatI n ω) / ladderScale ν n ≤ x} =
          P.real {ω | ladderScale ν (I (n - 1) ω) / ladderScale ν n ≤ x} := by
        exact real_hatI_event hn {k | ladderScale ν k / ladderScale ν n ≤ x}
      _ ≤ P.real {ω | ladderScale ν (I (n - 1) ω) /
          ladderScale ν (n - 1 : ℕ) ≤ y} := measureReal_mono hsub (measure_ne_top _ _)
      _ < b := hm

/-- The reversed index is sublinear in probability. -/
private theorem hat_sublinear (hν : HX ν L) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (walkLaw ν).real
      {ω | ε < |(hatI n ω : ℝ) / n|}) atTop (𝓝 0) := by
  let P := walkLaw ν
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_walkLaw_proof
  have hbase := (proposition15_ladder_sublinear_proof hν (ε / 2) (by positivity)).comp
    (tendsto_sub_atTop_nat 1)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hbase
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hr0 : 0 ≤ ((n - 1 : ℕ) : ℝ) / n :=
    div_nonneg (Nat.cast_nonneg _) hn0.le
  have hrhi : ((n - 1 : ℕ) : ℝ) / n ≤ 1 := by
    exact (div_le_one hn0).mpr (by exact_mod_cast Nat.sub_le n 1)
  have hsub : {ω | ε < |(I (n - 1) ω : ℝ) / n|} ⊆
      {ω | ε / 2 < |(I (n - 1) ω : ℝ) / (n - 1 : ℕ)|} := by
    intro ω hω
    change ε < |(I (n - 1) ω : ℝ) / n| at hω
    change ε / 2 < |(I (n - 1) ω : ℝ) / (n - 1 : ℕ)|
    have hnumerator : 0 ≤ (I (n - 1) ω : ℝ) := Nat.cast_nonneg _
    have hbase0 : 0 ≤ (I (n - 1) ω : ℝ) / (n - 1 : ℕ) :=
      div_nonneg hnumerator hn1.le
    rw [abs_of_nonneg (div_nonneg hnumerator hn0.le)] at hω
    rw [abs_of_nonneg hbase0]
    have heq : (I (n - 1) ω : ℝ) / n =
        ((I (n - 1) ω : ℝ) / (n - 1 : ℕ)) * (((n - 1 : ℕ) : ℝ) / n) := by
      field_simp [hn0.ne', hn1.ne']
    rw [heq] at hω
    by_contra! hb
    have hbound := mul_le_mul hb hrhi hr0 (by positivity : 0 ≤ ε / 2)
    linarith
  calc
    P.real {ω | ε < |(hatI n ω : ℝ) / n|} =
        P.real {ω | ε < |(I (n - 1) ω : ℝ) / n|} := by
      exact real_hatI_event (by omega) {k | ε < |(k : ℝ) / n|}
    _ ≤ P.real {ω | ε / 2 < |(I (n - 1) ω : ℝ) / (n - 1 : ℕ)|} :=
      measureReal_mono hsub (measure_ne_top _ _)

private theorem vz_cdf (hν : HXLoc ν L) (hX : HX ν L) (x : ℝ) (hx : x ∈ Ioo 0 1) :
    Tendsto (fun n : ℕ => (walkLaw ν).real
      {ω | ladderScale ν (Vz n ω) / ladderScale ν n ≤ x}) atTop (𝓝 x) := by
  let F : ℕ → Set ℕ := fun n => {k | ladderScale ν k / ladderScale ν n ≤ x}
  exact vz_tendsto_of_hat hν F x (hat_cdf hX x hx)

private theorem vz_sublinear (hν : HXLoc ν L) (hX : HX ν L) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (walkLaw ν).real {ω | ε < |(Vz n ω : ℝ) / n|}) atTop (𝓝 0) := by
  let F : ℕ → Set ℕ := fun n => {k | ε < |(k : ℝ) / n|}
  exact vz_tendsto_of_hat hν F 0 (hat_sublinear hX ε hε)

end Corollary25

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

/-- Corollary 25 (`cor:U-local`). -/
theorem corollary25_index_cdf_proof (hμ : HμLoc μ L) :
    ∀ x ∈ Ioo (0 : ℝ) 1, Tendsto (fun n : ℕ => (treeExact μ n).real
      {t | ladderScale (stepLaw μ) (Ustar t) / ladderScale (stepLaw μ) n ≤ x}) atTop (𝓝 x) := by
  intro x hx
  let hloc := Corollary25.hxLoc_of_offspring hμ
  let hX := Corollary25.hx_of_offspringLoc hμ
  let F : ℕ → Set ℕ := fun n => {k | ladderScale (stepLaw μ) k / ladderScale (stepLaw μ) n ≤ x}
  exact Corollary25.tree_tendsto_of_vz hloc F x (Corollary25.vz_cdf hloc hX x hx)

/-- Corollary 25 (`cor:U-local`). -/
theorem corollary25_index_sublinear_proof (hμ : HμLoc μ L) :
    InProbabilityZero (treeExact μ) (fun n t => (Ustar t : ℝ) / n) := by
  intro ε hε
  let hloc := Corollary25.hxLoc_of_offspring hμ
  let hX := Corollary25.hx_of_offspringLoc hμ
  let F : ℕ → Set ℕ := fun n => {k | ε < |(k : ℝ) / n|}
  have htree := Corollary25.tree_tendsto_of_vz hloc F 0 (Corollary25.vz_sublinear hloc hX ε hε)
  simpa only [F, Set.mem_ofPred_eq] using htree

end CriticalCauchyCondensation

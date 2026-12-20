module

public import CriticalCauchyCondensation.Defs
import CriticalCauchyCondensation.Proofs.DarlingTheorem41
import CriticalCauchyCondensation.Proofs.CauchyFunctionalLimit
import BGW.StableTrees.IndexOne.LadderTimes
import BGW.Probability.ExponentialRace
import Mathlib.MeasureTheory.Measure.Portmanteau

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccProposition16ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccProposition16GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccProposition16MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}

variable [IsProbabilityMeasure ν]

open BGW.LocallyFinite.NongenericHeight

local instance walkProbability (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (walkLaw ν) := by
  unfold walkLaw
  infer_instance

private theorem next_epoch_le (ω : Increments) (i n : ℕ) :
    T ω (i + 1) ≤ (n : ℕ∞) ↔
      ∃ k l : ℕ, T ω i = k ∧ k < l ∧ l ≤ n ∧ W ω k ≤ W ω l := by
  let S : Set ℕ∞ := {j | ∃ k l : ℕ, (k : ℕ∞) = T ω i ∧ (l : ℕ∞) = j ∧
    k < l ∧ W ω k ≤ W ω l}
  change sInf S ≤ _ ↔ _
  constructor
  · intro hn
    have hne : S.Nonempty := by
      rcases S.eq_empty_or_nonempty with h | h
      · simp [h] at hn
      · exact h
    obtain ⟨k, l, hk, hl, hkl, hW⟩ := csInf_mem hne
    exact ⟨k, l, hk.symm, hkl, ENat.natCast_le_natCast.mp (hl.le.trans hn), hW⟩
  · rintro ⟨k, l, hk, hkl, hln, hW⟩
    exact (sInf_le (show (l : ℕ∞) ∈ S from ⟨k, l, hk.symm, rfl, hkl, hW⟩)).trans
      (ENat.natCast_le_natCast.mpr hln)

private theorem epoch_mono (ω : Increments) : Monotone (T ω) := by
  apply monotone_nat_of_le_succ
  intro i
  apply le_sInf
  rintro _ ⟨k, l, hk, rfl, hkl, _⟩
  rw [← hk]
  exact_mod_cast hkl.le

open Classical in
private theorem count_succ (ω : Increments) (n : ℕ) :
    recordCount ω (n + 1) =
      if weakRecord ω (n + 1) then recordCount ω n + 1 else recordCount ω n := by
  classical
  by_cases h : weakRecord ω (n + 1)
  · simp [recordCount, Finset.range_add_one, Finset.filter_insert, h]
  · simp [recordCount, Finset.range_add_one, Finset.filter_insert, h]

-- The epoch at the count attains the prefix maximum, and its successor exceeds the cutoff.
private theorem count_epoch (ω : Increments) (n : ℕ) :
    ∃ k ≤ n, T ω (recordCount ω n) = k ∧ (∀ j ≤ n, W ω j ≤ W ω k) ∧
      ¬ T ω (recordCount ω n + 1) ≤ (n : ℕ∞) := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, by simp [recordCount, T], ?_, ?_⟩
    · simp
    · rw [next_epoch_le]
      rintro ⟨k, l, _, hkl, hl, _⟩
      omega
  | succ n ih =>
    obtain ⟨k, hk, hTk, hmax, hnext⟩ := ih
    classical
    rw [count_succ]
    by_cases h : weakRecord ω (n + 1)
    · rw [ite_eq_left h]
      have hbound : T ω (recordCount ω n + 1) ≤ ((n + 1 : ℕ) : ℕ∞) :=
        (next_epoch_le ω _ _).mpr ⟨k, n + 1, hTk, by omega, le_rfl, h k (by omega)⟩
      have heq : T ω (recordCount ω n + 1) = ((n + 1 : ℕ) : ℕ∞) := by
        obtain ⟨i, hi⟩ := ENat.ne_top_iff_exists.mp
          (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hbound)
        have hi' : i ≤ n + 1 := ENat.natCast_le_natCast.mp (hi.symm ▸ hbound)
        have hin : ¬ i ≤ n := fun hle => hnext (hi ▸ ENat.natCast_le_natCast.mpr hle)
        rw [← hi, show i = n + 1 by omega]
      refine ⟨n + 1, le_rfl, heq, h, ?_⟩
      intro hb
      obtain ⟨i, l, hi, hil, hln, _⟩ := (next_epoch_le ω _ _).mp hb
      have : i = n + 1 := ENat.natCast_inj.mp (hi.symm.trans heq)
      omega
    · rw [ite_eq_right h]
      have hlt : W ω (n + 1) < W ω k := by
        by_contra! hle
        apply h
        intro j hj
        rcases eq_or_lt_of_le hj with rfl | hj
        · exact le_rfl
        · exact (hmax j (by omega)).trans hle
      refine ⟨k, by omega, hTk, ?_, ?_⟩
      · intro j hj
        rcases eq_or_lt_of_le hj with rfl | hj
        · exact hlt.le
        · exact hmax j (by omega)
      · intro hb
        obtain ⟨i, l, hi, hil, hln, hW⟩ := (next_epoch_le ω _ _).mp hb
        have hik : i = k := ENat.natCast_inj.mp (hi.symm.trans hTk)
        rcases eq_or_lt_of_le hln with rfl | hln
        · exact hlt.not_ge (hik ▸ hW)
        · exact hnext ((next_epoch_le ω _ _).mpr ⟨i, l, hi, hil, by omega, hW⟩)

private theorem epoch_le_iff (ω : Increments) (i n : ℕ) :
    T ω i ≤ (n : ℕ∞) ↔ i ≤ recordCount ω n := by
  obtain ⟨k, hk, he, _, hnext⟩ := count_epoch ω n
  exact ⟨fun h => le_of_not_gt fun hi => hnext ((epoch_mono ω hi).trans h),
    fun hi => (epoch_mono ω hi).trans (he ▸ ENat.natCast_le_natCast.mpr hk)⟩

-- Adapted from the finite record-count measurability proof in NongenericHeightAuxRenewal.
private theorem measurable_count (n : ℕ) : Measurable (H n) := by
  classical
  let E (k : ℕ) : Set Increments := {ω | weakRecord ω (k + 1)}
  have hE (k : ℕ) : MeasurableSet (E k) := by
    have he : E k = ⋂ (i : ℕ) (_ : i ≤ k + 1), {ω | W ω i ≤ W ω (k + 1)} := by
      ext ω
      simp [E, weakRecord]
    rw [he]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_walkPath _) (measurable_walkPath _)
  have he (ω : Increments) : recordCount ω n = ∑ i ∈ Finset.range n,
      (E i).indicator (fun _ => (1 : ℕ)) ω := by
    simp only [recordCount, Finset.card_filter, Set.indicator_apply, E, Set.mem_ofPred_eq]
  unfold H
  simp_rw [he]
  exact (Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (hE i)).add_const 1

private theorem tail_pos_zero (hν : HX ν L) :
    (∀ n, 0 < weakLadderTail ν n) ∧ Tendsto (weakLadderTail ν) atTop (𝓝 0) := by
  have hs := CauchyFunctionalLimit.indexOneStepLaw hν
  have ha : IsNorming ν (canonicalA ν) := tendsto_mul_tail_tailQuantile ν hs
  have hW := cauchy_firstLadder_tail_asymp hs hν.centered hν.slow.pos hν.slow.measurable
    hν.slow.variation hν.tail ha
  have hΛinv := tendsto_inv_atTop_zero.comp
    ((tendsto_cauchyLambda_atTop hs hν.centered).comp tendsto_natCast_atTop_atTop)
  constructor
  · intro k
    obtain ⟨j, hj, hjk⟩ := ((hW.eventually_const_lt zero_lt_one).and
      (eventually_ge_atTop k)).exists
    exact (pos_of_mul_pos_left hj (cauchyLambda_pos ν j).le).trans_le
      (antitone_weakLadderTail ν hjk)
  · have h := hW.mul hΛinv
    rw [mul_zero] at h
    exact h.congr fun n => mul_inv_cancel_right₀ (cauchyLambda_pos ν n).ne' _

private def epochTail (ν : Measure ℤ) (i : ℕ) (ω : Increments) : ℝ :=
  if T ω i = ⊤ then 0 else weakLadderTail ν (T ω i).toNat

private theorem scaled_count_tail (hν : HX ν L) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => (walkLaw ν).real {ω | x < weakLadderTail ν n * (H n ω : ℝ)})
      atTop (𝓝 (Real.exp (-x))) := by
  let r := weakLadderTail ν
  obtain ⟨hr, hz⟩ := tail_pos_zero hν
  -- Since H includes time zero, the strict upper-tail event is indexed by the floor.
  let m (n : ℕ) := ⌊x / r n⌋₊
  have hz' : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz, Eventually.of_forall hr⟩
  have hdiv : Tendsto (fun n => x / r n) atTop atTop := by
    simpa only [div_eq_mul_inv, Function.comp_apply] using
      (tendsto_inv_nhdsGT_zero.comp hz').const_mul_atTop hx
  have hm : Tendsto m atTop atTop := tendsto_nat_floor_atTop.comp hdiv
  have hupper (n : ℕ) : (m n : ℝ) * r n ≤ x :=
    (le_div_iff₀ (hr n)).mp (Nat.floor_le (div_nonneg hx.le (hr n).le))
  have hlower (n : ℕ) : x - r n < (m n : ℝ) * r n := by
    have h := (div_lt_iff₀ (hr n)).mp (Nat.lt_floor_add_one (x / r n))
    linarith only [h, add_mul (m n : ℝ) 1 (r n), one_mul (r n)]
  have hevent (n : ℕ) (ω : Increments) :
      x < r n * (H n ω : ℝ) ↔ T ω (m n) ≤ (n : ℕ∞) := by
    rw [epoch_le_iff, H, mul_comm, ← div_lt_iff₀ (hr n), ← Nat.floor_lt
      (div_nonneg hx.le (hr n).le), Nat.lt_succ_iff]
  have hDar (y : ℝ) (hy : 0 < y) :
      Tendsto (fun n => (walkLaw ν).real {ω | y ≤ (m n : ℝ) * epochTail ν (m n) ω})
        atTop (𝓝 (Real.exp (-y))) :=
    (darling_theorem41_cauchy_ladder_proof hν hy).comp hm
  -- Strict margins in the Darling thresholds permit flat stretches in the tail.
  have hbelow (y : ℝ) (hy : 0 < y) (hxy : x < y) (n : ℕ) :
      {ω | y ≤ (m n : ℝ) * epochTail ν (m n) ω} ⊆
        {ω | x < r n * (H n ω : ℝ)} := by
    intro ω hω
    change y ≤ (m n : ℝ) * epochTail ν (m n) ω at hω
    apply (hevent n ω).mpr
    by_contra! hn
    by_cases ht : T ω (m n) = ⊤
    · simp [epochTail, ht, hy.not_ge] at hω
    · have hcast := ENat.natCast_toNat ht
      have hle : n ≤ (T ω (m n)).toNat :=
        ENat.natCast_le_natCast.mp (by rw [hcast]; exact hn.le)
      rw [epochTail, ite_eq_right ht] at hω
      exact hxy.not_ge (hω.trans ((mul_le_mul_of_nonneg_left
        (antitone_weakLadderTail ν hle) (Nat.cast_nonneg _)).trans (hupper n)))
  have habove (y : ℝ) (n : ℕ) (hy : y ≤ (m n : ℝ) * r n) :
      {ω | x < r n * (H n ω : ℝ)} ⊆
        {ω | y ≤ (m n : ℝ) * epochTail ν (m n) ω} := by
    intro ω hω
    have hn := (hevent n ω).mp hω
    have ht := ne_top_of_le_ne_top (ENat.natCast_ne_top n) hn
    have hle : (T ω (m n)).toNat ≤ n :=
      ENat.natCast_le_natCast.mp (by rwa [ENat.natCast_toNat ht])
    change y ≤ (m n : ℝ) * epochTail ν (m n) ω
    rw [epochTail, ite_eq_right ht]
    exact hy.trans (mul_le_mul_of_nonneg_left (antitone_weakLadderTail ν hle)
      (Nat.cast_nonneg _))
  have hcont : Continuous fun y : ℝ => Real.exp (-y) := Real.continuous_exp.comp continuous_neg
  apply tendsto_order.2
  constructor
  · intro l hl
    have hnear : ∀ᶠ y in 𝓝 x, l < Real.exp (-y) :=
      hcont.continuousAt.eventually (eventually_gt_nhds hl)
    let _ : NeBot (𝓝[>] x) := nhdsGT_neBot_of_exists_gt ⟨x + 1, by linarith⟩
    have hright : ∀ᶠ y in 𝓝[>] x, l < Real.exp (-y) :=
      hnear.filter_mono nhdsWithin_le_nhds
    obtain ⟨y, hyl, hxy⟩ := (hright.and
      (self_mem_nhdsWithin : ∀ᶠ y in 𝓝[>] x, x < y)).exists
    have hy := hx.trans hxy
    filter_upwards [(hDar y hy).eventually_const_lt hyl] with n hn
    exact hn.trans_le (measureReal_mono (hbelow y hy hxy n) (measure_ne_top _ _))
  · intro u hu
    have hnear : ∀ᶠ y in 𝓝 x, Real.exp (-y) < u :=
      hcont.continuousAt.eventually (eventually_lt_nhds hu)
    let _ : NeBot (𝓝[<] x) := nhdsLT_neBot_of_exists_lt ⟨0, hx⟩
    have hleft : ∀ᶠ y in 𝓝[<] x, Real.exp (-y) < u ∧ 0 < y :=
      (hnear.and (eventually_gt_nhds hx)).filter_mono nhdsWithin_le_nhds
    obtain ⟨y, ⟨hyu, hy⟩, hyx⟩ := (hleft.and
      (self_mem_nhdsWithin : ∀ᶠ y in 𝓝[<] x, y < x)).exists
    filter_upwards [(hDar y hy).eventually_lt_const hyu,
      (tendsto_const_nhds.sub hz (a := x)).eventually_const_lt (by simpa using hyx)] with n hn hb
    exact (measureReal_mono (habove y n (hb.trans (hlower n)).le)
      (measure_ne_top _ _)).trans_lt hn

-- The interval argument follows the distribution-function criterion in
-- NongenericAttachedForestAuxProgeny.
private theorem weak_of_tail_tendsto {P : ℕ → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    (h : ∀ x, Tendsto (fun n => (P n : Measure ℝ).real (Ioi x)) atTop
      (𝓝 ((Q : Measure ℝ).real (Ioi x)))) : Tendsto P atTop (𝓝 Q) := by
  refine IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem
    (isPiSystem_Ioc (id : ℝ → ℝ) (id : ℝ → ℝ)) ?_ ?_ ?_
  · rintro _ ⟨a, b, _, rfl⟩
    exact measurableSet_Ioc
  · intro U hU x hx
    obtain ⟨a, b, ⟨ha, hb⟩, hsub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hx)
    obtain ⟨b', hxb, hbb⟩ := exists_between hb
    exact ⟨Ioc a b', ⟨a, b', ha.trans hxb, rfl⟩,
      Filter.mem_of_superset (Ioo_mem_nhds ha hxb) Ioo_subset_Ioc_self,
      fun _ ⟨hy, hy'⟩ => hsub ⟨hy, hy'.trans_lt hbb⟩⟩
  · rintro _ ⟨a, b, hab, rfl⟩
    have he (M : ProbabilityMeasure ℝ) :
        (M : Measure ℝ).real (Ioc a b) =
          (M : Measure ℝ).real (Ioi a) - (M : Measure ℝ).real (Ioi b) := by
      rw [← Ioi_sdiff_Ioi]
      exact measureReal_sdiff (μ := (M : Measure ℝ))
        (Ioi_subset_Ioi hab.le) measurableSet_Ioi (measure_ne_top _ _)
    apply NNReal.tendsto_coe.1
    change Tendsto (fun n => (P n : Measure ℝ).real (Ioc a b)) atTop
      (𝓝 ((Q : Measure ℝ).real (Ioc a b)))
    simpa only [he] using (h a).sub (h b)

/-- Proposition 16 (`prop:numberladdertimes`). -/
theorem proposition16_ladder_count_proof (hν : HX ν L) :
    Weakly (fun n => (walkLaw ν).map (fun ω => weakLadderTail ν n * (H n ω : ℝ))) expOne := by
  let X (n : ℕ) (ω : Increments) := weakLadderTail ν n * (H n ω : ℝ)
  have hr := (tail_pos_zero hν).1
  have hX (n : ℕ) : Measurable (X n) := measurable_const.mul
    ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_count n))
  let P (n : ℕ) : ProbabilityMeasure ℝ :=
    ⟨(walkLaw ν).map (X n), inferInstance⟩
  let Q : ProbabilityMeasure ℝ := ⟨expOne, isProbabilityMeasure_expMeasure one_pos⟩
  have h : Tendsto P atTop (𝓝 Q) := by
    apply weak_of_tail_tendsto
    intro x
    have hm (n : ℕ) : (P n : Measure ℝ).real (Ioi x) =
        (walkLaw ν).real {ω | x < X n ω} := by
      change ((walkLaw ν).map (X n)).real (Ioi x) = _
      rw [measureReal_def, Measure.map_apply (hX n) measurableSet_Ioi]
      rfl
    simp_rw [hm]
    change Tendsto _ atTop (𝓝 (expOne.real (Ioi x)))
    rcases le_or_gt x 0 with hx | hx
    · have hQ : expOne.real (Ioi x) = 1 := by
        rcases hx.eq_or_lt with rfl | hx
        · rw [measureReal_def, BGW.Probability.expMeasure_Ioi_of_nonneg one_pos le_rfl]
          simp
        · rw [measureReal_def, BGW.Probability.expMeasure_Ioi_of_neg one_pos hx,
            ENNReal.toReal_one]
      rw [hQ]
      apply tendsto_const_nhds.congr
      intro n
      have he : {ω | x < X n ω} = univ := eq_univ_of_forall fun ω =>
        hx.trans_lt (mul_pos (hr n)
          (by exact_mod_cast Nat.succ_pos (recordCount ω n)))
      rw [he, probReal_univ]
    · rw [measureReal_def, BGW.Probability.expMeasure_Ioi_of_nonneg one_pos hx.le,
        one_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
      exact scaled_count_tail hν hx
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h

end CriticalCauchyCondensation

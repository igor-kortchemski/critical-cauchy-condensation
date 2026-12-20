module

public import CriticalCauchyCondensation.Defs
public import BGW.RandomGrowth.KendallEmbedding
import BGW.Probability.ExponentialSums

@[expose] public section

noncomputable section

open BGW MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace CriticalCauchyCondensation.RankedAtoms.Canonical

open BGW.Probability BGW.RandomGrowth BGW.Probability.RandomWalk

/-- The independent exponential-one gaps. -/
noncomputable def gapLaw : Measure (ℕ → ℝ) := (poissonGapLaw : Measure (ℕ → ℝ))

instance isProbabilityMeasure_gapLaw : IsProbabilityMeasure gapLaw := by
  unfold gapLaw
  infer_instance

theorem measurable_gap (i : ℕ) : Measurable fun z : ℕ → ℝ => z i := measurable_pi_apply i

theorem gap_law (i : ℕ) : gapLaw.map (fun z => z i) = expMeasure 1 := by
  exact RealWalk.map_coord ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩ i

theorem independent_gaps : iIndepFun (fun (i : ℕ) (z : ℕ → ℝ) => z i) gapLaw := by
  exact RealWalk.iIndepFun_coord ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩

/-- Positive and nonexplosive exponential arrival gaps almost surely. -/
theorem ae_goodGaps : ∀ᵐ z ∂gapLaw,
    (∀ i, 0 < z i) ∧ Tendsto (RealWalk.partialSum z) atTop atTop := by
  have hnot : ¬ Summable (fun _ : ℕ => (1 : ℝ)⁻¹) := by
    intro h
    have h' := h.tendsto_atTop_zero
    simp only [inv_one] at h'
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h')
  filter_upwards [ae_forall_pos_of_exponential gapLaw (fun i z => z i) (fun _ => 1)
      measurable_gap gap_law,
    ae_tendsto_sum_atTop_of_iIndepFun_exponential gapLaw (fun i z => z i) (fun _ => 1)
      measurable_gap independent_gaps gap_law (fun _ => one_pos) hnot] with z hz hsum
  exact ⟨hz, hsum⟩

theorem strictMono_partialSum {z : ℕ → ℝ} (hz : ∀ i, 0 < z i) :
    StrictMono (RealWalk.partialSum z) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [RealWalk.partialSum, RealWalk.partialSum, Finset.sum_range_succ]
  linarith [hz n]

theorem one_le_population {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (RealWalk.partialSum z) atTop atTop) (ht : 0 ≤ t) :
    1 ≤ yulePopulation z t := by
  have hmem : {n : ℕ | t < RealWalk.partialSum z n}.Nonempty :=
    (hz.eventually (eventually_gt_atTop t)).exists
  have hm := Nat.sInf_mem hmem
  change t < RealWalk.partialSum z (yulePopulation z t) at hm
  by_contra! h
  have hz0 : yulePopulation z t = 0 := by omega
  rw [hz0] at hm
  exact (not_lt_of_ge ht) (by simpa [RealWalk.partialSum] using hm)

/-- A Poisson count is below `i + 1` exactly before its `(i + 1)`st arrival. -/
theorem population_le_iff {z : ℕ → ℝ}
    (hz : (∀ i, 0 < z i) ∧ Tendsto (RealWalk.partialSum z) atTop atTop)
    {t : ℝ} (ht : 0 ≤ t) (i : ℕ) :
    poissonPopulation z t ≤ i ↔ t < RealWalk.partialSum z (i + 1) := by
  have hmono := (strictMono_partialSum hz.1).monotone
  have hcross : {n : ℕ | t < RealWalk.partialSum z n}.Nonempty := by
    obtain ⟨n, hn⟩ := (hz.2.eventually (eventually_gt_atTop t)).exists
    exact ⟨n, hn⟩
  have hone := one_le_population hz.2 ht
  rw [poissonPopulation]
  constructor
  · intro h
    have hy : yulePopulation z t ≤ i + 1 := by omega
    have hm := Nat.sInf_mem hcross
    exact hm.trans_le (hmono hy)
  · intro h
    have hy : yulePopulation z t ≤ i + 1 := Nat.sInf_le h
    omega

theorem partialSum_succ_pos {z : ℕ → ℝ} (hz : ∀ i, 0 < z i) (i : ℕ) :
    0 < RealWalk.partialSum z (i + 1) := by
  simpa only [RealWalk.partialSum, Finset.range_zero, Finset.sum_empty] using
    strictMono_partialSum hz (Nat.zero_lt_succ i)

/-- The successive reciprocal ranks on the canonical exponential source. -/
noncomputable def rank (r : ℝ) (k : ℕ) (z : ℕ → ℝ) (i : Fin k) : ℝ :=
  r / RealWalk.partialSum z (i.val + 1)

theorem measurable_rank (r : ℝ) (k : ℕ) : Measurable (rank r k) := by
  exact Measurable.of_eval fun i => measurable_const.div (RealWalk.measurable_partialSum _)

theorem rank_antitone {r : ℝ} (hr : 0 ≤ r) {k : ℕ} {z : ℕ → ℝ}
    (hz : ∀ i, 0 < z i) : Antitone (rank r k z) := by
  intro i j hij
  exact div_le_div_of_nonneg_left hr (partialSum_succ_pos hz _)
    ((strictMono_partialSum hz).monotone (Nat.add_le_add_right hij 1))

theorem rank_lt_iff_population {r : ℝ} (hr : 0 < r) {k : ℕ} {z : ℕ → ℝ}
    (hz : (∀ i, 0 < z i) ∧ Tendsto (RealWalk.partialSum z) atTop atTop)
    {a : ℝ} (ha : 0 < a) (i : Fin k) :
    rank r k z i < a ↔ poissonPopulation z (r / a) ≤ i.val := by
  have hJ := partialSum_succ_pos hz.1 i.val
  rw [population_le_iff hz (div_nonneg hr.le ha.le) i.val]
  rw [rank, div_lt_iff₀ hJ, div_lt_iff₀ ha]
  rw [mul_comm a]

/-- Ordered count marginals of the canonical source. -/
theorem map_population_ordered {k : ℕ} (t : Fin k → ℝ≥0)
    (htpos : ∀ i, 0 < t i) (htmono : StrictMono t) :
    gapLaw.map (fun z i => poissonPopulation z (t i : ℝ)) = poissonCylinderLaw (fun i => (t i : ℝ)) := by
  have h := poissonProcessLaw_map_eval_eq_poissonCylinderLaw t htpos htmono
  rw [poissonProcessLaw, Measure.map_map (measurable_poissonProcessEval t)
    measurable_poissonPath] at h
  exact h

/-- The canonical ranks have the exponential-arrival law of the statement. -/
theorem map_rank (r : ℝ) (k : ℕ) :
    gapLaw.map (rank r k) = (Measure.pi (fun _ : Fin k => expOne)).map (rankedAtoms k r) := by
  rw [show (Measure.pi (fun _ : Fin k => expOne)) =
      gapLaw.map (RealWalk.prefixVec k) by
    exact (RealWalk.iidLaw_map_prefix ⟨expOne, isProbabilityMeasure_expMeasure one_pos⟩ k).symm]
  have hm : Measurable (rankedAtoms k r) := Measurable.of_eval fun i =>
    measurable_const.div (Finset.measurable_sum _ fun j _ => by
      by_cases h : j ≤ i
      · simpa only [ite_eq_left h] using (measurable_pi_apply j : Measurable fun e : Fin k → ℝ => e j)
      · simpa only [ite_eq_right h] using (measurable_const : Measurable fun _ : Fin k → ℝ => (0 : ℝ)))
  rw [Measure.map_map hm (RealWalk.measurable_prefixVec k)]
  congr 1
  funext z i
  change r / RealWalk.partialSum z (i.val + 1) =
    r / (∑ j : Fin k, if j.val ≤ i.val then z j.val else 0)
  congr 1
  symm
  rw [RealWalk.partialSum, Fin.sum_univ_eq_sum_range (fun n => if n ≤ i.val then z n else 0) k]
  have hrange : Finset.range (i.val + 1) =
      (Finset.range k).filter (fun n => n ≤ i.val) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_filter]
    have hi := i.isLt
    omega
  rw [hrange, Finset.sum_filter]

end CriticalCauchyCondensation.RankedAtoms.Canonical

module

public import CriticalCauchyCondensation.Proofs.RankedAtoms.Source

@[expose] public section

noncomputable section

open BGW MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace CriticalCauchyCondensation.RankedAtoms.Duality

open BGW.Probability BGW.RandomGrowth
open CriticalCauchyCondensation.RankedAtoms.Source

variable {Ω : Type*} [MeasurableSpace Ω]

def rankSet (ξ : Measure (ℝ × ℝ)) (i : ℕ) : Set ℝ :=
  {x | 0 < x ∧ ((i + 1 : ℕ) : ℝ≥0∞) ≤ ξ (thresholdSet x)}

private theorem atomRank_eq_sSup (ξ : Measure (ℝ × ℝ)) (i : ℕ) :
    atomRank ξ i = sSup (rankSet ξ i) := rfl

private theorem list_upper (points : List (ℝ × ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ points, p.2 ≤ B := by
  induction points with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons p points ih =>
      obtain ⟨B, hB, hpoints⟩ := ih
      refine ⟨max p.2 B, le_trans hB (le_max_right _ _), ?_⟩
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact le_max_left _ _
      · exact (hpoints q hq).trans (le_max_right _ _)

private theorem list_below (points : List (ℝ × ℝ)) {a c : ℝ} (hc : c < a) :
    ∃ b : ℝ, c ≤ b ∧ b < a ∧ ∀ p ∈ points, p.2 < a → p.2 < b := by
  induction points with
  | nil => exact ⟨c, le_rfl, hc, by simp⟩
  | cons p points ih =>
      obtain ⟨b, hcb, hb, hpoints⟩ := ih
      by_cases hp : p.2 < a
      · let b' := (max p.2 b + a) / 2
        have hmax : max p.2 b < a := max_lt hp hb
        have hlt : max p.2 b < b' := by dsimp [b']; linarith
        have hlt' : b' < a := by dsimp [b']; linarith
        refine ⟨b', hcb.trans ((le_max_right _ _).trans hlt.le), hlt', ?_⟩
        intro q hq hqa
        rcases List.mem_cons.mp hq with rfl | hq
        · exact (le_max_left _ _).trans_lt hlt
        · exact (hpoints q hq hqa).trans ((le_max_right _ _).trans_lt hlt)
      · exact ⟨b, hcb, hb, fun q hq hqa => by
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact (hp hqa).elim
          · exact hpoints q hq hqa⟩

private theorem list_dirac_eq_zero (points : List (ℝ × ℝ)) {A : Set (ℝ × ℝ)}
    (hA : MeasurableSet A) (hnone : ∀ p ∈ points, p ∉ A) :
    (points.map Measure.dirac).sum A = 0 := by
  induction points with
  | nil => simp
  | cons p points ih =>
      simp only [List.map_cons, List.sum_cons, Measure.add_apply, ih (fun q hq => hnone q (by simp [hq])),
        Measure.dirac_apply' _ hA, Set.indicator_of_notMem (hnone p (by simp)), zero_add]

private theorem list_dirac_congr (points : List (ℝ × ℝ)) {A B : Set (ℝ × ℝ)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (h : ∀ p, p ∈ points → (p ∈ A ↔ p ∈ B)) :
    (points.map Measure.dirac).sum A = (points.map Measure.dirac).sum B := by
  induction points with
  | nil => simp
  | cons p points ih =>
      simp only [List.map_cons, List.sum_cons, Measure.add_apply,
        ih (fun q hq => h q (by simp [hq])),
        Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hB]
      by_cases hpA : p ∈ A <;> by_cases hpB : p ∈ B
      · simp [hpA, hpB]
      · exact ((hpB ((h p (by simp)).mp hpA)).elim)
      · exact ((hpA ((h p (by simp)).mpr hpB)).elim)
      · simp [hpA, hpB]

/-- Finite counting controls a rank threshold set and identifies the strict rank event. -/
theorem ae_rank_good {P : Measure Ω} {ξ : Ω → Measure (ℝ × ℝ)} {r : ℝ} (hr : 0 < r)
    (hξ : IsPoissonRandomMeasure P ξ (atomIntensity r)) (i : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ ω ∂P, BddAbove (rankSet (ξ ω) i) ∧
      (atomRank (ξ ω) i < a ↔ atomCount ξ (thresholdSet a) ω ≤ i) := by
  let c := a / 2
  have hc : 0 < c := div_pos ha (by norm_num)
  have hca : c < a := by dsimp [c]; linarith
  have hC : MeasurableSet (thresholdSet c) := measurable_thresholdSet c
  have hfinC : atomIntensity r (thresholdSet c) < ⊤ := by
    rw [thresholdSet, atomIntensity_tail hr hc]
    exact ENNReal.ofReal_lt_top
  have hA : MeasurableSet (thresholdSet a) := measurable_thresholdSet a
  have hfinA : atomIntensity r (thresholdSet a) < ⊤ := by
    rw [thresholdSet, atomIntensity_tail hr ha]
    exact ENNReal.ofReal_lt_top
  filter_upwards [hξ.counting _ hC hfinC, ae_atomCount_cast hξ hA hfinA] with ω hω hcount
  obtain ⟨points, hpoints⟩ := hω
  have heval {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (hAc : A ⊆ thresholdSet c) :
      ξ ω A = (points.map Measure.dirac).sum A := by
    have hm := congrArg (fun μ : Measure (ℝ × ℝ) => μ A) hpoints
    rw [Measure.restrict_apply hA, inter_eq_left.mpr hAc] at hm
    exact hm
  obtain ⟨B, hB, hpointsB⟩ := list_upper points
  let D := max B a
  have hDsub : thresholdSet D ⊆ thresholdSet c := by
    intro p hp
    simp only [thresholdSet, mem_prod, mem_univ, true_and, mem_Ici] at hp ⊢
    exact hca.le.trans ((le_max_right _ _).trans hp)
  have hbdd : BddAbove (rankSet (ξ ω) i) := by
    refine ⟨D, ?_⟩
    intro x hx
    apply le_of_not_gt
    intro hxD
    have hxDsub : thresholdSet x ⊆ thresholdSet c := by
      intro p hp
      apply hDsub
      simp only [thresholdSet, mem_prod, mem_univ, true_and, mem_Ici] at hp ⊢
      exact hxD.le.trans hp
    have hnone : ∀ p ∈ points, p ∉ thresholdSet x := by
      intro p hp hpx
      have hle := hpointsB p hp
      simp only [thresholdSet, mem_prod, mem_univ, true_and, mem_Ici] at hpx
      have hpD : p.2 ≤ D := hle.trans (le_max_left _ _)
      exact (not_le_of_gt hxD) (hpx.trans hpD)
    have hzero : ξ ω (thresholdSet x) = 0 := by
      rw [heval (measurable_thresholdSet x) hxDsub, list_dirac_eq_zero points
        (measurable_thresholdSet x) hnone]
    have hpos : 0 < ((i + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.succ_pos i
    exact (not_le_of_gt hpos) (hzero ▸ hx.2)
  refine ⟨hbdd, ?_⟩
  rw [atomRank_eq_sSup]
  constructor
  · intro hrank
    by_contra hcounti
    have hrat : i + 1 ≤ atomCount ξ (thresholdSet a) ω := by omega
    have hmass : ((i + 1 : ℕ) : ℝ≥0∞) ≤ ξ ω (thresholdSet a) := by
      rw [← hcount]
      exact_mod_cast hrat
    have haS : a ∈ rankSet (ξ ω) i := ⟨ha, hmass⟩
    exact (not_lt_of_ge (le_csSup hbdd haS)) hrank
  · intro hcounti
    obtain ⟨b, hcb, hb, hpointsb⟩ := list_below points hca
    have hbpos : 0 < b := hc.trans_le hcb
    have hma : MeasurableSet (thresholdSet a) := measurable_thresholdSet a
    have hmb : MeasurableSet (thresholdSet b) := measurable_thresholdSet b
    have hbsub : thresholdSet b ⊆ thresholdSet c := by
      intro p hp
      simp only [thresholdSet, mem_prod, mem_univ, true_and, mem_Ici] at hp ⊢
      exact hcb.trans hp
    have hasub : thresholdSet a ⊆ thresholdSet c := by
      intro p hp
      simp only [thresholdSet, mem_prod, mem_univ, true_and, mem_Ici] at hp ⊢
      exact hca.le.trans hp
    have heq : ξ ω (thresholdSet b) = ξ ω (thresholdSet a) := by
      rw [heval hmb hbsub, heval hma hasub]
      apply list_dirac_congr points hmb hma
      intro p hp_mem
      simp only [thresholdSet, mem_prod, mem_univ, true_and, mem_Ici]
      constructor
      · intro hp_le
        by_contra hpa
        exact (not_lt_of_ge hp_le) (hpointsb p hp_mem (lt_of_not_ge hpa))
      · intro hp_le
        exact hb.le.trans hp_le
    have hmass : ξ ω (thresholdSet b) < ((i + 1 : ℕ) : ℝ≥0∞) := by
      rw [heq, ← hcount]
      exact_mod_cast Nat.lt_succ_of_le hcounti
    have hRb : sSup (rankSet (ξ ω) i) ≤ b := by
      by_cases hne : (rankSet (ξ ω) i).Nonempty
      · apply csSup_le hne
        intro x hx
        by_contra hbx
        have hmono := measure_mono (μ := ξ ω) (show thresholdSet x ⊆ thresholdSet b from by
          intro p hp
          simp only [thresholdSet, mem_prod, mem_univ, true_and, mem_Ici] at hp ⊢
          exact (lt_of_not_ge hbx).le.trans hp)
        exact (not_le_of_gt hmass) (hx.2.trans hmono)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
        exact hbpos.le
    exact hRb.trans_lt hb

theorem rank_nonneg (ξ : Measure (ℝ × ℝ)) (i : ℕ) : 0 ≤ atomRank ξ i :=
  Real.sSup_nonneg fun _ hx => hx.1.le

/-- Ranks are decreasing almost surely. -/
theorem ae_rank_antitone {P : Measure Ω} {ξ : Ω → Measure (ℝ × ℝ)} {r : ℝ} (hr : 0 < r)
    (hξ : IsPoissonRandomMeasure P ξ (atomIntensity r)) (k : ℕ) :
    ∀ᵐ ω ∂P, Antitone (fun i : Fin k => atomRank (ξ ω) i.val) := by
  filter_upwards [ae_all_iff.2 fun i : ℕ => ae_rank_good hr hξ i zero_lt_one] with ω hω
  intro i j hij
  change atomRank (ξ ω) j.val ≤ atomRank (ξ ω) i.val
  simp only [atomRank_eq_sSup]
  have hsub : rankSet (ξ ω) j.val ⊆ rankSet (ξ ω) i.val := by
    intro x hx
    refine ⟨hx.1, le_trans ?_ hx.2⟩
    exact_mod_cast Nat.add_le_add_right hij 1
  by_cases hne : (rankSet (ξ ω) j.val).Nonempty
  · exact csSup_le_csSup (hω i.val).1 hne hsub
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact rank_nonneg (ξ ω) i.val

private theorem nullMeasurable_Iio {P : Measure Ω} {ξ : Ω → Measure (ℝ × ℝ)}
    {r : ℝ} (hr : 0 < r) (hξ : IsPoissonRandomMeasure P ξ (atomIntensity r))
    (i : ℕ) (a : ℝ) : NullMeasurableSet ((fun ω => atomRank (ξ ω) i) ⁻¹' Iio a) P := by
  by_cases ha : 0 < a
  · have hmeas : NullMeasurableSet (atomCount ξ (thresholdSet a) ⁻¹' Iic i) P :=
      (measurable_atomCount hξ.measurable (measurable_thresholdSet a)
        measurableSet_Iic).nullMeasurableSet
    apply hmeas.congr
    filter_upwards [ae_rank_good hr hξ i ha] with ω hω
    exact propext hω.2.symm
  · apply (MeasurableSet.empty.nullMeasurableSet (μ := P)).congr
    apply ae_of_all
    intro ω
    simp only [mem_preimage, mem_Iio, mem_empty_iff_false]
    exact propext (iff_false_intro (fun h => ha ((rank_nonneg (ξ ω) i).trans_lt h))).symm

/-- Every individual rank is a.e.-measurable. -/
theorem aemeasurable_rank {P : Measure Ω} {ξ : Ω → Measure (ℝ × ℝ)}
    {r : ℝ} (hr : 0 < r) (hξ : IsPoissonRandomMeasure P ξ (atomIntensity r)) (i : ℕ) :
    AEMeasurable (fun ω => atomRank (ξ ω) i) P := by
  apply NullMeasurable.aemeasurable
  change Measurable (fun ω : NullMeasurableSpace Ω P => atomRank (ξ ω) i)
  exact measurable_of_Iio (nullMeasurable_Iio hr hξ i)

end CriticalCauchyCondensation.RankedAtoms.Duality

module

public import CriticalCauchyCondensation.Defs
public import BGW.RandomGrowth.KendallConditionalPoisson

@[expose] public section

noncomputable section

open BGW MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace CriticalCauchyCondensation.RankedAtoms.Source

open BGW.Probability BGW.RandomGrowth

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def markIntensity : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (1 / x^2))

/-- Adapted from the intensity calculation in `CauchyJumps`. -/
theorem markIntensity_tail {u : ℝ} (hu : 0 < u) :
    markIntensity (Ici u) = ENNReal.ofReal (1 / u) := by
  rw [markIntensity, withDensity_apply _ measurableSet_Ici,
    Measure.restrict_restrict_of_subset (Ici_subset_Ioi.mpr hu)]
  have he : (fun x : ℝ => ENNReal.ofReal (1 / x^2)) =ᵐ[volume.restrict (Ici u)]
      fun x => ENNReal.ofReal (x ^ (-2 : ℝ)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with x hx
    have hxpos : 0 < x := hu.trans_le hx
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num,
      Real.rpow_neg hxpos.le, Real.rpow_natCast, one_div]
  rw [lintegral_congr_ae he, ← Measure.restrict_congr_set Ioi_ae_eq_Ici,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hu) ?_,
    integral_Ioi_rpow_of_lt (by norm_num) hu]
  · congr 1
    norm_num [Real.rpow_neg_one]
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    exact Real.rpow_nonneg (hu.trans hx).le _

theorem markIntensity_band {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    markIntensity (Ico u v) = ENNReal.ofReal (1 / u - 1 / v) := by
  have hv : 0 < v := hu.trans_le huv
  have hset : Ico u v = Ici u \ Ici v := by ext x; simp
  rw [hset, measure_sdiff (Ici_subset_Ici.mpr huv) nullMeasurableSet_Ici
      (by rw [markIntensity_tail hv]; exact ENNReal.ofReal_ne_top),
    markIntensity_tail hu, markIntensity_tail hv, ← ENNReal.ofReal_sub _ (by positivity)]

theorem atomIntensity_eq (r : ℝ) (A : Set ℝ) :
    atomIntensity r (univ ×ˢ A) = ENNReal.ofReal r * markIntensity A := by
  simp only [atomIntensity, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Icc,
    sub_zero, markIntensity]

theorem atomIntensity_tail {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    atomIntensity r (univ ×ˢ Ici x) = ENNReal.ofReal (r / x) := by
  rw [atomIntensity_eq r, markIntensity_tail hx, ← ENNReal.ofReal_mul hr.le]
  congr 1
  ring

theorem atomIntensity_band {r u v : ℝ} (hr : 0 < r) (hu : 0 < u) (huv : u ≤ v) :
    atomIntensity r (univ ×ˢ Ico u v) = ENNReal.ofReal (r / u - r / v) := by
  rw [atomIntensity_eq r, markIntensity_band hu huv,
    ← ENNReal.ofReal_mul hr.le]
  congr 1
  ring

/-- A tail or a consecutive strictly decreasing threshold band. -/
noncomputable def bandSet {k : ℕ} (a : Fin k → ℝ) (i : Fin k) : Set (ℝ × ℝ) :=
  if hi : i.val = 0 then univ ×ˢ Ici (a i) else
    univ ×ˢ Ico (a i) (a ⟨i.val - 1, by omega⟩)

noncomputable def thresholdSet (x : ℝ) : Set (ℝ × ℝ) := univ ×ˢ Ici x

theorem measurable_thresholdSet (x : ℝ) : MeasurableSet (thresholdSet x) :=
  MeasurableSet.univ.prod measurableSet_Ici

theorem measurable_bandSet {k : ℕ} (a : Fin k → ℝ) (i : Fin k) :
    MeasurableSet (bandSet a i) := by
  unfold bandSet
  split_ifs <;> measurability

theorem atomIntensity_bandSet {r : ℝ} (hr : 0 < r) {k : ℕ} {a : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) ( hmono : StrictAnti a) (i : Fin k) :
    atomIntensity r (bandSet a i) = ENNReal.ofReal
      (r / a i - if hi : i.val = 0 then 0 else r / a ⟨i.val - 1, by omega⟩) := by
  unfold bandSet
  split_ifs with hi
  · simp only [sub_zero]
    exact atomIntensity_tail hr (ha i)
  · let j : Fin k := ⟨i.val - 1, by omega⟩
    have hji : j < i := by change i.val - 1 < i.val; omega
    have hle : a i ≤ a j := (hmono hji).le
    exact atomIntensity_band hr (ha i) hle

theorem atomIntensity_bandSet_lt_top {r : ℝ} (hr : 0 < r) {k : ℕ} {a : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) (hmono : StrictAnti a) (i : Fin k) :
    atomIntensity r (bandSet a i) < ⊤ := by
  rw [atomIntensity_bandSet hr ha hmono]
  exact ENNReal.ofReal_lt_top

/-- The natural count on a measurable set. -/
noncomputable def atomCount (ξ : Ω → Measure (ℝ × ℝ)) (A : Set (ℝ × ℝ)) (ω : Ω) : ℕ :=
  ⌊ENNReal.toNNReal (ξ ω A)⌋₊

theorem measurable_atomCount {ξ : Ω → Measure (ℝ × ℝ)} (hξ : Measurable ξ)
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) : Measurable (atomCount ξ A) := by
  exact Measurable.nat_floor ((Measure.measurable_coe hA).comp hξ).ennreal_toNNReal

theorem ae_atomCount_cast {P : Measure Ω} {ξ : Ω → Measure (ℝ × ℝ)}
    {η : Measure (ℝ × ℝ)} (hξ : IsPoissonRandomMeasure P ξ η)
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (hfin : η A < ⊤) :
    ∀ᵐ ω ∂P, (atomCount ξ A ω : ℝ≥0∞) = ξ ω A := by
  filter_upwards [hξ.counting A hA hfin] with ω hω
  obtain ⟨points, hp⟩ := hω
  have hmass : ξ ω A = (points.length : ℝ≥0∞) := by
    have he := congrArg (fun m : Measure (ℝ × ℝ) => m univ) hp
    rw [Measure.restrict_apply_univ] at he
    rw [he]
    clear hp he
    induction points with
    | nil => simp
    | cons x points ih => simp [Measure.add_apply, ih, Nat.cast_add, add_comm]
  rw [atomCount, hmass, ENNReal.toNNReal_natCast, Nat.floor_natCast]

theorem bandCount_law {P : Measure Ω} {ξ : Ω → Measure (ℝ × ℝ)} {r : ℝ} (hr : 0 < r)
    (hξ : IsPoissonRandomMeasure P ξ (atomIntensity r)) {k : ℕ} {a : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) (hmono : StrictAnti a) (i : Fin k) :
    P.map (atomCount ξ (bandSet a i)) = poissonMeasure
      (r / a i - if hi : i.val = 0 then 0 else r / a ⟨i.val - 1, by omega⟩).toNNReal := by
  unfold atomCount
  rw [hξ.poisson _ (measurable_bandSet a i) (atomIntensity_bandSet_lt_top hr ha hmono i),
    atomIntensity_bandSet hr ha hmono]
  rfl

theorem independent_bandCounts {P : Measure Ω} {ξ : Ω → Measure (ℝ × ℝ)} {r : ℝ}
    (hr : 0 < r) (hξ : IsPoissonRandomMeasure P ξ (atomIntensity r)) {k : ℕ}
    {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) (hmono : StrictAnti a) :
    iIndepFun (fun i => atomCount ξ (bandSet a i)) P := by
  apply hξ.indep k (bandSet a) (measurable_bandSet a)
    (atomIntensity_bandSet_lt_top hr ha hmono)
  have disjoint_of_lt (i j : Fin k) (hij : i < j) : Disjoint (bandSet a i) (bandSet a j) := by
    have hj0 : j.val ≠ 0 := by omega
    let pred : Fin k := ⟨j.val - 1, by omega⟩
    have hpred : i ≤ pred := by change i.val ≤ j.val - 1; omega
    apply Set.disjoint_left.mpr
    intro p hpi hpj
    have hpi' : a i ≤ p.2 := by
      unfold bandSet at hpi
      split_ifs at hpi
      · exact hpi.2
      · exact hpi.2.1
    have hpj' : p.2 < a pred := by
      rw [bandSet, dite_eq_right hj0] at hpj
      exact hpj.2.2
    exact (not_lt_of_ge hpi') (hpj'.trans_le (hmono.antitone hpred))
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact disjoint_of_lt i j h
  · exact (disjoint_of_lt j i h).symm

/-- Counts add on a disjoint union, almost surely, after identifying their finite masses. -/
theorem ae_atomCount_union {P : Measure Ω} {ξ : Ω → Measure (ℝ × ℝ)}
    {η : Measure (ℝ × ℝ)} (hξ : IsPoissonRandomMeasure P ξ η)
    {A B C : Set (ℝ × ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hfinA : η A < ⊤) (hfinB : η B < ⊤) (hfinC : η C < ⊤)
    (hdisj : Disjoint A B) (hunion : A ∪ B = C) :
    ∀ᵐ ω ∂P, atomCount ξ C ω = atomCount ξ A ω + atomCount ξ B ω := by
  filter_upwards [ae_atomCount_cast hξ hA hfinA, ae_atomCount_cast hξ hB hfinB,
    ae_atomCount_cast hξ hC hfinC] with ω hωA hωB hωC
  have hm : ξ ω C = ξ ω A + ξ ω B := by
    rw [← hunion, measure_union hdisj hB]
  exact Nat.cast_injective (R := ℝ≥0∞) (by rw [Nat.cast_add, hωA, hωB, hωC, hm])

/-- The count at a single threshold, as a finite vector. -/
noncomputable def thresholdCounts (ξ : Ω → Measure (ℝ × ℝ)) {k : ℕ}
    (a : Fin k → ℝ) (ω : Ω) (i : Fin k) : ℕ := atomCount ξ (thresholdSet (a i)) ω

/-- Inclusive partial sums of the band counts. -/
noncomputable def bandSum (ξ : Ω → Measure (ℝ × ℝ)) {k : ℕ}
    (a : Fin k → ℝ) (ω : Ω) (i : Fin k) : ℕ :=
  Fin.partialSum (fun j => atomCount ξ (bandSet a j) ω) i.succ

omit [MeasurableSpace Ω] in
private theorem bandSum_zero (ξ : Ω → Measure (ℝ × ℝ)) {k : ℕ} (a : Fin (k + 1) → ℝ)
    (ω : Ω) : bandSum ξ a ω 0 = atomCount ξ (bandSet a 0) ω := by
  rw [bandSum, Fin.partialSum_succ]
  simp

omit [MeasurableSpace Ω] in
private theorem bandSum_succ (ξ : Ω → Measure (ℝ × ℝ)) {k : ℕ} {a : Fin (k + 1) → ℝ}
    (i : Fin k) (ω : Ω) :
    bandSum ξ a ω i.succ = bandSum ξ a ω i.castSucc + atomCount ξ (bandSet a i.succ) ω := by
  simp [bandSum, Fin.partialSum_succ]

theorem bandSet_succ {k : ℕ} (a : Fin (k + 1) → ℝ) (i : Fin k) :
    bandSet a i.succ = univ ×ˢ Ico (a i.succ) (a i.castSucc) := by
  have hn : i.succ.val ≠ 0 := by simpa only [Fin.val_succ] using Nat.succ_ne_zero i.val
  rw [bandSet, dite_eq_right hn]
  rfl

theorem ae_bandSum {P : Measure Ω} {ξ : Ω → Measure (ℝ × ℝ)} {r : ℝ} (hr : 0 < r)
    (hξ : IsPoissonRandomMeasure P ξ (atomIntensity r)) {k : ℕ} {a : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) (hmono : StrictAnti a) (i : Fin k) :
    ∀ᵐ ω ∂P, bandSum ξ a ω i = thresholdCounts ξ a ω i := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    induction i using Fin.induction with
    | zero =>
      have hb : bandSet a 0 = thresholdSet (a 0) := by simp [bandSet, thresholdSet]
      exact ae_of_all _ fun ω => by rw [bandSum_zero, hb, thresholdCounts]
    | succ i ih =>
      have hlt : a (Fin.succ i) < a i.castSucc := hmono (by exact Nat.lt_succ_self i.val)
      have hA : MeasurableSet (bandSet a (Fin.succ i)) := measurable_bandSet _ _
      have hB : MeasurableSet (thresholdSet (a i.castSucc)) := measurable_thresholdSet _
      have hC : MeasurableSet (thresholdSet (a (Fin.succ i))) := measurable_thresholdSet _
      have hfinA : atomIntensity r (bandSet a (Fin.succ i)) < ⊤ :=
        atomIntensity_bandSet_lt_top hr ha hmono _
      have hfinB : atomIntensity r (thresholdSet (a i.castSucc)) < ⊤ := by
        rw [thresholdSet, atomIntensity_tail hr (ha i.castSucc)]
        exact ENNReal.ofReal_lt_top
      have hfinC : atomIntensity r (thresholdSet (a (Fin.succ i))) < ⊤ := by
        rw [thresholdSet, atomIntensity_tail hr (ha _)]
        exact ENNReal.ofReal_lt_top
      have hdisj : Disjoint (bandSet a (Fin.succ i)) (thresholdSet (a i.castSucc)) := by
        rw [bandSet_succ]
        exact Set.disjoint_left.mpr fun p hp hq => by
          simp only [thresholdSet, mem_prod, mem_univ, true_and, mem_Ici] at hq
          simp only [mem_prod, mem_univ, true_and, mem_Ico] at hp
          exact (not_lt_of_ge hq) hp.2
      have hunion : bandSet a (Fin.succ i) ∪ thresholdSet (a i.castSucc) =
          thresholdSet (a (Fin.succ i)) := by
        rw [bandSet_succ]
        ext p
        simp only [thresholdSet, mem_union, mem_prod, mem_univ, true_and, mem_Ico, mem_Ici]
        constructor
        · rintro (⟨hp, _⟩ | hp) <;> linarith
        · intro hp
          by_cases hpi : a i.castSucc ≤ p.2
          · exact Or.inr hpi
          · exact Or.inl ⟨hp, lt_of_not_ge hpi⟩
      filter_upwards [ae_atomCount_union hξ hA hB hC hfinA hfinB hfinC hdisj hunion, ih]
        with ω hω ihω
      rw [bandSum_succ, ihω]
      exact (hω.trans (add_comm _ _)).symm

/-- Independent band increments have the canonical Poisson cylinder law. -/
theorem map_bandSum {P : Measure Ω} {ξ : Ω → Measure (ℝ × ℝ)} {r : ℝ} (hr : 0 < r)
    (hξ : IsPoissonRandomMeasure P ξ (atomIntensity r)) {k : ℕ} {a : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) (hmono : StrictAnti a) :
    P.map (bandSum ξ a) = poissonCylinderLaw (fun i => r / a i) := by
  let D : Fin k → Ω → ℕ := fun i => atomCount ξ (bandSet a i)
  have hm (i : Fin k) : AEMeasurable (D i) P :=
    (measurable_atomCount hξ.measurable (measurable_bandSet a i)).aemeasurable
  have hind : iIndepFun D P := independent_bandCounts hr hξ ha hmono
  have hlaws (i : Fin k) : P.map (D i) = poissonMeasure
      (poissonCylinderTimeGap (fun i => r / a i) i).toNNReal := by
    simpa only [poissonCylinderTimeGap] using bandCount_law hr hξ ha hmono i
  have hpi : P.map (fun ω i => D i ω) = Measure.pi
      (fun i => poissonMeasure (poissonCylinderTimeGap (fun i => r / a i) i).toNNReal) := by
    rw [hind.map_fun_eq_pi_map hm]
    congr 1
    funext i
    exact hlaws i
  rw [poissonCylinderLaw, ← hpi]
  let S : (Fin k → ℕ) → (Fin k → ℕ) := fun q i => Fin.partialSum q i.succ
  have hS : Measurable S := measurable_of_countable S
  have hv : Measurable (fun ω i => D i ω) :=
    Measurable.of_eval fun i => measurable_atomCount hξ.measurable (measurable_bandSet a i)
  change P.map (S ∘ fun ω i => D i ω) = (P.map fun ω i => D i ω).map S
  rw [Measure.map_map hS hv]

/-- Ordered threshold counts have the canonical finite-dimensional Poisson law. -/
theorem map_thresholdCounts {P : Measure Ω} {ξ : Ω → Measure (ℝ × ℝ)} {r : ℝ} (hr : 0 < r)
    (hξ : IsPoissonRandomMeasure P ξ (atomIntensity r)) {k : ℕ} {a : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) (hmono : StrictAnti a) :
    P.map (thresholdCounts ξ a) = poissonCylinderLaw (fun i => r / a i) := by
  rw [← map_bandSum hr hξ ha hmono]
  apply Measure.map_congr
  filter_upwards [ae_all_iff.2 (ae_bandSum hr hξ ha hmono)] with ω hω
  exact funext fun i => (hω i).symm

end CriticalCauchyCondensation.RankedAtoms.Source

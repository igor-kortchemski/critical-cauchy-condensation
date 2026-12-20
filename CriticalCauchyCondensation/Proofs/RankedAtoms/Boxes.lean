module

public import CriticalCauchyCondensation.Proofs.RankedAtoms.Canonical
public import CriticalCauchyCondensation.Proofs.RankedAtoms.Duality

@[expose] public section

noncomputable section

open BGW MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace CriticalCauchyCondensation.RankedAtoms.Boxes

open BGW.Probability BGW.RandomGrowth
open CriticalCauchyCondensation.RankedAtoms
open CriticalCauchyCondensation.RankedAtoms.Source
open CriticalCauchyCondensation.RankedAtoms.Duality

variable {Ω : Type*} [MeasurableSpace Ω]

def sourceRank (ξ : Ω → Measure (ℝ × ℝ)) (k : ℕ) (ω : Ω) (i : Fin k) : ℝ :=
  atomRank (ξ ω) i.val

private theorem aemeasurable_sourceRank {P : Measure Ω} {ξ : Ω → Measure (ℝ × ℝ)}
    {r : ℝ} (hr : 0 < r) (hξ : IsPoissonRandomMeasure P ξ (atomIntensity r)) (k : ℕ) :
    AEMeasurable (sourceRank ξ k) P :=
  AEMeasurable.of_eval fun i => Duality.aemeasurable_rank hr hξ i.val

private def lowerBox {k : ℕ} (a : Fin k → ℝ) : Set (Fin k → ℝ) :=
  univ.pi (fun i => Iio (a i))

private theorem measurable_lowerBox {k : ℕ} (a : Fin k → ℝ) :
    MeasurableSet (lowerBox a) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Iio

private theorem mem_lowerBox {k : ℕ} {a x : Fin k → ℝ} :
    x ∈ lowerBox a ↔ ∀ i, x i < a i := by
  simp [lowerBox, Set.mem_pi]

private theorem ae_canonicalRank_antitone {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∀ᵐ z ∂Canonical.gapLaw, Antitone (Canonical.rank r k z) := by
  filter_upwards [Canonical.ae_goodGaps] with z hz
  exact Canonical.rank_antitone hr.le hz.1

/-- Ordered rank boxes are exactly the common Poisson count cylinders. -/
private theorem map_sourceRank_ordered {P : Measure Ω} {ξ : Ω → Measure (ℝ × ℝ)}
    {r : ℝ} (hr : 0 < r) (hξ : IsPoissonRandomMeasure P ξ (atomIntensity r))
    {k : ℕ} {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) (hanti : StrictAnti a) :
    P.map (sourceRank ξ k) (lowerBox a) = Canonical.gapLaw.map (Canonical.rank r k) (lowerBox a) := by
  let E : Set (Fin k → ℕ) := univ.pi fun i => Iic i.val
  have hE : MeasurableSet E := MeasurableSet.univ_pi fun _ => measurableSet_Iic
  let t (i : Fin k) : ℝ≥0 := ⟨r / a i, div_nonneg hr.le (ha i).le⟩
  have htpos (i : Fin k) : 0 < t i := NNReal.coe_pos.mp (div_pos hr (ha i))
  have htmono : StrictMono t := by
    intro i j hij
    apply NNReal.coe_lt_coe.mp
    exact div_lt_div_of_pos_left hr (ha j) (hanti hij)
  have hcanonical := Canonical.map_population_ordered t htpos htmono
  change Canonical.gapLaw.map (fun z i => poissonPopulation z (r / a i)) =
    poissonCylinderLaw (fun i => r / a i) at hcanonical
  calc
    P.map (sourceRank ξ k) (lowerBox a) = P.map (thresholdCounts ξ a) E := by
      have hm : Measurable (thresholdCounts ξ a) := Measurable.of_eval fun i =>
        measurable_atomCount hξ.measurable (measurable_thresholdSet (a i))
      rw [Measure.map_apply_of_aemeasurable (aemeasurable_sourceRank hr hξ k) (measurable_lowerBox a),
        Measure.map_apply hm hE]
      apply measure_congr
      filter_upwards [ae_all_iff.2 fun i : Fin k => ae_rank_good hr hξ i.val (ha i)] with ω hω
      simp only [mem_preimage, mem_lowerBox, E, Set.mem_pi, mem_univ, forall_true_left, mem_Iic]
      exact propext (forall_congr' fun i => (hω i).2)
    _ = Canonical.gapLaw.map (fun z i => poissonPopulation z (r / a i)) E := by
      rw [map_thresholdCounts hr hξ ha hanti, hcanonical]
    _ = Canonical.gapLaw.map (Canonical.rank r k) (lowerBox a) := by
      rw [Measure.map_apply (Canonical.measurable_rank r k) (measurable_lowerBox a),
        Measure.map_apply (Measurable.of_eval fun i =>
          measurable_poissonPopulation (r / a i)) hE]
      apply measure_congr
      filter_upwards [Canonical.ae_goodGaps] with z hz
      simp only [mem_preimage, mem_lowerBox, E, Set.mem_pi, mem_univ, forall_true_left, mem_Iic]
      exact propext (forall_congr' fun i => (Canonical.rank_lt_iff_population hr hz (ha i) i).symm)

/-- Prefix minimum used to remove redundant rank constraints. -/
noncomputable def prefixMin {k : ℕ} (a : Fin k → ℝ) (i : Fin k) : ℝ :=
  (Finset.univ.filter (fun j => j ≤ i)).inf' ⟨i, by simp⟩ a

private theorem prefixMin_le {k : ℕ} (a : Fin k → ℝ) {i j : Fin k} (hji : j ≤ i) :
    prefixMin a i ≤ a j := by
  apply Finset.inf'_le
  simp [hji]

private theorem le_prefixMin {k : ℕ} {a : Fin k → ℝ} {i : Fin k} {c : ℝ}
    (hc : ∀ j, j ≤ i → c ≤ a j) : c ≤ prefixMin a i := by
  apply Finset.le_inf'
  intro j hj
  exact hc j (by simpa using hj)

private theorem prefixMin_pos {k : ℕ} {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) (i : Fin k) :
    0 < prefixMin a i := by
  apply (Finset.lt_inf'_iff _).2
  intro j hj
  exact ha j

private theorem prefixMin_antitone {k : ℕ} (a : Fin k → ℝ) : Antitone (prefixMin a) := by
  intro i j hij
  apply le_prefixMin
  intro l hlj
  exact prefixMin_le a (hlj.trans hij)

private theorem box_prefix {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {k : ℕ} {f : Ω' → Fin k → ℝ} (hf : AEMeasurable f Q)
    (hanti : ∀ᵐ ω ∂Q, Antitone (f ω)) (a : Fin k → ℝ) :
    Q.map f (lowerBox a) = Q.map f (lowerBox (prefixMin a)) := by
  rw [Measure.map_apply_of_aemeasurable hf (measurable_lowerBox a),
    Measure.map_apply_of_aemeasurable hf (measurable_lowerBox (prefixMin a))]
  apply measure_congr
  filter_upwards [hanti] with ω hω
  simp only [mem_preimage, mem_lowerBox]
  apply propext
  constructor
  · intro h i
    apply (Finset.lt_inf'_iff _).2
    intro j hj
    have hji : j ≤ i := by simpa using hj
    exact (hω hji).trans_lt (h j)
  · intro h i
    exact (h i).trans_le (prefixMin_le a (le_refl i))

private theorem box_of_nonpos {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {k : ℕ} {f : Ω' → Fin k → ℝ} (hf : AEMeasurable f Q)
    (hnonneg : ∀ᵐ ω ∂Q, ∀ i, 0 ≤ f ω i) {a : Fin k → ℝ} {i : Fin k} (hi : a i ≤ 0) :
    Q.map f (lowerBox a) = 0 := by
  rw [Measure.map_apply_of_aemeasurable hf (measurable_lowerBox a), ← measure_empty (μ := Q)]
  apply measure_congr
  filter_upwards [hnonneg] with ω hω
  simp only [mem_preimage, mem_lowerBox, mem_empty_iff_false]
  exact propext (iff_false_intro fun h => (not_lt_of_ge (hi.trans (hω i))) (h i))

private def perturb {k : ℕ} (b : Fin k → ℝ) (n : ℕ) (i : Fin k) : ℝ :=
  b i - ((n : ℝ) + 1)⁻¹ * ((i.val : ℝ) + 1)

private theorem perturb_le {k : ℕ} (b : Fin k → ℝ) (n : ℕ) (i : Fin k) :
    perturb b n i ≤ b i :=
  sub_le_self _ (by positivity)

private theorem tendsto_offset (i : ℕ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * ((i : ℝ) + 1)) atTop (𝓝 0) := by
  simpa only [one_div, zero_mul] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ((i : ℝ) + 1)

private theorem perturb_pos_eventually {k : ℕ} {b : Fin k → ℝ} (hb : ∀ i, 0 < b i) :
    ∀ᶠ n : ℕ in atTop, ∀ i, 0 < perturb b n i := by
  apply eventually_all.2
  intro i
  filter_upwards [(tendsto_offset i.val).eventually (gt_mem_nhds (hb i))] with n hn
  exact sub_pos.mpr hn

private theorem perturb_strictAnti {k : ℕ} {b : Fin k → ℝ} (hb : Antitone b) (n : ℕ) :
    StrictAnti (perturb b n) := by
  intro i j hij
  have hc : (i.val : ℝ) + 1 < (j.val : ℝ) + 1 := by
    have hcast : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast (show i.val < j.val from hij)
    linarith
  have hoffset := mul_lt_mul_of_pos_left hc (show 0 < ((n : ℝ) + 1)⁻¹ by positivity)
  have hbase := hb hij.le
  unfold perturb
  linarith only [hoffset, hbase]

private theorem perturb_mono {k : ℕ} (b : Fin k → ℝ) : Monotone (perturb b) := by
  intro m n hmn i
  have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ := by
    apply inv_anti₀ (by positivity)
    have hcast : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    linarith
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right hinv (by positivity)) _

private theorem tendsto_perturb {k : ℕ} (b : Fin k → ℝ) :
    Tendsto (perturb b) atTop (𝓝 b) := by
  apply tendsto_pi_nhds.2
  intro i
  simpa only [perturb, sub_zero] using tendsto_const_nhds.sub (tendsto_offset i.val)

private theorem iUnion_perturb {k : ℕ} (b : Fin k → ℝ) :
    (⋃ n, lowerBox (perturb b n)) = lowerBox b := by
  ext x
  simp only [mem_iUnion, mem_lowerBox]
  constructor
  · rintro ⟨n, hn⟩ i
    exact (hn i).trans_le (perturb_le b n i)
  · intro hx
    have hev : ∀ᶠ n : ℕ in atTop, ∀ i, x i < perturb b n i := by
      apply eventually_all.2
      intro i
      exact ((tendsto_pi_nhds.1 (tendsto_perturb b) i).eventually (lt_mem_nhds (hx i)))
    exact hev.exists

/-- Rank laws agree on every open lower box. -/
private theorem map_sourceRank_box {P : Measure Ω} {ξ : Ω → Measure (ℝ × ℝ)}
    {r : ℝ} (hr : 0 < r) (hξ : IsPoissonRandomMeasure P ξ (atomIntensity r))
    {k : ℕ} (a : Fin k → ℝ) :
    P.map (sourceRank ξ k) (lowerBox a) = Canonical.gapLaw.map (Canonical.rank r k) (lowerBox a) := by
  have hs := aemeasurable_sourceRank hr hξ k
  have hc := (Canonical.measurable_rank r k).aemeasurable (μ := Canonical.gapLaw)
  by_cases ha : ∃ i, a i ≤ 0
  · obtain ⟨i, hi⟩ := ha
    rw [box_of_nonpos hs (ae_of_all _ fun ω j => rank_nonneg (ξ ω) j.val) hi,
      box_of_nonpos hc _ hi]
    filter_upwards [Canonical.ae_goodGaps] with z hz
    exact fun j => (div_pos hr (Canonical.partialSum_succ_pos hz.1 j.val)).le
  · have ha : ∀ i, 0 < a i := fun i => lt_of_not_ge (fun h => ha ⟨i, h⟩)
    rw [box_prefix hs (ae_rank_antitone hr hξ k), box_prefix hc (ae_canonicalRank_antitone hr k)]
    let b := prefixMin a
    have hb : Antitone b := prefixMin_antitone a
    have hbpos : ∀ i, 0 < b i := prefixMin_pos ha
    let S : ℕ → Set (Fin k → ℝ) := fun n => lowerBox (perturb b n)
    have hcommon : ∀ᶠ n : ℕ in atTop,
        P.map (sourceRank ξ k) (S n) = Canonical.gapLaw.map (Canonical.rank r k) (S n) := by
      filter_upwards [perturb_pos_eventually hbpos] with n hn
      exact map_sourceRank_ordered hr hξ hn (perturb_strictAnti hb n)
    have hmonoS : Monotone S := by
      intro m n hmn x hx
      exact mem_lowerBox.mpr fun i => (mem_lowerBox.mp hx i).trans_le (perturb_mono b hmn i)
    have hleft := tendsto_measure_iUnion_atTop (μ := P.map (sourceRank ξ k)) hmonoS
    have hright := tendsto_measure_iUnion_atTop (μ := Canonical.gapLaw.map (Canonical.rank r k)) hmonoS
    change Tendsto _ _ (𝓝 (P.map (sourceRank ξ k) (⋃ n, lowerBox (perturb b n)))) at hleft
    change Tendsto _ _ (𝓝 (Canonical.gapLaw.map (Canonical.rank r k) (⋃ n, lowerBox (perturb b n)))) at hright
    rw [iUnion_perturb] at hleft hright
    exact tendsto_nhds_unique (hleft.congr' hcommon) hright

private theorem isCountablySpanning_Iio :
    IsCountablySpanning (Set.range (Iio : ℝ → Set ℝ)) := by
  refine ⟨fun n : ℕ => Iio (n : ℝ), fun n => ⟨n, rfl⟩, ?_⟩
  ext x
  simp only [mem_iUnion, mem_Iio, mem_univ, iff_true]
  exact exists_nat_gt x

/-- The source ranks have the canonical exponential-arrival law. -/
theorem map_sourceRank {P : Measure Ω} {ξ : Ω → Measure (ℝ × ℝ)}
    {r : ℝ} (hr : 0 < r) (hξ : IsPoissonRandomMeasure P ξ (atomIntensity r)) (k : ℕ) :
    P.map (sourceRank ξ k) = Canonical.gapLaw.map (Canonical.rank r k) := by
  let _ : IsProbabilityMeasure P := (hξ.indep 0 Fin.elim0 (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun i j => Fin.elim0 i)).isProbabilityMeasure
  apply ext_of_generate_finite
    (Set.univ.pi '' Set.univ.pi (fun _ : Fin k => Set.range (Iio : ℝ → Set ℝ)))
    (generateFrom_eq_pi (fun _ => (borel_eq_generateFrom_Iio ℝ).symm)
      (fun _ => isCountablySpanning_Iio)).symm
    (IsPiSystem.pi fun _ => isPiSystem_Iio)
  · rintro s ⟨S, hS, rfl⟩
    obtain ⟨a, rfl⟩ : ∃ a : Fin k → ℝ, (fun i => Iio (a i)) = S := by
      choose a ha using fun i => hS i (mem_univ i)
      exact ⟨a, funext ha⟩
    exact map_sourceRank_box hr hξ a
  · rw [Measure.map_apply_of_aemeasurable (aemeasurable_sourceRank hr hξ k) .univ,
      Measure.map_apply (Canonical.measurable_rank r k) .univ]
    simp

end CriticalCauchyCondensation.RankedAtoms.Boxes

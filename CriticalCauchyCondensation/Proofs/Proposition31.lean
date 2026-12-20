module

public import CriticalCauchyCondensation.Proofs.Theorem30
public import BGW.Analysis.RegularVariation.GeneratingTauberianAbelianAux
public import BGW.Probability.WeakConvergence
public import BGW.StableTrees.LongExtractionCutContinuity
import all BGW.StableTrees.IndexOne.LadderTimesAuxCenter

import all BGW.Looptrees.TailTreeMaximum

/-!
# Proof of Proposition 31

The tree is transported to the meander by the first-passage coding.  The stopped
path is obtained from Theorem 30 by a moving stopped cut; the terminal step has
size at most one after scaling.
-/

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccProposition31ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccProposition31GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccProposition31MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

private theorem rightTail_stepLaw_eq (μ : PMF ℕ) {x : ℝ} (_hx : 0 ≤ x) :
    rightTail (stepLaw μ) x = μ.toMeasure.real (Ici ⌈x + 1⌉₊) := by
  rw [rightTail, measureReal_def, stepLaw, Measure.map_apply (measurable_of_countable _)
    MeasurableSet.of_discrete, measureReal_def]
  congr 2
  ext k
  simp only [mem_preimage, mem_ofPred_eq, mem_Ici]
  push_cast
  constructor
  · intro h
    have h' : x + 1 ≤ (k : ℝ) := by linarith
    exact Nat.ceil_le.mpr h'
  · intro h
    have h' : x + 1 ≤ (k : ℝ) := Nat.ceil_le.mp h
    linarith

private theorem hμ_to_HX (hμ : Hμ μ L) : HX (stepLaw μ) L := by
  refine ⟨Attraction.stepLaw_lt_neg_one μ, Attraction.integrable_stepLaw hμ.critical,
    Attraction.mean_stepLaw hμ.critical, hμ.slow, ?_⟩
  let N : ℝ → ℕ := fun x => ⌈x + 1⌉₊
  let NR : ℝ → ℝ := fun x => (N x : ℝ)
  have hytop : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  have hNtop : Tendsto N atTop atTop := tendsto_nat_ceil_atTop.comp hytop
  have hNratio : Tendsto (fun x => NR x / x) atTop (𝓝 1) := by
    have hc := (tendsto_nat_ceil_div_atTop (R := ℝ)).comp hytop
    have hfac0 := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
    have hfac : Tendsto (fun x : ℝ => (x + 1) / x) atTop (𝓝 (1 + 0)) := by
      apply hfac0.congr'
      filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
      field_simp
    norm_num at hfac
    have h := hc.mul hfac
    simp only [mul_one] at h
    apply h.congr'
    filter_upwards [eventually_ne_atTop (0 : ℝ),
      (eventually_ge_atTop (0 : ℝ)).mono fun x hx => show x + 1 ≠ 0 by positivity] with x hx hx1
    dsimp [NR, N]
    field_simp
  have hNinv : Tendsto (fun x => (NR x / x)⁻¹) atTop (𝓝 1) := by
    convert hNratio.inv₀ one_ne_zero using 1 ; norm_num
  have hLs : Tendsto (fun x => L (NR x) / L x) atTop (𝓝 1) :=
    WienerHopfTauberian.tendsto_slow_ratio hμ.slow.measurable
      (fun x hx => (hμ.slow.pos x hx).le) hμ.slow.variation one_pos hNratio
  have ht := hμ.tail.comp hNtop
  change Tendsto (fun x => μ.toMeasure.real (Ici (N x)) / (L (N x) / N x))
    atTop (𝓝 1) at ht
  have hp := (ht.mul hLs).mul hNinv
  change Tendsto (fun x => rightTail (stepLaw μ) x / (L x / x)) atTop (𝓝 1)
  convert hp.congr' ?_ using 1 <;> norm_num
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hx1 : 1 ≤ N x := by
    dsimp [N]
    exact Nat.one_le_ceil_iff.mpr (by linarith)
  have hNx : (1 : ℝ) ≤ NR x := by
    change (1 : ℝ) ≤ (N x : ℕ)
    exact_mod_cast hx1
  have hN0 : NR x ≠ 0 := by positivity
  have hLx : L x ≠ 0 := (hμ.slow.pos x hx0).ne'
  have hLN : L (NR x) ≠ 0 := (hμ.slow.pos (NR x) (zero_lt_one.trans_le hNx)).ne'
  rw [rightTail_stepLaw_eq μ hx0.le]
  change (μ.toMeasure.real (Ici (N x)) / (L (N x) / N x) * (L (NR x) / L x) *
      (x / NR x)) = μ.toMeasure.real (Ici (N x)) / (L x / x)
  dsimp [NR] at hLN ⊢
  field_simp [hLN]

private theorem hμ_pmf_one_ne_one (hμ : Hμ μ L) : μ 1 ≠ 1 := by
  intro h
  have hone : μ.toMeasure ({1} : Set ℕ) = 1 := by
    simpa only [PMF.toMeasure_apply_singleton μ 1 (measurableSet_singleton 1)] using h
  obtain ⟨m, hm, htail⟩ := ((eventually_ge_atTop (2 : ℕ)).and
    (hμ.tail.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)))).exists
  have hnull : μ.toMeasure (Ici m) = 0 := by
    apply measure_mono_null (t := ({1} : Set ℕ)ᶜ)
    · intro k hk hk1
      have hkm : m ≤ k := hk
      have he : k = 1 := mem_singleton_iff.mp hk1
      omega
    · exact (prob_compl_eq_zero_iff (measurableSet_singleton 1)).2 hone
  simp [Measure.real, hnull] at htail

/-- After the first hit, the tree path is held at zero. -/
private def stoppedPosition (ω : Increments) (j : ℕ) : ℤ :=
  if j ≤ (ζ ω).toNat then W ω j else 0

private def stopTime (T : ℝ≥0) (r : ℝ) : ℝ := max 0 (min (1 + r) (T : ℝ))

private theorem stopTime_nonneg (T : ℝ≥0) (r : ℝ) : 0 ≤ stopTime T r := le_max_left _ _

private theorem stopTime_le (T : ℝ≥0) (r : ℝ) : stopTime T r ≤ (T : ℝ) :=
  max_le T.coe_nonneg (min_le_right _ _)

private theorem continuous_stopTime (T : ℝ≥0) : Continuous (fun r : ℝ => stopTime T r) := by
  unfold stopTime
  fun_prop

/-- A moving stopped cut, paired with the lifetime that supplies its cut time. -/
private def cutPair (T : ℝ≥0) (p : D (T : ℝ) ℝ × ℝ) : D (T : ℝ) ℝ × ℝ :=
  (translatedStoppedCut T p.1
    ⟨0, le_rfl, T.coe_nonneg⟩
    ⟨stopTime T p.2, stopTime_nonneg T p.2, stopTime_le T p.2⟩
    (stopTime_nonneg T p.2), p.2)

private theorem walkPathD_eval_zero {w : ℕ → ℤ} (hw : w 0 = 0) (n : ℕ) (B : ℝ) :
    (walkPathD n B w).val 0 = 0 := by
  change (if ⌊(n : ℝ) * (0 - 1)⌋ < 0 then 0 else (w (⌊(n : ℝ) * (0 - 1)⌋).toNat : ℝ) / B) = 0
  split_ifs with h
  · rfl
  · have hn : ⌊(n : ℝ) * (0 - 1)⌋ ≤ 0 := Int.floor_nonpos (by simp)
    have heq : ⌊(n : ℝ) * (0 - 1)⌋ = 0 := le_antisymm hn (le_of_not_gt h)
    rw [heq]
    simp [hw]

private theorem stop_stopTime (T : ℝ≥0) {r : ℝ} (hr : 0 ≤ 1 + r)
    (f : D (T : ℝ) ℝ) : stop (stopTime T r) f = stop (1 + r) f := by
  ext t
  apply congrArg f
  apply Subtype.ext
  change max 0 (min (t : ℝ) (stopTime T r)) = max 0 (min (t : ℝ) (1 + r))
  by_cases hc : 1 + r ≤ (T : ℝ)
  · simp only [stopTime, min_eq_left hc, max_eq_right hr,
      max_eq_right (le_min t.2.1 hr)]
  · have hc' : (T : ℝ) < 1 + r := lt_of_not_ge hc
    have ht : (t : ℝ) ≤ 1 + r := t.2.2.trans hc'.le
    simp only [stopTime, min_eq_right hc'.le, max_eq_right T.coe_nonneg,
      min_eq_left ht]
    rw [min_eq_left t.2.2, max_eq_right t.2.1]

private theorem cutPair_walkPathD (T : ℝ≥0) (n : ℕ) (B : ℝ) {w : ℕ → ℤ}
    (hw : w 0 = 0) (r : ℝ) (hr : 0 ≤ 1 + r) :
    (cutPair T ((walkPathD n B w).restrict T, r)).1 =
      stop (1 + r) ((walkPathD n B w).restrict T) := by
  rw [← stop_stopTime T hr]
  ext t
  rw [cutPair, translatedStoppedCut_apply]
  have hz : (walkPathD n B w).restrict T
      (⟨0, le_rfl, T.coe_nonneg⟩ : Icc (0 : ℝ) (T : ℝ)) = 0 :=
    walkPathD_eval_zero hw n B
  rw [hz, sub_zero]
  apply congrArg ((walkPathD n B w).restrict T)
  apply Subtype.ext
  simp [stopTime_nonneg, t.2.1]

private theorem continuousAt_descent_restrict (T : ℝ≥0) (r : ℝ)
    (t : Icc (0 : ℝ) (T : ℝ)) (ht : (t : ℝ) ≠ 1) :
    ContinuousAt (fun s => (descent false r).restrict T s) t := by
  rcases lt_or_gt_of_ne ht with ht | ht
  · have he : ∀ᶠ s : Icc (0 : ℝ) (T : ℝ) in 𝓝 t, (s : ℝ) < 1 :=
      (isOpen_lt continuous_subtype_val continuous_const).mem_nhds ht
    apply ContinuousAt.congr_of_eventuallyEq continuousAt_const
    filter_upwards [he] with s hs
    change (if (1 : ℝ) ≤ (s : ℝ) then (1 : ℝ) else 0) *
      (r - ((s : ℝ) - 1)) = 0
    simp only [not_le_of_gt hs, ↓reduceIte, zero_mul]
  · have he : ∀ᶠ s : Icc (0 : ℝ) (T : ℝ) in 𝓝 t, (1 : ℝ) < (s : ℝ) :=
      (isOpen_lt continuous_const continuous_subtype_val).mem_nhds ht
    apply (by fun_prop : ContinuousAt
      (fun s : Icc (0 : ℝ) (T : ℝ) => r - ((s : ℝ) - 1)) t).congr_of_eventuallyEq
    filter_upwards [he] with s hs
    change (if (1 : ℝ) ≤ (s : ℝ) then (1 : ℝ) else 0) *
      (r - ((s : ℝ) - 1)) = r - ((s : ℝ) - 1)
    simp only [le_of_lt hs, ↓reduceIte, one_mul]

private theorem continuousAt_terminal_cut (T : ℝ≥0) (r : ℝ) {d : Icc (0 : ℝ) (T : ℝ)}
    (hd : ContinuousAt (fun s => (descent false r).restrict T s) d) :
    ContinuousAt
      (translatedStoppedCut T ((descent false r).restrict T)
        ⟨0, le_rfl, T.coe_nonneg⟩ d (by exact d.2.1))
      ⟨T, T.2, le_rfl⟩ := by
  by_cases hdT : (d : ℝ) < (T : ℝ)
  · have he : ∀ᶠ s : Icc (0 : ℝ) (T : ℝ) in 𝓝 ⟨T, T.2, le_rfl⟩,
        (d : ℝ) < (s : ℝ) :=
      (isOpen_lt continuous_const continuous_subtype_val).mem_nhds hdT
    apply ContinuousAt.congr_of_eventuallyEq
      (f := fun _ : Icc (0 : ℝ) (T : ℝ) =>
        (descent false r).restrict T d - (descent false r).restrict T ⟨0, le_rfl, T.coe_nonneg⟩)
      continuousAt_const
    filter_upwards [he] with s hs
    rw [translatedStoppedCut_apply]
    simp only [zero_add, min_eq_right hs.le]
  · have hdT : (d : ℝ) = (T : ℝ) := le_antisymm d.2.2 (le_of_not_gt hdT)
    have heq : (⟨T, T.2, le_rfl⟩ : Icc (0 : ℝ) (T : ℝ)) = d := Subtype.ext hdT.symm
    have hd' : ContinuousAt (fun s => (descent false r).restrict T s)
        (⟨T, T.2, le_rfl⟩ : Icc (0 : ℝ) (T : ℝ)) := by
      simpa only [heq] using hd
    have hcf : ContinuousAt (fun s : Icc (0 : ℝ) (T : ℝ) =>
        (descent false r).restrict T s -
          (descent false r).restrict T ⟨0, le_rfl, T.coe_nonneg⟩)
        (⟨T, T.2, le_rfl⟩ : Icc (0 : ℝ) (T : ℝ)) := by
      convert hd'.sub continuousAt_const using 1
    apply hcf.congr_of_eventuallyEq
    filter_upwards [] with s
    rw [translatedStoppedCut_apply]
    simp only [zero_add]
    have hsmin : (⟨min (s : ℝ) (d : ℝ),
        le_min s.2.1 d.2.1, (min_le_right _ _).trans d.2.2⟩ :
        Icc (0 : ℝ) (T : ℝ)) = s := by
      apply Subtype.ext
      exact min_eq_left (s.2.2.trans_eq hdT.symm)
    rw [hsmin]

/-- The moving cut is continuous at the unstopped limiting descent, on the
Pareto support.  This is the continuous-mapping input for Proposition 31. -/
private theorem continuousAt_cutPair_descent (T : ℝ≥0) (hT : 2 ≤ (T : ℝ))
    {r : ℝ} (hr : 1 ≤ r) : ContinuousAt (cutPair T) ((descent false r).restrict T, r) := by
  apply ContinuousAt.prodMk ?_ continuousAt_snd
  change Tendsto (fun p : D (T : ℝ) ℝ × ℝ => (cutPair T p).1)
    (𝓝 ((descent false r).restrict T, r))
    (𝓝 (translatedStoppedCut T ((descent false r).restrict T)
      ⟨0, le_rfl, T.coe_nonneg⟩
      ⟨stopTime T r, stopTime_nonneg T r, stopTime_le T r⟩ (stopTime_nonneg T r)))
  rw [tendsto_nhds_iff_seq_tendsto]
  intro u hu
  let g : Icc (0 : ℝ) (T : ℝ) := ⟨0, le_rfl, T.coe_nonneg⟩
  let z : ℝ → Icc (0 : ℝ) (T : ℝ) := fun x =>
    ⟨stopTime T x, stopTime_nonneg T x, stopTime_le T x⟩
  have hz2 : 2 ≤ (z r : ℝ) := by
    have hm : 2 ≤ min (1 + r) (T : ℝ) := le_min (by linarith) hT
    exact hm.trans (le_max_right _ _)
  have hgd : g < z r := by
    change (0 : ℝ) < stopTime T r
    linarith
  have hu1 : Tendsto (fun n => (u n).1) atTop (𝓝 ((descent false r).restrict T)) :=
    continuous_fst.continuousAt.tendsto.comp hu
  have hu2 : Tendsto (fun n => (u n).2) atTop (𝓝 r) :=
    continuous_snd.continuousAt.tendsto.comp hu
  have hstop : Continuous (fun x : ℝ => stopTime T x) := by
    unfold stopTime
    fun_prop
  have hz : Tendsto (fun n => (z ((u n).2) : ℝ)) atTop (𝓝 (z r : ℝ)) := by
    exact hstop.continuousAt.tendsto.comp hu2
  have hg : ContinuousAt (fun s => (descent false r).restrict T s) g := by
    apply continuousAt_descent_restrict
    change (0 : ℝ) ≠ 1
    norm_num
  have hd : ContinuousAt (fun s => (descent false r).restrict T s) (z r) := by
    apply continuousAt_descent_restrict
    change stopTime T r ≠ 1
    linarith
  have hc := continuousAt_terminal_cut T r hd
  have hcut := tendsto_translatedStoppedCut T hu1 (fun _ => g) (fun n => z ((u n).2))
    (fun _ => stopTime_nonneg _ _) hgd (by simp [g]) hz hg hd hc
  simpa [cutPair, g, z, Function.comp_def] using hcut

private def fullObserve (T : ℝ≥0) (n : ℕ) (B : ℝ) (ω : Increments) :
    D (T : ℝ) ℝ × ℝ :=
  ((walkPathD n B (W ω)).restrict T, ((ζ ω).toNat : ℝ) / n)

private def stoppedObserve (T : ℝ≥0) (n : ℕ) (B : ℝ) (ω : Increments) :
    D (T : ℝ) ℝ × ℝ :=
  ((walkPathD n B (stoppedPosition ω)).restrict T, ((ζ ω).toNat : ℝ) / n)

private theorem measurable_walkPathD_restrict {Ω : Type*} [MeasurableSpace Ω]
    {w : Ω → ℕ → ℤ} (hw : ∀ j, Measurable fun x => w x j) (T : ℝ≥0) (n : ℕ) (B : ℝ) :
    Measurable (fun x => (walkPathD n B (w x)).restrict T) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap _ (inferInstance : MeasurableSpace (D (T : ℝ) ℝ)) ≤ _
  rw [measurableSpace_eq_iSup_comap_eval (T := (T : ℝ)) (E := ℝ)
    (S := Set.univ) dense_univ T.coe_nonneg (by simp)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def]
  intro t _
  let j := ⌊(n : ℝ) * ((t : ℝ) - 1)⌋
  change MeasurableSpace.comap (fun x : Ω =>
    if j < 0 then 0 else (w x j.toNat : ℝ) / B) _ ≤ _
  by_cases hj : j < 0
  · simpa only [hj, ite_true] using (measurable_const (a := (0 : ℝ))).comap_le
  · simp only [hj, ite_false]
    exact (((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (hw j.toNat)).div_const B).comap_le

private theorem measurable_stoppedPosition_apply (j : ℕ) :
    Measurable (fun ω => stoppedPosition ω j) := by
  apply Measurable.ite
  · exact measurableSet_le measurable_const
      ((measurable_of_countable (fun k : ℕ∞ => k.toNat)).comp measurable_walkHitting)
  · exact measurable_walkPath j
  · exact measurable_const

private theorem measurable_stoppedPosition : Measurable stoppedPosition :=
  Measurable.of_eval measurable_stoppedPosition_apply

private theorem measurable_fullObserve (T : ℝ≥0) (n : ℕ) (B : ℝ) :
    Measurable (fullObserve T n B) := by
  apply Measurable.prodMk
  · exact measurable_walkPathD_restrict (fun _ => measurable_walkPath _) T n B
  · exact ((measurable_of_countable (fun k : ℕ∞ => (k.toNat : ℝ))).comp
      measurable_walkHitting).div_const _

private theorem measurable_stoppedObserve (T : ℝ≥0) (n : ℕ) (B : ℝ) :
    Measurable (stoppedObserve T n B) := by
  apply Measurable.prodMk
  · exact measurable_walkPathD_restrict (fun j => measurable_stoppedPosition_apply j) T n B
  · exact ((measurable_of_countable (fun k : ℕ∞ => (k.toNat : ℝ))).comp
      measurable_walkHitting).div_const _

private theorem measurable_cutPair (T : ℝ≥0) : Measurable (cutPair T) := by
  apply Measurable.prodMk ?_ measurable_snd
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap _ (inferInstance : MeasurableSpace (D (T : ℝ) ℝ)) ≤ _
  rw [measurableSpace_eq_iSup_comap_eval (T := (T : ℝ)) (E := ℝ)
    (S := Set.univ) dense_univ T.coe_nonneg (by simp)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def]
  intro t _
  simp only [translatedStoppedCut_apply, zero_add]
  have ht : Measurable (fun p : D (T : ℝ) ℝ × ℝ =>
      (⟨min (t : ℝ) (stopTime T p.2), le_min t.2.1 (stopTime_nonneg T p.2),
        (min_le_right _ _).trans (stopTime_le T p.2)⟩ : Icc (0 : ℝ) (T : ℝ))) := by
    apply Measurable.subtype_mk
    exact measurable_const.min ((continuous_stopTime T).measurable.comp measurable_snd)
  have he : Measurable (fun p : D (T : ℝ) ℝ × ℝ =>
      p.1 (⟨min (t : ℝ) (stopTime T p.2), le_min t.2.1 (stopTime_nonneg T p.2),
        (min_le_right _ _).trans (stopTime_le T p.2)⟩ : Icc (0 : ℝ) (T : ℝ))) :=
    measurable_eval₂.comp (measurable_fst.prodMk ht)
  have hz : Measurable (fun p : D (T : ℝ) ℝ × ℝ =>
      p.1 ⟨0, le_rfl, T.coe_nonneg⟩) := (measurable_eval _).comp measurable_fst
  change MeasurableSpace.comap (fun p : D (T : ℝ) ℝ × ℝ =>
    p.1 (⟨min (t : ℝ) (stopTime T p.2), le_min t.2.1 (stopTime_nonneg T p.2),
      (min_le_right _ _).trans (stopTime_le T p.2)⟩ : Icc (0 : ℝ) (T : ℝ)) -
    p.1 ⟨0, le_rfl, T.coe_nonneg⟩) _ ≤ _
  exact (he.sub hz).comap_le

private theorem measurable_descent_pair (T : ℝ≥0) :
    Measurable (fun r : ℝ => ((descent false r).restrict T, r)) := by
  have hEq : (fun r : ℝ => ((descent false r).restrict T, r)) =
      (fun r : ℝ => (shiftedParetoPath (T : ℝ) 1 r, r / 1)) := by
    funext r
    congr 1
    · ext t
      rw [shiftedParetoPath_apply]
      change (if (1 : ℝ) ≤ (t : ℝ) then (1 : ℝ) else 0) * (r - ((t : ℝ) - 1)) = _
      split_ifs <;> simp
    · simp
  rw [hEq]
  exact measurable_jointShiftedParetoPath _ _

private theorem cutPair_eq_stop (T : ℝ≥0) (f : D (T : ℝ) ℝ) (r : ℝ)
    (hr : 0 ≤ 1 + r) (hf : f ⟨0, le_rfl, T.coe_nonneg⟩ = 0) :
    (cutPair T (f, r)).1 = stop (1 + r) f := by
  rw [← stop_stopTime T hr]
  ext t
  rw [cutPair, translatedStoppedCut_apply, hf, sub_zero]
  apply congrArg f
  apply Subtype.ext
  simp [stopTime_nonneg, t.2.1]

private theorem stop_descent (T : ℝ≥0) (r : ℝ) :
    stop (1 + r) ((descent false r).restrict T) = (descent true r).restrict T := by
  ext t
  change (if (1 : ℝ) ≤ max 0 (min (t : ℝ) (1 + r)) then (1 : ℝ) else 0) *
      (r - (max 0 (min (t : ℝ) (1 + r)) - 1)) =
    (if (1 : ℝ) ≤ (t : ℝ) then (1 : ℝ) else 0) * max (r - ((t : ℝ) - 1)) 0
  by_cases ht : (1 : ℝ) ≤ (t : ℝ)
  · by_cases htc : (t : ℝ) ≤ 1 + r
    · rw [min_eq_left htc, max_eq_right t.2.1]
      simp only [ht, ↓reduceIte, one_mul,
        max_eq_left (by linarith : 0 ≤ r - ((t : ℝ) - 1))]
    · have hneg : r - ((t : ℝ) - 1) < 0 := by linarith
      simp only [ht, ↓reduceIte, one_mul, max_eq_right hneg.le]
      by_cases hc : (1 : ℝ) ≤ 1 + r
      · rw [min_eq_right (le_of_not_ge htc), max_eq_right (zero_le_one.trans hc)]
        simp only [hc, ↓reduceIte, one_mul]
        ring
      · have hc' : 1 + r < 1 := lt_of_not_ge hc
        rw [min_eq_right (le_of_not_ge htc)]
        have hz : max 0 (1 + r) < 1 := max_lt zero_lt_one hc'
        simp only [hz.not_ge, ↓reduceIte, zero_mul]
  · have ht' : (t : ℝ) < 1 := lt_of_not_ge ht
    have hle : max 0 (min (t : ℝ) (1 + r)) ≤ (t : ℝ) :=
      max_le t.2.1 (min_le_left _ _)
    have hlt : max 0 (min (t : ℝ) (1 + r)) < 1 := hle.trans_lt ht'
    simp only [not_le_of_gt hlt, ht, ↓reduceIte, zero_mul]

private theorem cutPair_descent (T : ℝ≥0) (r : ℝ) (hr : 0 ≤ 1 + r) :
    cutPair T ((descent false r).restrict T, r) = ((descent true r).restrict T, r) := by
  apply Prod.ext
  · apply Eq.trans (cutPair_eq_stop T ((descent false r).restrict T) r hr ?_)
    · exact stop_descent T r
    · change (if (1 : ℝ) ≤ (0 : ℝ) then (1 : ℝ) else 0) * (r - ((0 : ℝ) - 1)) = 0
      norm_num
  · rfl

private theorem ae_one_le_JLaw : ∀ᵐ r ∂JLaw, 1 ≤ r := by
  rw [ae_iff]
  change (paretoMeasure 1 1) {r : ℝ | ¬1 ≤ r} = 0
  have heq : {r : ℝ | ¬1 ≤ r} = Iio 1 := by ext r; simp [not_le]
  rw [heq, paretoMeasure, withDensity_apply _ measurableSet_Iio]
  exact lintegral_paretoPDF_of_le le_rfl

private theorem cut_limit (hν : HX ν L) (ha : IsNorming ν a) (m : ℕ) :
    let T : ℝ≥0 := (m : ℝ≥0) + 2
    Tendsto (fun n => ((conditionedPathLaw ν n).map
        (fullObserve T n |b ν a n|)).map (cutPair T)) atTop
      (𝓝 ((paretoJumpLaw one_pos one_pos).map
        (fun r : ℝ => ((descent true r).restrict T, r)))) := by
  let T : ℝ≥0 := (m : ℝ≥0) + 2
  let Gfalse : ℝ → D (T : ℝ) ℝ × ℝ := fun r => ((descent false r).restrict T, r)
  let Gtrue : ℝ → D (T : ℝ) ℝ × ℝ := fun r => ((descent true r).restrict T, r)
  let P (n : ℕ) := (conditionedPathLaw ν n).map (fullObserve T n |b ν a n|)
  let Q := (paretoJumpLaw one_pos one_pos).map Gfalse
  let R := (paretoJumpLaw one_pos one_pos).map Gtrue
  have hT : 2 ≤ (T : ℝ) := by
    dsimp [T]
    push_cast
    exact le_add_of_nonneg_left (Nat.cast_nonneg m)
  have hGfalse : Measurable Gfalse := measurable_descent_pair T
  have hlim : Tendsto P atTop (𝓝 Q) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    change Weakly (fun n => (meanderLaw ν n).map (fullObserve T n |b ν a n|))
      (JLaw.map Gfalse)
    exact theorem30_meander_path_lifetime_proof hν ha m
  have hc : ∀ᵐ x ∂(Q : Measure (D (T : ℝ) ℝ × ℝ)), ContinuousAt (cutPair T) x := by
    have hset : MeasurableSet {x : D (T : ℝ) ℝ × ℝ | ContinuousAt (cutPair T) x} :=
      (IsGδ.setOfPred_continuousAt (cutPair T)).measurableSet
    apply (ae_map_iff hGfalse.aemeasurable hset).2
    filter_upwards [ae_one_le_JLaw] with r hr
    exact continuousAt_cutPair_descent T hT hr
  have hm := BGW.Probability.tendsto_map_of_ae_continuousAt hlim
    (fun _ => (measurable_cutPair T).aemeasurable) hc
  have hmap : Q.map (cutPair T) = R := by
    apply Subtype.ext
    change Measure.map (cutPair T) (Measure.map Gfalse
      (paretoJumpLaw one_pos one_pos).toMeasure) = Measure.map Gtrue
      (paretoJumpLaw one_pos one_pos).toMeasure
    rw [Measure.map_map (measurable_cutPair T) hGfalse]
    apply Measure.map_congr
    filter_upwards [ae_one_le_JLaw] with r hr
    exact cutPair_descent T r (by linarith)
  rw [hmap] at hm
  exact hm

/-- The support needed for the stopped-path comparison, including the degenerate
conditional fallback. -/
private def StopGood (ω : Increments) : Prop :=
  ω = 0 ∨ ((ζ ω) < ⊤ ∧ ∀ i, -1 ≤ ω i)

private theorem walkHitting_zero : ζ (0 : Increments) = ⊤ := by
  change hittingAfter (fun k (ω : ℕ → ℤ) => walkPath ω k) (Iio 0) 1 0 = ⊤
  rw [hittingAfter_eq_top_iff]
  intro j hj
  simp [walkPath]

private theorem measurableSet_stopGood : MeasurableSet {ω : Increments | StopGood ω} := by
  have hz : MeasurableSet {ω : Increments | ω = 0} := by
    have heq : {ω : Increments | ω = 0} = ⋂ i, (fun ω : Increments => ω i) ⁻¹' {0} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
        funext_iff, Pi.zero_apply]
    rw [heq]
    exact MeasurableSet.iInter fun i => MeasurableSet.of_discrete.preimage (measurable_pi_apply i)
  have hf : MeasurableSet {ω : Increments | (ζ ω) < ⊤ ∧ ∀ i, -1 ≤ ω i} := by
    have heq : {ω : Increments | (ζ ω) < ⊤ ∧ ∀ i, -1 ≤ ω i} =
        walkHitting ⁻¹' {k : ℕ∞ | k < ⊤} ∩
          ⋂ i, (fun ω : Increments => ω i) ⁻¹' Ici (-1) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, mem_Ici]
    rw [heq]
    apply MeasurableSet.inter
    · exact measurable_walkHitting MeasurableSet.of_discrete
    · exact MeasurableSet.iInter fun i => MeasurableSet.of_discrete.preimage (measurable_pi_apply i)
  exact hz.union hf

private theorem measurableSet_finiteSkip :
    MeasurableSet {ω : Increments | (ζ ω) < ⊤ ∧ ∀ i, -1 ≤ ω i} := by
  have heq : {ω : Increments | (ζ ω) < ⊤ ∧ ∀ i, -1 ≤ ω i} =
      walkHitting ⁻¹' {k : ℕ∞ | k < ⊤} ∩
        ⋂ i, (fun ω : Increments => ω i) ⁻¹' Ici (-1) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, mem_Ici]
  rw [heq]
  apply MeasurableSet.inter
  · exact measurable_walkHitting MeasurableSet.of_discrete
  · exact MeasurableSet.iInter fun i => MeasurableSet.of_discrete.preimage (measurable_pi_apply i)

private theorem ae_stopGood_meander (μ : PMF ℕ)
    (hm : LocallyFinite.offspringMean μ.toMeasure ≤ 1) (hne : μ 1 ≠ 1) (n : ℕ) :
    ∀ᵐ ω ∂meanderLaw (stepLaw μ) n, StopGood ω := by
  have hg : ∀ᵐ ω ∂walkLaw (stepLaw μ), StopGood ω := by
    filter_upwards [ae_walkHitting_lt_top_iid_stepLaw μ hm hne,
      ae_all_neg_one_le_iid_stepLaw μ] with ω hζ hskip
    exact Or.inr ⟨hζ, hskip⟩
  by_cases hn : (walkLaw (stepLaw μ)) (prefixEvent n) = 0
  · rw [meanderLaw, conditionedPathLaw_eq_dirac (stepLaw μ) hn, ae_dirac_iff measurableSet_stopGood]
    exact Or.inl rfl
  · rw [meanderLaw, conditionedPathLaw_toMeasure (stepLaw μ) hn, ae_iff]
    have hnull : (walkLaw (stepLaw μ)) {ω | ¬StopGood ω} = 0 := ae_iff.mp hg
    change (Measure.infinitePi fun _ : ℕ => stepLaw μ) {ω | ¬StopGood ω} = 0 at hnull
    have hm : MeasurableSet {ω : Increments | ¬StopGood ω} := measurableSet_stopGood.compl
    rw [cond_apply' hm, measure_mono_null Set.inter_subset_right hnull, mul_zero]

private theorem ae_finiteSkip_meander (μ : PMF ℕ)
    (hm : LocallyFinite.offspringMean μ.toMeasure ≤ 1) (hne : μ 1 ≠ 1) (n : ℕ)
    (hn : (walkLaw (stepLaw μ)) (prefixEvent n) ≠ 0) :
    ∀ᵐ ω ∂meanderLaw (stepLaw μ) n, (ζ ω) < ⊤ ∧ ∀ i, -1 ≤ ω i := by
  have hg : ∀ᵐ ω ∂walkLaw (stepLaw μ), (ζ ω) < ⊤ ∧ ∀ i, -1 ≤ ω i := by
    filter_upwards [ae_walkHitting_lt_top_iid_stepLaw μ hm hne,
      ae_all_neg_one_le_iid_stepLaw μ] with ω hζ hskip
    exact ⟨hζ, hskip⟩
  rw [meanderLaw, conditionedPathLaw_toMeasure (stepLaw μ) hn, ae_iff]
  have hnull : (walkLaw (stepLaw μ))
      {ω | ¬((ζ ω) < ⊤ ∧ ∀ i, -1 ≤ ω i)} = 0 := ae_iff.mp hg
  change (Measure.infinitePi fun _ : ℕ => stepLaw μ)
      {ω : Increments | ¬((ζ ω) < ⊤ ∧ ∀ i, -1 ≤ ω i)} = 0 at hnull
  have hbad : MeasurableSet {ω : Increments | ¬((ζ ω) < ⊤ ∧ ∀ i, -1 ≤ ω i)} := by
    exact measurableSet_finiteSkip.compl
  rw [cond_apply' hbad, measure_mono_null Set.inter_subset_right hnull, mul_zero]

private theorem walkHitting_value {ω : Increments} {k : ℕ} (hk : ζ ω = k)
    (hskip : ∀ i < k, -1 ≤ ω i) : W ω k = -1 := by
  change walkHitting ω = (k : ℕ∞) at hk
  change walkPath ω k = -1
  have hktop : ζ ω ≠ ⊤ := by
    change walkHitting ω ≠ ⊤
    rw [hk]
    exact ENat.natCast_ne_top k
  have hneg : walkPath ω k < 0 := by
    have h := hittingAfter_mem_set_of_ne_top
      (u := fun k (ω : ℕ → ℤ) => walkPath ω k) (s := Set.Iio 0) (n := 1) hktop
    change walkPath ω (walkHitting ω).untopA < 0 at h
    simpa [hk] using h
  have hkpos : 1 ≤ k := by
    have h := le_hittingAfter (u := fun k (ω : ℕ → ℤ) => walkPath ω k)
      (s := Set.Iio 0) (n := 1) ω
    change 1 ≤ walkHitting ω at h
    rw [hk] at h
    exact_mod_cast h
  have hpref : ω ∈ prefixEvent k := by
    rw [prefixEvent_eq_le_walkHitting]
    change (k : WithTop ℕ) ≤ walkHitting ω
    rw [hk]
    exact le_rfl
  have hprev : 0 ≤ walkPath ω (k - 1) := hpref (k - 1) (by omega)
  have hwalk : walkPath ω k = walkPath ω (k - 1) + ω (k - 1) := by
    simpa [Nat.sub_add_cancel hkpos] using walkPath_succ ω (k - 1)
  have hlast : -1 ≤ ω (k - 1) := hskip (k - 1) (by omega)
  omega

private theorem stoppedObserve_zero (T : ℝ≥0) (n : ℕ) (B : ℝ) :
    stoppedObserve T n B 0 = cutPair T (fullObserve T n B 0) := by
  apply Prod.ext
  · ext t
    rw [stoppedObserve, fullObserve, cutPair, translatedStoppedCut_apply]
    simp [stoppedPosition, walkHitting_zero, walkPath, walkPathD, sampledPath]
    change (0 : ℝ) = 0 - 0
    ring
  · simp [stoppedObserve, fullObserve, cutPair]

private theorem dist_stoppedObserve_cut (T : ℝ≥0) {n : ℕ} (hn : 0 < n) {B : ℝ}
    (hB : 0 < B) {ω : Increments} (hg : StopGood ω) :
    dist (stoppedObserve T n B ω) (cutPair T (fullObserve T n B ω)) ≤ 1 / B := by
  rcases hg with rfl | ⟨hζ, hskip⟩
  · rw [stoppedObserve_zero, dist_self]
    exact div_nonneg zero_le_one hB.le
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hζ.ne
    have hk' : ζ ω = (k : ℕ∞) := hk.symm
    have hkto : (ζ ω).toNat = k := by rw [hk']; rfl
    have hWk : W ω k = -1 := walkHitting_value hk' (fun i _ => hskip i)
    let c : ℝ := 1 + (k : ℝ) / n
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hkn : 0 ≤ (k : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hnR.le
    have hc : 0 < c := by dsimp [c]; positivity
    have hkc : (n : ℝ) * (c - 1) = (k : ℝ) := by
      dsimp [c]
      field_simp
      ring
    have hcut : (cutPair T (fullObserve T n B ω)).1 = stop c ((walkPathD n B (W ω)).restrict T) := by
      simpa [fullObserve, c, hkto] using
        (cutPair_walkPathD T n B (walkPath_zero ω) (((ζ ω).toNat : ℝ) / n)
          (by positivity : (0 : ℝ) ≤ 1 + ((ζ ω).toNat : ℝ) / n))
    rw [stoppedObserve, fullObserve, Prod.dist_eq, max_le_iff]
    constructor
    · change dist ((walkPathD n B (stoppedPosition ω)).restrict T)
        ((cutPair T (fullObserve T n B ω)).1) ≤ 1 / B
      rw [hcut]
      let _ : Nonempty (Icc (0 : ℝ) (T : ℝ)) := ⟨⟨0, le_rfl, T.coe_nonneg⟩⟩
      refine (dist_le_iSup_dist _ _).trans (ciSup_le fun t => ?_)
      by_cases htc : (t : ℝ) ≤ c
      · have heval : (stop c ((walkPathD n B (W ω)).restrict T)) t =
            (walkPathD n B (W ω)).restrict T t := by
          apply congrArg ((walkPathD n B (W ω)).restrict T)
          apply Subtype.ext
          change max 0 (min (t : ℝ) c) = (t : ℝ)
          rw [min_eq_left htc, max_eq_right t.2.1]
        rw [heval]
        change dist (if ⌊(n : ℝ) * ((t : ℝ) - 1)⌋ < 0 then 0 else
          (stoppedPosition ω (⌊(n : ℝ) * ((t : ℝ) - 1)⌋).toNat : ℝ) / B)
          (if ⌊(n : ℝ) * ((t : ℝ) - 1)⌋ < 0 then 0 else
          (W ω (⌊(n : ℝ) * ((t : ℝ) - 1)⌋).toNat : ℝ) / B) ≤ 1 / B
        by_cases hj : ⌊(n : ℝ) * ((t : ℝ) - 1)⌋ < 0
        · simp only [hj, ite_true, dist_self]
          exact div_nonneg zero_le_one hB.le
        · simp only [hj, ite_false]
          have hxle : (n : ℝ) * ((t : ℝ) - 1) ≤ (k : ℝ) := by
            have hsub : (t : ℝ) - 1 ≤ c - 1 := sub_le_sub_right htc 1
            exact (mul_le_mul_of_nonneg_left hsub hnR.le).trans_eq hkc
          have hfl : ⌊(n : ℝ) * ((t : ℝ) - 1)⌋ ≤ (k : ℤ) := by
            exact_mod_cast (Int.floor_le _).trans hxle
          have hflNat : (⌊(n : ℝ) * ((t : ℝ) - 1)⌋).toNat ≤ k := by
            by_cases hf0 : 0 ≤ ⌊(n : ℝ) * ((t : ℝ) - 1)⌋
            · have hfl' : ((⌊(n : ℝ) * ((t : ℝ) - 1)⌋).toNat : ℤ) ≤ (k : ℤ) := by
                rw [Int.toNat_of_nonneg hf0]
                exact hfl
              exact_mod_cast hfl'
            · rw [Int.toNat_of_nonpos (le_of_not_ge hf0)]
              exact Nat.zero_le k
          simp only [stoppedPosition, hkto, hflNat, ↓reduceIte, dist_self]
          exact div_nonneg zero_le_one hB.le
      · have hct : c < (t : ℝ) := lt_of_not_ge htc
        have hcT : c ≤ (T : ℝ) := hct.le.trans t.2.2
        have heqs : (stop c ((walkPathD n B (W ω)).restrict T)) t =
            (walkPathD n B (W ω)).restrict T
              (⟨c, hc.le, hcT⟩ : Icc (0 : ℝ) (T : ℝ)) := by
          apply congrArg ((walkPathD n B (W ω)).restrict T)
          apply Subtype.ext
          change max 0 (min (t : ℝ) c) = c
          rw [min_eq_right hct.le, max_eq_right hc.le]
        have hfloor : ⌊(n : ℝ) * ((t : ℝ) - 1)⌋ ≥ (k : ℤ) := by
          apply Int.le_floor.mpr
          have hsub : c - 1 ≤ (t : ℝ) - 1 := sub_le_sub_right hct.le 1
          exact hkc.symm.trans_le (mul_le_mul_of_nonneg_left hsub hnR.le)
        have hxpos : 0 < (t : ℝ) - 1 := by
          have hc1 : 1 ≤ c := by dsimp [c]; linarith
          linarith
        have hj : ¬⌊(n : ℝ) * ((t : ℝ) - 1)⌋ < 0 :=
          not_lt_of_ge (Int.floor_nonneg.mpr (mul_nonneg hnR.le hxpos.le))
        have heqfull : (walkPathD n B (W ω)).restrict T
              (⟨c, hc.le, hcT⟩ : Icc (0 : ℝ) (T : ℝ)) = (W ω k : ℝ) / B := by
          change (if ⌊(n : ℝ) * (c - 1)⌋ < 0 then 0 else
            (W ω (⌊(n : ℝ) * (c - 1)⌋).toNat : ℝ) / B) = (W ω k : ℝ) / B
          rw [hkc, Int.floor_natCast]
          simp
        rw [heqs, heqfull]
        have heval : (walkPathD n B (stoppedPosition ω)).restrict T t =
            (stoppedPosition ω (⌊(n : ℝ) * ((t : ℝ) - 1)⌋).toNat : ℝ) / B := by
          change (if ⌊(n : ℝ) * ((t : ℝ) - 1)⌋ < 0 then 0 else
            (stoppedPosition ω (⌊(n : ℝ) * ((t : ℝ) - 1)⌋).toNat : ℝ) / B) = _
          simp only [hj, ↓reduceIte]
        rw [heval]
        by_cases hjk : (⌊(n : ℝ) * ((t : ℝ) - 1)⌋).toNat ≤ k
        · have hfloor' : (k : ℤ) ≤ ((⌊(n : ℝ) * ((t : ℝ) - 1)⌋).toNat : ℤ) := by
            simpa [Int.toNat_of_nonneg (le_of_not_gt hj)] using hfloor
          have hjk' : k ≤ (⌊(n : ℝ) * ((t : ℝ) - 1)⌋).toNat := by exact_mod_cast hfloor'
          have heq : (⌊(n : ℝ) * ((t : ℝ) - 1)⌋).toNat = k := Nat.le_antisymm hjk hjk'
          simp only [stoppedPosition, hkto, heq, le_rfl, ↓reduceIte, hWk, dist_self]
          exact div_nonneg zero_le_one hB.le
        · simp [stoppedPosition, hkto, hjk, hWk, Real.dist_eq, abs_div, abs_of_pos hB]
    · change dist (((ζ ω).toNat : ℝ) / n) (((ζ ω).toNat : ℝ) / n) ≤ 1 / B
      rw [dist_self]
      exact div_nonneg zero_le_one hB.le

private theorem map_conditioned_cut_comp (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (T : ℝ≥0) (B : ℕ → ℝ) (n : ℕ) :
    (conditionedPathLaw ν n).map (cutPair T ∘ fullObserve T n (B n)) =
      ((conditionedPathLaw ν n).map (fullObserve T n (B n))).map (cutPair T) := by
  apply Subtype.ext
  change Measure.map (cutPair T ∘ fullObserve T n (B n)) _ =
    Measure.map (cutPair T) (Measure.map (fullObserve T n (B n)) _)
  rw [Measure.map_map (measurable_cutPair T) (measurable_fullObserve _ _ _)]

private theorem cut_limit_comp (hν : HX ν L) (ha : IsNorming ν a) (m : ℕ) :
    let T : ℝ≥0 := (m : ℝ≥0) + 2
    Tendsto (fun n => (conditionedPathLaw ν n).map
      (cutPair T ∘ fullObserve T n |b ν a n|)) atTop
      (𝓝 ((paretoJumpLaw one_pos one_pos).map
        (fun r : ℝ => ((descent true r).restrict T, r)))) := by
  dsimp only
  let T : ℝ≥0 := (m : ℝ≥0) + 2
  have heq : (fun n => (conditionedPathLaw ν n).map
      (cutPair T ∘ fullObserve T n |b ν a n|)) =
      (fun n => ((conditionedPathLaw ν n).map (fullObserve T n |b ν a n|)).map (cutPair T)) := by
    funext n
    exact map_conditioned_cut_comp ν T (fun n => |b ν a n|) n
  rw [heq]
  exact cut_limit hν ha m

private theorem stoppedObserve_error_stepLaw (hμ : Hμ μ L)
    (ha : IsNorming (stepLaw μ) a) (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (meanderLaw (stepLaw μ) n).real
      {ω | ε < dist (stoppedObserve T n |b (stepLaw μ) a n| ω)
        ((cutPair T ∘ fullObserve T n |b (stepLaw μ) a n|) ω)}) atTop (𝓝 0) := by
  have hν : HX (stepLaw μ) L := hμ_to_HX hμ
  have hm : LocallyFinite.offspringMean μ.toMeasure ≤ 1 := by
    rw [LocallyFinite.offspringMean_toMeasure]
    exact le_of_eq hμ.critical
  have hne : μ 1 ≠ 1 := hμ_pmf_one_ne_one hμ
  have hB : Tendsto (fun n => |b (stepLaw μ) a n|) atTop atTop :=
    LadderTimesAux.absCenter_atTop (CauchyFunctionalLimit.indexOneStepLaw hν) hν.centered ha
  have hs : Tendsto (fun n => 1 / |b (stepLaw μ) a n|) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hB
  apply tendsto_const_nhds.congr'
  filter_upwards [hs.eventually_lt_const hε, hB.eventually_gt_atTop 0,
    eventually_gt_atTop (0 : ℕ)] with n hsmall hBn hn
  have hsub : {ω : Increments | ε < dist (stoppedObserve T n |b (stepLaw μ) a n| ω)
      ((cutPair T ∘ fullObserve T n |b (stepLaw μ) a n|) ω)} ⊆ {ω | ¬StopGood ω} := by
    intro ω hbad
    by_cases hg : StopGood ω
    · simp only [Set.mem_ofPred_eq, Function.comp_apply] at hbad
      have hd := dist_stoppedObserve_cut T hn hBn hg
      linarith
    · exact hg
  have hnull : (meanderLaw (stepLaw μ) n) {ω | ¬StopGood ω} = 0 :=
    ae_iff.mp (ae_stopGood_meander μ hm hne n)
  have hzero : (meanderLaw (stepLaw μ) n) {ω | ε <
      dist (stoppedObserve T n |b (stepLaw μ) a n| ω)
        ((cutPair T ∘ fullObserve T n |b (stepLaw μ) a n|) ω)} = 0 :=
    measure_mono_null hsub hnull
  simp only [measureReal_def, hzero, ENNReal.toReal_zero]

private theorem meander_stopped_tendsto_horizon_stepLaw (hμ : Hμ μ L)
    (ha : IsNorming (stepLaw μ) a) (m : ℕ) :
    let T : ℝ≥0 := (m : ℝ≥0) + 2
    Tendsto (fun n => (conditionedPathLaw (stepLaw μ) n).map
      (stoppedObserve T n |b (stepLaw μ) a n|)) atTop
      (𝓝 ((paretoJumpLaw one_pos one_pos).map
        (fun r : ℝ => ((descent true r).restrict T, r)))) := by
  dsimp only
  let T : ℝ≥0 := (m : ℝ≥0) + 2
  let R := (paretoJumpLaw one_pos one_pos).map
    (fun r : ℝ => ((descent true r).restrict T, r))
  have hGmeas : ∀ n, Measurable (cutPair T ∘ fullObserve T n |b (stepLaw μ) a n|) :=
    fun _ => (measurable_cutPair T).comp (measurable_fullObserve _ _ _)
  have hlimG : Tendsto (fun n => (conditionedPathLaw (stepLaw μ) n).map
      (cutPair T ∘ fullObserve T n |b (stepLaw μ) a n|)) atTop (𝓝 R) := cut_limit_comp (hμ_to_HX hμ) ha m
  have herr : ∀ ε > 0, Tendsto (fun n => (meanderLaw (stepLaw μ) n).real
      {ω | ε < dist (stoppedObserve T n |b (stepLaw μ) a n| ω)
        ((cutPair T ∘ fullObserve T n |b (stepLaw μ) a n|) ω)}) atTop (𝓝 0) :=
    stoppedObserve_error_stepLaw hμ ha T
  have htransfer := BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability
    (fun n => conditionedPathLaw (stepLaw μ) n)
    (F := fun n (ω : Increments) => stoppedObserve T n |b (stepLaw μ) a n| ω)
    (G := fun n (ω : Increments) => cutPair T (fullObserve T n |b (stepLaw μ) a n| ω))
    (fun _ => measurable_stoppedObserve _ _ _) hGmeas herr hlimG
  exact htransfer

private theorem meander_stopped_path_lifetime_horizon_stepLaw (hμ : Hμ μ L)
    (ha : IsNorming (stepLaw μ) a) (m : ℕ) :
    let T : ℝ≥0 := (m : ℝ≥0) + 2
    Weakly (fun n => (meanderLaw (stepLaw μ) n).map
      (stoppedObserve T n |b (stepLaw μ) a n|))
      (JLaw.map (fun r : ℝ => ((descent true r).restrict T, r))) := by
  have h := meander_stopped_tendsto_horizon_stepLaw hμ ha m
  have hw := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
  exact hw

private theorem meander_stopped_path_lifetime_stepLaw (hμ : Hμ μ L)
    (ha : IsNorming (stepLaw μ) a) :
    JointTailLimit (meanderLaw (stepLaw μ))
      (fun n ω => walkPathD n |b (stepLaw μ) a n| (stoppedPosition ω))
      (fun n ω => ((ζ ω).toNat : ℝ) / n) true := by
  intro m
  exact meander_stopped_path_lifetime_horizon_stepLaw hμ ha m

private def treeObserve (T : ℝ≥0) (n : ℕ) (B : ℝ) (t : PlaneTree) :
    D (T : ℝ) ℝ × ℝ :=
  ((walkPathD n B (treePosition t)).restrict T, (t.size : ℝ) / n)

private theorem measurable_treeObserve (T : ℝ≥0) (n : ℕ) (B : ℝ) :
    Measurable (treeObserve T n B) := by
  apply Measurable.prodMk
  · exact measurable_walkPathD_restrict (fun _ => measurable_of_countable _) T n B
  · exact (measurable_of_countable (fun t : PlaneTree => (t.size : ℝ))).div_const _

private theorem treeObserve_firstPassage_ae (μ : PMF ℕ)
    (hm : LocallyFinite.offspringMean μ.toMeasure ≤ 1) (hne : μ 1 ≠ 1) (n : ℕ)
    (hn : (walkLaw (stepLaw μ)) (prefixEvent n) ≠ 0) (T : ℝ≥0) (B : ℝ) :
    ∀ᵐ ω ∂meanderLaw (stepLaw μ) n,
      treeObserve T n B (firstPassagePlaneTree ω) = stoppedObserve T n B ω := by
  filter_upwards [ae_finiteSkip_meander μ hm hne n hn] with ω hg
  obtain ⟨hζ, hskip⟩ := hg
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hζ.ne
  have hk' : ζ ω = (k : ℕ∞) := hk.symm
  have hkto : (ζ ω).toNat = k := by rw [hk']; rfl
  have hs := size_firstPassagePlaneTree hk' (fun i _ => hskip i)
  have hi := increments_firstPassagePlaneTree hk' (fun i _ => hskip i)
  have hprefix : (List.range (firstPassagePlaneTree ω).size).map ω =
      (firstPassagePlaneTree ω).increments := by rw [hs]; exact hi.symm
  have hpos : treePosition (firstPassagePlaneTree ω) = stoppedPosition ω := by
    funext j
    by_cases hj : j ≤ k
    · simp only [treePosition, stoppedPosition, hs, hkto, hj, ite_true, PlaneTree.lukasiewicz]
      have hj' : j ≤ (firstPassagePlaneTree ω).size := by rw [hs]; exact hj
      exact (TailTreeMaximumGeometry.walkPath_eq_sum_take_tailTreeMaximum hprefix hj').symm
    · simp [treePosition, stoppedPosition, hs, hkto, hj]
  rw [treeObserve, stoppedObserve, hpos, hs, hkto]

private theorem meander_map_firstPassage (μ : PMF ℕ)
    (hm : LocallyFinite.offspringMean μ.toMeasure ≤ 1) (hne : μ 1 ≠ 1) (n : ℕ) :
    (meanderLaw (stepLaw μ) n).map firstPassagePlaneTree = treeAtLeast μ n :=
  congrArg ProbabilityMeasure.toMeasure
    (map_firstPassagePlaneTree_conditionedPathLaw μ hm hne n)

private theorem tree_path_lifetime_horizon (hμ : Hμ μ L)
    (ha : IsNorming (stepLaw μ) a) (m : ℕ) :
    let T : ℝ≥0 := (m : ℝ≥0) + 2
    Weakly (fun n => (treeAtLeast μ n).map
      (treeObserve T n |b (stepLaw μ) a n|))
      (JLaw.map (fun r : ℝ => ((descent true r).restrict T, r))) := by
  dsimp only
  let T : ℝ≥0 := (m : ℝ≥0) + 2
  have hm : LocallyFinite.offspringMean μ.toMeasure ≤ 1 := by
    rw [LocallyFinite.offspringMean_toMeasure]
    exact le_of_eq hμ.critical
  have hne : μ 1 ≠ 1 := hμ_pmf_one_ne_one hμ
  have hmeander := meander_stopped_path_lifetime_horizon_stepLaw hμ ha m
  have hlaw (n : ℕ) : (treeAtLeast μ n).map (treeObserve T n |b (stepLaw μ) a n|) =
      (meanderLaw (stepLaw μ) n).map (stoppedObserve T n |b (stepLaw μ) a n|) := by
    rw [← meander_map_firstPassage μ hm hne n,
      Measure.map_map (measurable_treeObserve _ _ _) measurable_firstPassagePlaneTree]
    apply Measure.map_congr
    have hp : (walkLaw (stepLaw μ)) (prefixEvent n) ≠ 0 := by
      cases n with
      | zero =>
        have hu : prefixEvent 0 = Set.univ := by ext ω; simp [prefixEvent]
        rw [walkLaw, hu, measure_univ]
        exact one_ne_zero
      | succ n =>
        exact prefix_ne_zero (stepLaw μ)
          (CauchyFunctionalLimit.indexOneStepLaw (hμ_to_HX hμ)).nonstrictTail_regVary n
    exact treeObserve_firstPassage_ae μ hm hne n hp T |b (stepLaw μ) a n|
  rw [show (fun n => (treeAtLeast μ n).map (treeObserve T n |b (stepLaw μ) a n|)) =
      (fun n => (meanderLaw (stepLaw μ) n).map (stoppedObserve T n |b (stepLaw μ) a n|)) from
    funext hlaw]
  exact hmeander

/-- Proposition 31 (`prop:luka-tail`), with lifetime divided by `n` and positive-part limit. -/
theorem proposition31_tree_path_lifetime_proof (hμ : Hμ μ L)
    (ha : IsNorming (stepLaw μ) a) :
    JointTailLimit (treeAtLeast μ)
      (fun n t => walkPathD n |b (stepLaw μ) a n| (treePosition t))
      (fun n t => (t.size : ℝ) / n) true := by
  intro m
  exact tree_path_lifetime_horizon hμ ha m

end CriticalCauchyCondensation

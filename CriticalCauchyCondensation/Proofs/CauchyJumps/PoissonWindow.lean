module

public import CriticalCauchyCondensation.Defs
public import BGW.Probability.PoissonCharacterizationBasic
import BGW.Probability.PoissonCharacterizationLaw
import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccPoissonWindowListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccPoissonWindowGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccPoissonWindowMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}

variable [IsProbabilityMeasure ν]

namespace CauchyJumps

open BGW.Probability

abbrev MarkedTime := ℝ≥0 × ℝ

def cutoff (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem cutoff_pos (n : ℕ) : 0 < cutoff n := by unfold cutoff; positivity

theorem cutoff_antitone : Antitone cutoff := by
  intro n m hnm
  apply one_div_le_one_div_of_le (by positivity)
  exact add_le_add_left (show (n : ℝ) ≤ (m : ℝ) from Nat.cast_le.mpr hnm) 1

theorem tendsto_cutoff : Tendsto cutoff atTop (𝓝 0) := by
  have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (tendsto_add_atTop_nat 1)
  exact h.congr (fun n => by change 1 / ((n + 1 : ℕ) : ℝ) = cutoff n; push_cast; rfl)

@[expose] def cutWindow (r : ℝ≥0) (n : ℕ) : Set MarkedTime := Ioc 0 r ×ˢ Ioi (cutoff n)

theorem measurableSet_cutWindow (r : ℝ≥0) (n : ℕ) : MeasurableSet (cutWindow r n) :=
  measurableSet_Ioc.prod measurableSet_Ioi

theorem monotone_cutWindow (r : ℝ≥0) : Monotone (cutWindow r) :=
  fun _ _ hnm => prod_mono subset_rfl (Ioi_subset_Ioi (cutoff_antitone hnm))

theorem iUnion_cutWindow (r : ℝ≥0) : ⋃ n, cutWindow r n = Ioc 0 r ×ˢ Ioi (0 : ℝ) := by
  ext p
  simp only [mem_iUnion, cutWindow, mem_prod, mem_Ioi]
  constructor
  · rintro ⟨n, ht, hm⟩
    exact ⟨ht, (cutoff_pos n).trans hm⟩
  · rintro ⟨ht, hm⟩
    obtain ⟨n, hn⟩ := (tendsto_cutoff.eventually_lt_const hm).exists
    exact ⟨n, ht, hn⟩

private theorem finite_atom_list {m : Measure MarkedTime} (S : Set MarkedTime)
    (hm : m = Measure.sum (fun p : S => Measure.dirac (p : MarkedTime)))
    {A : Set MarkedTime} (hA : MeasurableSet A) (hfin : m A < ⊤) :
    ∃ L : List MarkedTime, m.restrict A = (L.map Measure.dirac).sum := by
  classical
  let T : Set S := {p | (p : MarkedTime) ∈ A}
  have he : m A = (T.encard : ℝ≥0∞) := by
    rw [hm, Measure.sum_apply _ hA, ← ENNReal.tsum_set_one]
    calc
      _ = ∑' p : S, T.indicator (fun _ => (1 : ℝ≥0∞)) p := by
        apply tsum_congr
        intro p
        rw [Measure.dirac_apply' _ hA]
        rfl
      _ = _ := (tsum_subtype T (fun _ => (1 : ℝ≥0∞))).symm
  have hT : T.Finite := Set.encard_lt_top_iff.mp
    (ENat.toENNReal_lt_top.mp (he ▸ hfin))
  refine ⟨hT.toFinset.toList.map Subtype.val, ?_⟩
  ext B hB
  rw [Measure.restrict_apply hB, hm, Measure.sum_apply _ (hB.inter hA)]
  let g (p : S) := Measure.dirac (p : MarkedTime)
  have hlist : (List.map g hT.toFinset.toList).sum = ∑ p ∈ hT.toFinset, g p := by
    exact Multiset.sum_map_toList _ _
  rw [List.map_map]
  change _ = (List.map g hT.toFinset.toList).sum B
  rw [hlist, Measure.finsetSum_apply]
  calc
    _ = ∑' p : S, T.indicator (fun p => g p B) p := by
      apply tsum_congr
      intro p
      simp only [g, Measure.dirac_apply' _ hB, Measure.dirac_apply' _ (hB.inter hA)]
      by_cases hp : p ∈ T
      · have hp' : (p : MarkedTime) ∈ A := hp
        by_cases h : (p : MarkedTime) ∈ B <;> simp [h, hp', hp]
      · have hp' : (p : MarkedTime) ∉ A := hp
        simp [hp, hp']
    _ = ∑' p : (hT.toFinset : Set S), g p B := by
      have h := (tsum_subtype (hT.toFinset : Set S) (fun p => g p B)).symm
      simpa only [hT.coe_toFinset] using h
    _ = _ := Finset.tsum_subtype hT.toFinset (fun p => g p B)

variable {P : Measure DLoc} [IsProbabilityMeasure P] {ξ : DLoc → Measure MarkedTime}

/-- The finite-rate Poisson characterization extends to an increasing cover of the positive marks. -/
theorem prm_positive_window (hξ : IsTimeSimpleLevy P ξ) (r : ℝ≥0)
    (η : Measure MarkedTime)
    (hRate : ∀ n, IsFiniteRate P ξ (Ioi (cutoff n)))
    (hmean : ∀ A : Set MarkedTime, MeasurableSet A →
      (∫⁻ f, ξ f (A ∩ (Ioc 0 r ×ˢ Ioi (0 : ℝ))) ∂P) = η A)
    (hη : η = η.restrict (Ioc 0 r ×ˢ Ioi (0 : ℝ))) :
    IsPoissonRandomMeasure P
      (fun f => (ξ f).restrict (Ioc 0 r ×ˢ Ioi (0 : ℝ))) η := by
  let W : Set MarkedTime := Ioc 0 r ×ˢ Ioi (0 : ℝ)
  have hW : MeasurableSet W := measurableSet_Ioc.prod measurableSet_Ioi
  let ζ (f : DLoc) := (ξ f).restrict W
  have hm := measurable_restrict_pointMeasure hξ.measurable hW
  have hcut (n : ℕ) : cutWindow r n ⊆ W :=
    prod_mono subset_rfl (Ioi_subset_Ioi (cutoff_pos n).le)
  have hfin {A : Set MarkedTime} (hA : MeasurableSet A) (hηA : η A < ⊤) :
      ∀ᵐ f ∂P, ξ f (A ∩ W) < ⊤ :=
    ae_lt_top (measurable_count hξ.measurable (hA.inter hW)) ((hmean A hA).trans_ne hηA.ne)
  have hjoint {k : ℕ} (A : Fin k → Set MarkedTime) (hA : ∀ i, MeasurableSet (A i))
      (hηA : ∀ i, η (A i) < ⊤) (hd : Pairwise (Function.onFun Disjoint A)) :
      P.map (fun f i => natCount (ζ f) (A i)) =
        Measure.pi (fun i => poissonMeasure (η (A i)).toNNReal) := by
    let B (n : ℕ) (i : Fin k) := A i ∩ cutWindow r n
    have hB (n : ℕ) (i : Fin k) : MeasurableSet (B n i) :=
      (hA i).inter (measurableSet_cutWindow r n)
    have hmono (i : Fin k) : Monotone (fun n => B n i) :=
      fun _ _ hnm => inter_subset_inter_right _ (monotone_cutWindow r hnm)
    have hUnion (i : Fin k) : (⋃ n, B n i) = A i ∩ W := by
      simp only [B, ← inter_iUnion, iUnion_cutWindow, W]
    have hmass (m : Measure MarkedTime) (i : Fin k) :
        Tendsto (fun n => m (B n i)) atTop (𝓝 (m (A i ∩ W))) := by
      have ht := tendsto_measure_iUnion_atTop (μ := m) (hmono i)
      rw [hUnion] at ht
      exact ht
    have hlimη (i : Fin k) : Tendsto (fun n => (η (B n i)).toReal) atTop
        (𝓝 (η (A i)).toReal) := by
      have he : η (A i ∩ W) = η (A i) := by
        conv_rhs => rw [hη, Measure.restrict_apply (hA i)]
      exact (ENNReal.continuousAt_toReal (hηA i).ne).tendsto.comp (he ▸ hmass η i)
    have hcast (i : Fin k) : ∀ᵐ f ∂P,
        (natCount (ξ f) (A i ∩ W) : ℝ≥0∞) = ξ f (A i ∩ W) :=
      ae_natCount_cast hξ ((hA i).inter hW) (hfin (hA i) (hηA i))
    have hcastB (n : ℕ) (i : Fin k) : ∀ᵐ f ∂P,
        (natCount (ξ f) (B n i) : ℝ≥0∞) = ξ f (B n i) :=
      ae_natCount_cast hξ (hB n i) (by
        filter_upwards [hfin (hA i) (hηA i)] with f hf
        exact (measure_mono (inter_subset_inter_right _ (hcut n))).trans_lt hf)
    have hcounts : ∀ᵐ f ∂P, ∀ i : Fin k, ∀ᶠ n in atTop,
        natCount (ξ f) (B n i) = natCount (ζ f) (A i) := by
      rw [ae_all_iff]
      intro i
      filter_upwards [hcast i, ae_all_iff.mpr (fun n => hcastB n i)] with f hf hfB
      have ht := hmass (ξ f) i
      rw [← hf] at ht
      have he : natCount (ζ f) (A i) = natCount (ξ f) (A i ∩ W) := by
        simp only [natCount, ζ, Measure.restrict_apply (hA i)]
      rw [he]
      cases hN : natCount (ξ f) (A i ∩ W) with
      | zero =>
          filter_upwards [] with n
          have hle := measure_mono (μ := ξ f) (inter_subset_inter_right (A i) (hcut n))
          rw [← hfB n, ← hf, hN, Nat.cast_zero] at hle
          exact_mod_cast hle.antisymm (show (0 : ℝ≥0∞) ≤ _ from bot_le)
      | succ m =>
          have hm' : (m : ℝ≥0∞) < (m.succ : ℕ) := by exact_mod_cast Nat.lt_succ_self m
          have hgt : ∀ᶠ n in atTop, (m : ℝ≥0∞) < ξ f (B n i) :=
            (hN ▸ ht).eventually (Ioi_mem_nhds hm')
          filter_upwards [hgt] with n hn
          have hle := measure_mono (μ := ξ f) (inter_subset_inter_right (A i) (hcut n))
          rw [← hfB n, ← hf, hN] at hle
          rw [← hfB n] at hn
          exact Nat.le_antisymm (by exact_mod_cast hle) (by exact_mod_cast hn)
    apply map_eq_pi_poisson_of_complex_pgf _ (fun i => measurable_natCount hm (hA i))
    intro z hz
    have hpgf (n : ℕ) :
        (∫ f, ∏ i, z i ^ natCount (ξ f) (B n i) ∂P) =
          Complex.exp (∑ i, ((η (B n i)).toReal : ℂ) * (z i - 1)) := by
      rw [integral_complex_pgf_subsets hξ (hRate n) r (B n) (hB n)
        (fun _ => inter_subset_right) (fun i j hij =>
          (hd hij).mono inter_subset_left inter_subset_left) z hz]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_natCount_subset hξ (hRate n) (hB n i) inter_subset_right]
      have he : B n i ∩ W = B n i := inter_eq_left.mpr
        (inter_subset_right.trans (hcut n))
      rw [← hmean (B n i) (hB n i), he]
    have hl := tendsto_integral_of_dominated_convergence
      (F := fun n (f : DLoc) => ∏ i : Fin k, z i ^ natCount (ξ f) (B n i))
      (f := fun f => ∏ i : Fin k, z i ^ natCount (ζ f) (A i))
      (fun _ : DLoc => (1 : ℝ))
      (fun n => (Finset.measurable_prod _ fun i _ =>
        measurable_const.pow (measurable_natCount hξ.measurable (hB n i))).aestronglyMeasurable)
      (integrable_const 1)
      (fun n => ae_of_all _ fun f => by
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz i)))
      (by
        filter_upwards [hcounts] with f hf
        have he : ∀ᶠ n in atTop, ∀ i, natCount (ξ f) (B n i) = natCount (ζ f) (A i) := by
          simpa only [Finset.mem_univ, true_implies] using
            (Finset.univ.eventually_all.mpr (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) => hf i))
        exact tendsto_const_nhds.congr' (he.mono fun n hn => by simp only [hn]))
    have hs : Tendsto (fun n => ∑ i : Fin k, ((η (B n i)).toReal : ℂ) * (z i - 1))
        atTop (𝓝 (∑ i : Fin k, ((η (A i)).toReal : ℂ) * (z i - 1))) := by
      apply tendsto_finsetSum
      intro i _
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (hlimη i)).mul_const _
    have hr := Complex.continuous_exp.continuousAt.tendsto.comp hs
    simp only [hpgf] at hl
    simpa only [ENNReal.coe_toNNReal_eq_toReal] using tendsto_nhds_unique hl hr
  refine ⟨hm, ?_, ?_, ?_⟩
  · intro A hA hηA
    filter_upwards [hξ.counting, hfin hA hηA] with f hf hff
    obtain ⟨S, _, hS⟩ := hf
    rw [Measure.restrict_restrict hA]
    exact finite_atom_list S hS (hA.inter hW) hff
  · intro A hA hηA
    let A' : Fin 1 → Set MarkedTime := fun _ => A
    have hh := hjoint A' (fun _ => hA) (fun _ => hηA)
      (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    have hc := congrArg (Measure.map (fun x : Fin 1 → ℕ => x 0)) hh
    rw [Measure.map_map (measurable_pi_apply 0)
      (Measurable.of_eval (fun _ => measurable_natCount hm hA)), Measure.pi_map_eval] at hc
    simp only [A', measure_univ, Finset.prod_const_one, one_smul] at hc
    change P.map (fun f => natCount (ζ f) A) = _ at hc
    exact hc
  · intro k A hA hηA hd
    apply (iIndepFun_iff_map_fun_eq_pi_map
      (fun i => (measurable_natCount hm (hA i)).aemeasurable)).2
    rw [hjoint A hA hηA (fun _ _ h => hd _ _ h)]
    congr 1
    funext i
    have hc := congrArg (Measure.map (fun x : Fin k → ℕ => x i)) (hjoint A hA hηA
      (fun _ _ h => hd _ _ h))
    rw [Measure.map_map (measurable_pi_apply i)
      (Measurable.of_eval (fun j => measurable_natCount hm (hA j))), Measure.pi_map_eval] at hc
    simp only [measure_univ, Finset.prod_const_one, one_smul] at hc
    change P.map (fun f => natCount (ζ f) (A i)) = _ at hc
    exact hc.symm

end CauchyJumps
end CriticalCauchyCondensation

module

public import CriticalCauchyCondensation.Defs
public import CriticalCauchyCondensation.Proofs.CauchyJumps
public import CriticalCauchyCondensation.Proofs.RankedAtoms
import BGW.StableTrees.LadderJumpEstimateAux
import all BGW.Skorokhod.Jump
import all BGW.Skorokhod.Basic
import Mathlib.SetTheory.Cardinal.ENat

@[expose] public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccTheorem3RanksListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTheorem3RanksGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTheorem3RanksMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Theorem3

/-- Zero-padded positive ranks, counting each index separately. -/
def positiveRank {ι : Type*} (x : ι → ℝ) (i : ℕ) : ℝ :=
  sSup {u | 0 < u ∧ ∃ e : Fin (i + 1) ↪ ι, ∀ j, u ≤ x (e j)}

theorem positiveRank_nonneg {ι : Type*} (x : ι → ℝ) (i : ℕ) :
    0 ≤ positiveRank x i :=
  Real.sSup_nonneg fun _ hu => hu.1.le

theorem le_positiveRank {ι : Type*} {x : ι → ℝ} (hb : BddAbove (range x))
    {i : ℕ} {u : ℝ} (hu : 0 < u) (e : Fin (i + 1) ↪ ι)
    (he : ∀ j, u ≤ x (e j)) : u ≤ positiveRank x i := by
  obtain ⟨B, hB⟩ := hb
  unfold positiveRank
  refine le_csSup ⟨B, ?_⟩ ⟨hu, e, he⟩
  rintro _ ⟨_, g, hg⟩
  exact (hg 0).trans (hB (mem_range_self (g 0)))

theorem positiveRank_le {ι : Type*} {x : ι → ℝ} {i : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u > 0, (∃ e : Fin (i + 1) ↪ ι, ∀ j, u ≤ x (e j)) → u ≤ B) :
    positiveRank x i ≤ B := by
  unfold positiveRank
  by_cases hn : {u | 0 < u ∧ ∃ e : Fin (i + 1) ↪ ι, ∀ j, u ≤ x (e j)}.Nonempty
  · exact csSup_le hn fun u hu => h u hu.1 hu.2
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty]
    exact hB

theorem positiveRank_le_add {ι κ : Type*} {x : ι → ℝ} {y : κ → ℝ}
    (hy : BddAbove (range y)) (i : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ u > δ, ∀ e : Fin (i + 1) ↪ ι, (∀ j, u ≤ x (e j)) →
      ∃ g : Fin (i + 1) ↪ κ, ∀ j, u - δ ≤ y (g j)) :
    positiveRank x i ≤ positiveRank y i + δ := by
  apply positiveRank_le (add_nonneg (positiveRank_nonneg y i) hδ)
  rintro u _ ⟨e, he⟩
  by_cases hu : u ≤ δ
  · linarith [positiveRank_nonneg y i]
  · obtain ⟨g, hg⟩ := h u (lt_of_not_ge hu) e he
    linarith [le_positiveRank hy (sub_pos.mpr (lt_of_not_ge hu)) g hg]

abbrev interiorTime := {t : unitInterval // (0 : ℝ) < t.val ∧ t.val < 1}

def interiorJump (f : D 1 ℝ) (t : interiorTime) : ℝ :=
  f t.val - Function.leftLim f t.val

def interiorRank (i : ℕ) (f : D 1 ℝ) : ℝ := positiveRank (interiorJump f) i

private theorem bddAbove_interiorJump (f : D 1 ℝ) : BddAbove (range (interiorJump f)) := by
  obtain ⟨B, hB⟩ := bddAbove_absJump f
  refine ⟨B, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (le_abs_self _).trans (hB (mem_range_self t.val))

private def interiorTimeChange (σ : TimeChange 1) : interiorTime ↪ interiorTime where
  toFun t := ⟨σ t.val, by
    have h₀ : (0 : unitInterval) < t.val := t.property.1
    have h₁ : t.val < (1 : unitInterval) := t.property.2
    have h₀' := σ.strictMono h₀
    have h₁' := σ.strictMono h₁
    rw [show σ (0 : unitInterval) = 0 from σ.map_bot] at h₀'
    rw [show σ (1 : unitInterval) = 1 from σ.map_top] at h₁'
    exact ⟨h₀', h₁'⟩⟩
  inj' := fun _ _ h => Subtype.ext (σ.injective (congrArg Subtype.val h))

private theorem interiorJump_le (f g : D 1 ℝ) (σ : TimeChange 1) (t : interiorTime) :
    interiorJump f t ≤ interiorJump g (interiorTimeChange σ t) +
      2 * (⨆ s, dist (f s) (g (σ s))) := by
  have hval := le_ciSup (bddAbove_range_dist f g σ) t.val
  have hlim := dist_leftLim_le_iSup_dist f (BGW.Skorokhod.reparam g σ) t.val
  change dist (Function.leftLim f t.val) (Function.leftLim (g ∘ σ) t.val) ≤
    ⨆ s, dist (f s) (g (σ s)) at hlim
  rw [leftLim_comp_timeChange] at hlim
  change f t.val - Function.leftLim f t.val ≤
    g (σ t.val) - Function.leftLim g (σ t.val) + 2 * (⨆ s, dist (f s) (g (σ s)))
  simp only [Real.dist_eq] at *
  linarith [le_abs_self (f t.val - g (σ t.val)),
    neg_abs_le (Function.leftLim f t.val - Function.leftLim g (σ t.val))]

theorem lipschitz_interiorRank (i : ℕ) : LipschitzWith 2 (interiorRank i) := by
  apply LipschitzWith.of_le_add_mul 2
  intro f g
  rw [dist_eq_j1Dist, ← sub_le_iff_le_add', j1Dist]
  simp only [NNReal.coe_ofNat]
  rw [Real.mul_iInf_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  refine le_ciInf fun σ => ?_
  have hd : 0 ≤ ⨆ s, dist (f s) (g (σ s)) := Real.iSup_nonneg fun _ => dist_nonneg
  have h := positiveRank_le_add (bddAbove_interiorJump g) i
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd)
    (fun u _ e he => ⟨e.trans (interiorTimeChange σ), fun j => by
      change u - _ ≤ interiorJump g (interiorTimeChange σ (e j))
      linarith [he j, interiorJump_le f g σ (e j)]⟩)
  change interiorRank i f ≤ interiorRank i g + _ at h
  have hcost : (⨆ s, dist (f s) (g (σ s))) ≤ j1Cost f g σ := le_max_right _ _
  change interiorRank i f - interiorRank i g ≤ 2 * j1Cost f g σ
  linarith

theorem lipschitz_terminalLeft : LipschitzWith 1
    (fun f : D 1 ℝ => Function.leftLim f (1 : unitInterval)) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_j1Dist, j1Dist, NNReal.coe_one, one_mul]
  refine le_ciInf fun σ => ?_
  have hlim := dist_leftLim_le_iSup_dist f (BGW.Skorokhod.reparam g σ) (1 : unitInterval)
  change dist (Function.leftLim f (1 : unitInterval)) (Function.leftLim (g ∘ σ) 1) ≤
    (⨆ s, dist (f s) (g (σ s))) at hlim
  rw [leftLim_comp_timeChange, show σ (1 : unitInterval) = 1 from σ.map_top] at hlim
  exact hlim.trans (le_max_right _ _)

def interiorWindow : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ univ

private theorem measurableSet_interiorWindow : MeasurableSet interiorWindow :=
  measurableSet_Ioo.prod MeasurableSet.univ

private theorem atomIntensity_interior : (atomIntensity 1).restrict interiorWindow =
    atomIntensity 1 := by
  let m := (volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun x => ENNReal.ofReal (1 / x^2))
  change (((volume : Measure ℝ).restrict (Icc 0 1)).prod m).restrict
    (Ioo 0 1 ×ˢ univ) = ((volume : Measure ℝ).restrict (Icc 0 1)).prod m
  rw [← Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr Ioo_subset_Icc_self, restrict_Ioo_eq_restrict_Icc]

set_option backward.isDefEq.respectTransparency false in
private theorem interiorAtomCount (f : DLoc) {u : ℝ} (hu : 0 < u) :
    ((jumpAtoms 1 f).restrict interiorWindow) (univ ×ˢ Ici u) =
      ({t : interiorTime | u ≤ interiorJump (f.restrict 1) t}.encard : ℝ≥0∞) := by
  classical
  let J := {t : ℝ≥0 // 0 < t ∧ t ≤ 1 ∧ 0 < pathJump f t}
  let S : Set J := {t | (t.val : ℝ) < 1 ∧ u ≤ pathJump f t.val}
  let R : Set interiorTime := {t | u ≤ interiorJump (f.restrict 1) t}
  have hj (t : interiorTime) : interiorJump (f.restrict 1) t =
      pathJump f ⟨t.val.val, t.val.property.1⟩ := by
    exact congrArg₂ (· - ·) (eval_restrict_ladder 1 f t.val)
      (leftLim_restrict_ladder 1 f t.val)
  let e : S ≃ R :=
    { toFun := fun t => ⟨⟨⟨t.val.val, t.val.val.property, by exact_mod_cast t.val.property.2.1⟩,
          by exact_mod_cast t.val.property.1, t.property.1⟩, by
        change u ≤ interiorJump (f.restrict 1) _
        rw [hj]
        exact t.property.2⟩
      invFun := fun t => by
        have h := t.property
        change u ≤ interiorJump (f.restrict 1) t.val at h
        rw [hj] at h
        exact ⟨⟨⟨t.val.val.val, t.val.val.property.1⟩, t.val.property.1,
          t.val.val.property.2, hu.trans_le h⟩, t.val.property.2, h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hm : MeasurableSet (univ ×ˢ Ici u : Set (ℝ × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ici
  rw [Measure.restrict_apply hm, jumpAtoms,
    Measure.sum_apply _ (hm.inter measurableSet_interiorWindow)]
  change (∑' t : J, _) = (R.encard : ℝ≥0∞)
  rw [← encard_congr e, ← ENNReal.tsum_set_one]
  rw [show (∑' _ : S, (1 : ℝ≥0∞)) = ∑' t : J, S.indicator 1 t from
    tsum_subtype S (1 : J → ℝ≥0∞)]
  apply tsum_congr
  intro t
  rw [Measure.dirac_apply' _ (hm.inter measurableSet_interiorWindow)]
  have ht : 0 < (t.val : ℝ) := by exact_mod_cast t.property.1
  have hm' : ((t.val : ℝ), pathJump f t.val) ∈ (univ ×ˢ Ici u) ∩ interiorWindow ↔
      t ∈ S := by
    change (True ∧ u ≤ pathJump f t.val) ∧ (0 < (t.val : ℝ) ∧ (t.val : ℝ) < 1) ∧ True ↔ _
    simp [S, ht, and_comm]
  by_cases hs : t ∈ S
  · rw [indicator_of_mem (hm'.mpr hs), indicator_of_mem hs]
    rfl
  · rw [indicator_of_notMem (fun h => hs (hm'.mp h)), indicator_of_notMem hs]

theorem interiorRank_eq_atomRank (f : DLoc) (i : ℕ) :
    interiorRank i (f.restrict 1) = atomRank ((jumpAtoms 1 f).restrict interiorWindow) i := by
  unfold interiorRank positiveRank atomRank
  congr 1
  ext u
  by_cases hu : 0 < u
  · simp only [mem_ofPred_eq, hu, true_and, interiorAtomCount f hu]
    rw [← ENat.toENNReal_coe, ENat.toENNReal_le]
    change (∃ e : Fin (i + 1) ↪ interiorTime, ∀ j, u ≤ interiorJump (f.restrict 1) (e j)) ↔
      (i + 1 : ℕ) ≤ ENat.card {t : interiorTime | u ≤ interiorJump (f.restrict 1) t}
    rw [ENat.card, Cardinal.natCast_le_toENat, ← Cardinal.mk_fin, Cardinal.le_def]
    constructor
    · rintro ⟨e, he⟩
      exact ⟨⟨fun j => ⟨e j, he j⟩, fun _ _ h => e.injective (congrArg Subtype.val h)⟩⟩
    · rintro ⟨e⟩
      exact ⟨e.trans (Function.Embedding.subtype _), fun j => (e j).property⟩
  · simp [hu]

theorem map_interiorRanks {P : Measure DLoc} (hP : IsCauchyProcess P) (k : ℕ) :
    P.map (fun f (i : Fin k) => interiorRank i (f.restrict 1)) =
      (Measure.pi (fun _ : Fin k => expOne)).map (rankedAtoms k 1) := by
  have hp := (cauchy_jumps_poisson_proof hP 1).restrict measurableSet_interiorWindow
  have he := ranked_atoms_poisson_proof (by norm_num : (0 : ℝ) < 1)
    (atomIntensity_interior ▸ hp) k
  simpa only [interiorRank_eq_atomRank] using he

end Theorem3
end CriticalCauchyCondensation

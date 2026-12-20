module

public import CriticalCauchyCondensation.Proofs.Theorem3.Ranks
public import CriticalCauchyCondensation.Proofs.CauchyFunctionalLimit
import all BGW.StableTrees.IndexOne.LadderTimesAuxCenter
import BGW.StableTrees.IndexOne.LadderTimes
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

@[expose] public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccTheorem3WalkListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTheorem3WalkGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTheorem3WalkMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Theorem3

/-- The maximum degree forced by the bridge sum, and the positive residual increment ranks. -/
def residualVector (ν : Measure ℤ) (a : ℕ → ℝ) (n k : ℕ)
    (x : Fin (n - 1) → ℤ) : ℝ × (Fin k → ℝ) :=
  (-(∑ j, (x j : ℝ)) / |b ν a n|, fun i => positiveRank (fun j => (x j : ℝ) / a n) i)

private def path (ν : Measure ℤ) (a : ℕ → ℝ) (n : ℕ) (ω : Increments) : D 1 ℝ :=
  (centeredWalkD n (a n) (b ν a n) ω).restrict 1

omit [IsProbabilityMeasure ν] in
private theorem path_apply (n : ℕ) (ω : Increments) (t : unitInterval) :
    path ν a n ω t =
      (W ω ⌊(n : ℝ) * t.val⌋.toNat : ℝ) / a n - (b ν a n / a n) * t.val := by
  change (W ω ⌊(n : ℝ) * (t.val - 0)⌋.toNat : ℝ) / a n - _ = _
  rw [sub_zero]
  rfl

omit [IsProbabilityMeasure ν] in
private theorem leftLim_path {n : ℕ} (hn : 0 < n) (ω : Increments)
    (t : unitInterval) (ht : (0 : ℝ) < t.val) :
    Function.leftLim (path ν a n ω) t =
      (W ω (⌈(n : ℝ) * t.val⌉ - 1).toNat : ℝ) / a n - (b ν a n / a n) * t.val := by
  let f : unitInterval → ℝ := fun s => (n : ℝ) * s.val
  have hf : Continuous f := by fun_prop
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have htend : Tendsto f (𝓝[<] t) (𝓝[<] f t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hf.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_lt_mul_of_pos_left hs hpos
  have hfloor := (tendsto_floor_left_pure_ceil_sub_one (f t)).comp htend
  have hstep := (tendsto_pure_nhds (fun z : ℤ => (W ω z.toNat : ℝ) / a n) _).comp hfloor
  have hc : Continuous (fun s : unitInterval => (b ν a n / a n) * s.val) := by fun_prop
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  apply leftLim_eq_of_tendsto
  have h := hstep.sub (hc.continuousAt (x := t) |>.mono_left nhdsWithin_le_nhds)
  exact h.congr (fun s => (path_apply n ω s).symm)

private def grid {n : ℕ} (j : Fin (n - 1)) : interiorTime := by
  have h : j.val + 1 < n := by omega
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlt : ((j.val : ℝ) + 1) / n < 1 := by
    apply (div_lt_iff₀ hp).mpr
    rw [one_mul]
    exact_mod_cast h
  have hgt : 0 < ((j.val : ℝ) + 1) / n := by positivity
  exact ⟨⟨_, hgt.le, hlt.le⟩, hgt, hlt⟩

private theorem grid_injective (n : ℕ) : Function.Injective (@grid n) := by
  intro i j h
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := i.isLt; omega)
  have he := congrArg (fun t : interiorTime => t.val.val) h
  change ((i.val : ℝ) + 1) / n = ((j.val : ℝ) + 1) / n at he
  apply Fin.ext
  exact_mod_cast add_right_cancel ((div_left_inj' hp.ne').mp he)

omit [IsProbabilityMeasure ν] in
private theorem interiorJump_grid {n : ℕ} (ω : Increments) (j : Fin (n - 1)) :
    interiorJump (path ν a n ω) (grid j) = (ω j : ℝ) / a n := by
  have hn : 0 < n := by have := j.isLt; omega
  have hp : (n : ℝ) ≠ 0 := by positivity
  let t := (grid j).val
  have ht : (n : ℝ) * t.val = ((j.val + 1 : ℕ) : ℝ) := by
    change (n : ℝ) * (((j.val : ℝ) + 1) / n) = _
    push_cast
    field_simp
  unfold interiorJump
  rw [leftLim_path hn ω t (grid j).property.1, path_apply]
  change ((W ω ⌊(n : ℝ) * t.val⌋.toNat : ℝ) / a n - _) -
    ((W ω (⌈(n : ℝ) * t.val⌉ - 1).toNat : ℝ) / a n - _) = _
  rw [ht]
  simp only [Int.floor_natCast, Int.ceil_natCast, Int.toNat_natCast]
  rw [show ((↑(j.val + 1) : ℤ) - 1).toNat = j.val by omega]
  have he : W ω (j.val + 1) = W ω j.val + ω j.val := walkPath_succ ω j.val
  rw [he, Int.cast_add]
  ring

omit [IsProbabilityMeasure ν] in
private theorem on_grid_of_jump {n : ℕ} (hn : 0 < n) (ω : Increments) (t : interiorTime)
    (ht : 0 < interiorJump (path ν a n ω) t) : ∃ j : Fin (n - 1), grid j = t := by
  let r := (n : ℝ) * t.val.val
  have hp : (0 : ℝ) < n := by positivity
  have hr0 : 0 < r := mul_pos hp t.property.1
  have hrn : r < n := by simpa [r] using mul_lt_mul_of_pos_left t.property.2 hp
  have hr : r = (⌊r⌋ : ℝ) := by
    by_contra h
    have hc : ⌈r⌉ - 1 = ⌊r⌋ := by
      have hh := Int.floor_le r
      have hl := lt_of_le_of_ne hh (Ne.symm h)
      have hlow : ⌊r⌋ < ⌈r⌉ := (Int.lt_ceil).mpr (by exact hl)
      have hu : ⌈r⌉ ≤ ⌊r⌋ + 1 := (Int.ceil_le).mpr (by push_cast; exact (Int.lt_floor_add_one r).le)
      omega
    unfold interiorJump at ht
    rw [leftLim_path hn ω t.val t.property.1, path_apply] at ht
    change 0 < ((W ω ⌊r⌋.toNat : ℝ) / a n - _) -
      ((W ω (⌈r⌉ - 1).toNat : ℝ) / a n - _) at ht
    rw [hc, sub_self] at ht
    exact (lt_irrefl 0) ht
  have hz0 : 0 < ⌊r⌋ := by exact_mod_cast hr ▸ hr0
  have hzn : ⌊r⌋ < (n : ℤ) := by exact_mod_cast hr ▸ hrn
  let j : Fin (n - 1) := ⟨⌊r⌋.toNat - 1, by omega⟩
  refine ⟨j, Subtype.ext (Subtype.ext ?_)⟩
  change ((j.val : ℝ) + 1) / n = t.val.val
  apply (div_eq_iff hp.ne').mpr
  rw [mul_comm]
  change _ = r
  rw [hr]
  exact_mod_cast (show (j.val : ℤ) + 1 = ⌊r⌋ by dsimp [j]; omega)

omit [IsProbabilityMeasure ν] in
private theorem interiorRank_path {n : ℕ} (hn : 0 < n) (ω : Increments) (i : ℕ) :
    interiorRank i (path ν a n ω) =
      positiveRank (fun j : Fin (n - 1) => (ω j : ℝ) / a n) i := by
  classical
  unfold interiorRank positiveRank
  congr 1
  ext u
  constructor
  · rintro ⟨hu, e, he⟩
    have hgrid (j) := on_grid_of_jump hn ω (e j) (hu.trans_le (he j))
    choose g hg using hgrid
    refine ⟨hu, ⟨g, ?_⟩, fun j => ?_⟩
    · intro l m h
      exact e.injective ((hg l).symm.trans ((congrArg grid h).trans (hg m)))
    · change u ≤ (ω (g j) : ℝ) / a n
      rw [← interiorJump_grid (ν := ν) (a := a) ω (g j), hg]
      exact he j
  · rintro ⟨hu, e, he⟩
    refine ⟨hu, e.trans ⟨grid, grid_injective n⟩, fun j => ?_⟩
    change u ≤ interiorJump (path ν a n ω) (grid (e j))
    rw [interiorJump_grid]
    exact he j

omit [IsProbabilityMeasure ν] in
private theorem measurable_path (n : ℕ) : Measurable (path ν a n) :=
  CauchyFunctionalLimit.measurable_centeredWalkD_restrict 1 n

theorem weakly_walk_residual (hν : HX ν L) (ha : IsNorming ν a) (k : ℕ) :
    Weakly (fun n => (walkLaw ν).map (fun ω =>
      residualVector ν a n k (fun j => ω j))) (localDegreeLimit k) := by
  obtain ⟨P, hP, hlim⟩ := cauchy_functional_limit_proof hν ha
  let : IsProbabilityMeasure P := hP.1
  let : IsProbabilityMeasure (walkLaw ν) := by unfold walkLaw; infer_instance
  let rankVec (f : D 1 ℝ) : Fin k → ℝ := fun i => interiorRank i f
  let F (f : D 1 ℝ) : ℝ × (Fin k → ℝ) := (Function.leftLim f 1, rankVec f)
  have hcRank : Continuous rankVec :=
    continuous_pi fun i => (lipschitz_interiorRank i).continuous
  have hcF : Continuous F := lipschitz_terminalLeft.continuous.prodMk hcRank
  have hD : TendstoInDistribution (path ν a) atTop (DLoc.restrict 1) (fun _ => walkLaw ν) P := by
    refine ⟨fun n => (measurable_path n).aemeasurable,
      (DLoc.measurable_restrict 1).aemeasurable, ?_⟩
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr (hlim 1)
  have hFD := hD.continuous_comp hcF
  have hcoef := LadderTimesAux.a_div_absCenter (CauchyFunctionalLimit.indexOneStepLaw hν)
    hν.centered ha
  have hcoefM : TendstoInMeasure (walkLaw ν)
      (fun n (_ : Increments) => a n / |b ν a n|) atTop (fun _ => (0 : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => hcoef)
  let G (z : (ℝ × (Fin k → ℝ)) × ℝ) : ℝ × (Fin k → ℝ) :=
    (1 - z.1.1 * z.2, z.1.2)
  have hG : Continuous G := by dsimp [G]; fun_prop
  have hGD := hFD.continuous_comp_prodMk_of_tendstoInMeasure_const hG hcoefM
    (fun _ => aemeasurable_const)
  have hneg := cauchy_truncCentering_eventually_neg_and_abs_tendsto
    (CauchyFunctionalLimit.indexOneStepLaw hν) hν.centered ha
  have hp : ∀ᶠ n in atTop, 0 < a n :=
    ((CauchyFunctionalLimit.indexOneStepLaw hν).tendsto_scale_atTop ha).eventually_gt_atTop 0
  have hlaw : P.map (fun f => G (F (f.restrict 1), 0)) = localDegreeLimit k := by
    let pair (z : Fin k → ℝ) : ℝ × (Fin k → ℝ) := (1, z)
    have hpair : Measurable pair := measurable_const.prodMk measurable_id
    have hrank : Measurable (fun f : DLoc => rankVec (f.restrict 1)) :=
      hcRank.measurable.comp (DLoc.measurable_restrict 1)
    have haRank : Measurable (rankedAtoms k 1) :=
      measurable_pi_iff.mpr fun i => measurable_const.div
        (Finset.measurable_fun_sum _ fun j _ => by split_ifs <;> fun_prop)
    calc
      _ = P.map (pair ∘ fun f => rankVec (f.restrict 1)) := by
        congr 1
        funext f
        simp [G, F, pair]
      _ = (P.map (fun f => rankVec (f.restrict 1))).map pair :=
        (Measure.map_map hpair hrank).symm
      _ = _ := by
        have h := map_interiorRanks hP k
        change P.map (fun f => rankVec (f.restrict 1)) = _ at h
        rw [h, Measure.map_map hpair haRank]
        rfl
  intro φ
  rw [← hlaw]
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hGD.tendsto φ).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ), hp, hneg.1] with n hn han hbn
  congr 1
  apply Measure.map_congr
  apply ae_of_all
  intro ω
  apply Prod.ext
  · change 1 - Function.leftLim (path ν a n ω) 1 * (a n / |b ν a n|) =
      -(∑ j : Fin (n - 1), (ω j : ℝ)) / |b ν a n|
    rw [leftLim_path hn ω 1 (by norm_num)]
    norm_num
    rw [abs_of_neg hbn]
    have hsum : (∑ j : Fin (n - 1), (ω j : ℝ)) = (W ω (n - 1) : ℝ) := by
      change (∑ j : Fin (n - 1), (ω j : ℝ)) = ((∑ j ∈ Finset.range (n - 1), ω j : ℤ) : ℝ)
      rw [Int.cast_sum]
      exact Fin.sum_univ_eq_sum_range (fun i : ℕ => (ω i : ℝ)) (n - 1)
    rw [hsum]
    field_simp [han.ne', hbn.ne]
    ring
  · funext i
    exact interiorRank_path hn ω i

end Theorem3
end CriticalCauchyCondensation

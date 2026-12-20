module

public import CriticalCauchyCondensation.Proofs.Theorem6.Window

@[expose] public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccTheorem6StepRanksListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTheorem6StepRanksGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTheorem6StepRanksMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Theorem6

def gridTime {R : ℝ≥0} {n h : ℕ} (hh : (h : ℝ) / n ≤ R) :
    Icc (0 : ℝ) R := ⟨(h : ℝ) / n, by positivity, hh⟩

private theorem leftLim_centered {R : ℝ≥0} {n : ℕ} (hn : 0 < n) (A c : ℝ)
    (ω : Increments) (t : Icc (0 : ℝ) R) (ht : 0 < (t : ℝ)) :
    Function.leftLim ((centeredWalkD n A c ω).restrict R) t =
      (W ω (⌈(n : ℝ) * (t : ℝ)⌉ - 1).toNat : ℝ) / A - c / A * (t : ℝ) := by
  let : (𝓝[<] t).NeBot :=
    nhdsLT_neBot_of_exists_lt ⟨zeroTime R.coe_nonneg, ht⟩
  let u (s : Icc (0 : ℝ) R) := (n : ℝ) * (s : ℝ)
  have hc : Continuous u := continuous_const.mul continuous_subtype_val
  have hleft : Tendsto u (𝓝[<] t) (𝓝[<] u t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_lt_mul_of_pos_left hs (Nat.cast_pos.mpr hn)
  have hf := (tendsto_floor_left_pure_ceil_sub_one (u t)).comp hleft
  have hvalue := (tendsto_pure_nhds (fun j : ℤ => (W ω j.toNat : ℝ) / A) _).comp hf
  have hlinear : Tendsto (fun s : Icc (0 : ℝ) R => c / A * (s : ℝ)) (𝓝[<] t)
      (𝓝 (c / A * (t : ℝ))) :=
    (continuous_const.mul continuous_subtype_val).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply leftLim_eq_of_tendsto
  refine (hvalue.sub hlinear).congr (fun s => ?_)
  change (W ω ⌊(n : ℝ) * (s : ℝ)⌋.toNat : ℝ) / A - c / A * (s : ℝ) =
    (W ω ⌊(n : ℝ) * ((s : ℝ) - 0)⌋.toNat : ℝ) / A - c / A * (s : ℝ)
  rw [sub_zero]

theorem jumpSize_gridTime {R : ℝ≥0} {n j : ℕ} (hn : 0 < n)
    (hj : ((j + 1 : ℕ) : ℝ) / n ≤ R) (A c : ℝ) (ω : Increments) :
    jumpSize ((centeredWalkD n A c ω).restrict R) (gridTime hj) = (ω j : ℝ) / A := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpos : 0 < (gridTime hj : ℝ) := by change 0 < ((j + 1 : ℕ) : ℝ) / n; positivity
  rw [jumpSize, leftLim_centered hn A c ω _ hpos]
  change ((W ω ⌊(n : ℝ) * (((j + 1 : ℕ) : ℝ) / n - 0)⌋.toNat : ℝ) / A -
    c / A * (((j + 1 : ℕ) : ℝ) / n)) -
    ((W ω (⌈(n : ℝ) * (((j + 1 : ℕ) : ℝ) / n)⌉ - 1).toNat : ℝ) / A -
      c / A * (((j + 1 : ℕ) : ℝ) / n)) = _
  rw [sub_zero, mul_div_cancel₀ _ hn'.ne', Int.floor_natCast, Int.ceil_natCast,
    Int.toNat_natCast]
  have hsub : ((↑(j + 1) : ℤ) - 1).toNat = j := by omega
  rw [hsub]
  have hw : W ω (j + 1) = W ω j + ω j := walkPath_succ ω j
  rw [hw, Int.cast_add, add_div]
  ring

private theorem positive_jump_grid {R : ℝ≥0} {n : ℕ} (hn : 0 < n)
    {A c : ℝ} {ω : Increments} {t : Icc (0 : ℝ) R}
    (ht : 0 < jumpSize ((centeredWalkD n A c ω).restrict R) t) :
    ∃ j : ℕ, (t : ℝ) = ((j + 1 : ℕ) : ℝ) / n := by
  have hpos : 0 < (t : ℝ) := by
    by_contra! h
    have he : t = zeroTime R.coe_nonneg := Subtype.ext (le_antisymm h t.2.1)
    rw [he, jumpSize_zeroTime] at ht
    exact (lt_irrefl _ ht)
  let x := (n : ℝ) * (t : ℝ)
  have hx : 0 < x := mul_pos (Nat.cast_pos.mpr hn) hpos
  have heq : x = (⌊x⌋ : ℝ) := by
    by_contra! h
    have hlt : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le _) (Ne.symm h)
    have hceil : ⌈x⌉ = ⌊x⌋ + 1 := Int.ceil_eq_iff.mpr
      (by push_cast; constructor <;> linarith [Int.lt_floor_add_one x])
    rw [jumpSize, leftLim_centered hn A c ω _ hpos] at ht
    change 0 < ((W ω ⌊(n : ℝ) * ((t : ℝ) - 0)⌋.toNat : ℝ) / A - c / A * (t : ℝ)) -
      ((W ω (⌈x⌉ - 1).toNat : ℝ) / A - c / A * (t : ℝ)) at ht
    simp only [sub_zero, show (n : ℝ) * (t : ℝ) = x from rfl, hceil, add_sub_cancel_right, sub_self, lt_irrefl] at ht
  have hfloor : 0 < ⌊x⌋ := by exact_mod_cast (heq ▸ hx)
  let j := ⌊x⌋.toNat - 1
  have hj : (↑(j + 1) : ℤ) = ⌊x⌋ := by dsimp [j]; omega
  refine ⟨j, (eq_div_iff (Nat.cast_ne_zero.mpr hn.ne')).mpr ?_⟩
  rw [mul_comm]
  change x = _
  exact heq.trans (by exact_mod_cast hj.symm)

theorem jumpRank_cutPath_gridTime {R : ℝ≥0} {n h : ℕ} (hn : 0 < n)
    (hh : (h : ℝ) / n ≤ R) (A c : ℝ) (ω : Increments) (i : ℕ) :
    jumpRank i (cutPath R ((centeredWalkD n A c ω).restrict R) (gridTime hh)) =
      rank (fun j : Fin h => (ω j.val : ℝ) / A) i := by
  let f := (centeredWalkD n A c ω).restrict R
  let r := gridTime hh
  let w := jumpSize (cutPath R f r)
  let v (j : Fin h) := (ω j.val : ℝ) / A
  let g (j : Fin h) : Icc (0 : ℝ) R :=
    gridTime ((div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt j.isLt))
      (Nat.cast_nonneg n)).trans hh)
  have hg (j : Fin h) : w (g j) = v j := by
    change jumpSize (cutPath R f r) (g j) = _
    rw [jumpSize_cutPath, ite_eq_left (show g j ≤ r by
      change ((j.val + 1 : ℕ) : ℝ) / n ≤ (h : ℝ) / n
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt j.isLt))
        (Nat.cast_nonneg n))]
    exact jumpSize_gridTime hn _ A c ω
  have hginj : Function.Injective g := by
    intro j k he
    have he' : ((j.val + 1 : ℕ) : ℝ) / n = ((k.val + 1 : ℕ) : ℝ) / n :=
      congrArg Subtype.val he
    apply Fin.ext
    have hhj := (div_left_inj' (Nat.cast_ne_zero.mpr hn.ne')).mp he'
    exact Nat.succ.inj (Nat.cast_injective hhj)
  change rank w i = rank v i
  apply le_antisymm
  · apply rank_le (rank_nonneg v i)
    rintro x hx ⟨e, he⟩
    have hew (j : Fin (i + 1)) : 0 < w (e j) := hx.trans_le (he j)
    have hegrid (j : Fin (i + 1)) : ∃ k : Fin h, g k = e j := by
      have hpos := hew j
      change 0 < jumpSize (cutPath R f r) (e j) at hpos
      rw [jumpSize_cutPath] at hpos
      split_ifs at hpos with hl
      · obtain ⟨k, hk⟩ := positive_jump_grid hn hpos
        have hkh : k < h := by
          change (e j : ℝ) ≤ (h : ℝ) / n at hl
          rw [hk] at hl
          have hcast := (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mp hl
          exact Nat.lt_of_succ_le (Nat.cast_le.mp hcast)
        exact ⟨⟨k, hkh⟩, Subtype.ext hk.symm⟩
      · exact (lt_irrefl _ hpos).elim
    choose k hk using hegrid
    let l : Fin (i + 1) ↪ Fin h :=
      ⟨k, fun j₁ j₂ hh => e.injective (by rw [← hk j₁, ← hk j₂, hh])⟩
    exact le_rank (Set.finite_range _).bddAbove hx l fun j => by
      change x ≤ v (k j)
      rw [← hg, hk]
      exact he j
  · have h := rank_le_add_of_embedding (v := v) (w := w)
      (bddAbove_jumpSize (cutPath R f r)) i (show (0 : ℝ) ≤ 0 from le_rfl) ⟨g, hginj⟩
      (fun j => by change v j ≤ w (g j) + 0; rw [hg, add_zero])
    simpa only [add_zero] using h

end Theorem6
end CriticalCauchyCondensation

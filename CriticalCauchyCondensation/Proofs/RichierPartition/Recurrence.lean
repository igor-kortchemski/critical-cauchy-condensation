module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The numerical Tutte recurrence for the corrected weights. -/

public section

noncomputable section

open Filter Finset
open scoped Topology

namespace CriticalCauchyCondensation.RichierPartition

/-- The scaled disk partition candidate is three times this sequence at natural indices. -/
@[expose] def diskTerm (i : ℤ) : ℝ := ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 3))⁻¹

private def reciprocal (i : ℤ) : ℝ := (2 * (i : ℝ) + 1)⁻¹

private theorem denominator_ne (i : ℤ) : (2 * (i : ℝ) + 1) ≠ 0 := by
  intro hi
  have he : (((2 * i + 1 : ℤ) : ℝ)) = 0 := by push_cast; exact hi
  exact (show 2 * i + 1 ≠ 0 by omega) (by exact_mod_cast he)

private theorem denominator_three_ne (i : ℤ) : (2 * (i : ℝ) + 3) ≠ 0 := by
  convert denominator_ne (i + 1) using 1
  push_cast
  ring

private theorem diskTerm_neg (i : ℤ) : diskTerm (-i - 2) = diskTerm i := by
  unfold diskTerm
  push_cast
  ring_nf

private theorem reciprocal_neg (i : ℤ) : reciprocal (-i - 1) = -reciprocal i := by
  unfold reciprocal
  push_cast
  rw [show 2 * (-(i : ℝ) - 1) + 1 = -(2 * (i : ℝ) + 1) by ring, inv_neg]

private theorem diskTerm_telescope (i : ℤ) :
    diskTerm i = (reciprocal i - reciprocal (i + 1)) / 2 := by
  unfold diskTerm reciprocal
  push_cast
  have h := denominator_ne i
  have h' := denominator_three_ne i
  rw [show 2 * ((i : ℝ) + 1) + 1 = 2 * (i : ℝ) + 3 by ring]
  field_simp
  ring

theorem diskTerm_nonneg (i : ℕ) : 0 ≤ diskTerm i := by
  unfold diskTerm
  positivity

theorem sum_range_diskTerm (n : ℕ) :
    (∑ i ∈ range n, diskTerm (i : ℕ)) = (1 - (2 * (n : ℝ) + 1)⁻¹) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, ih, diskTerm_telescope]
    simp only [reciprocal, Int.cast_natCast, Int.cast_add, Int.cast_one, Nat.cast_succ]
    ring

private theorem tendsto_reciprocal (c : ℕ) :
    Tendsto (fun n : ℕ => reciprocal ((n : ℤ) + c)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 2 * (n : ℝ) + (2 * (c : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0 : ℝ) < 2 by norm_num))
  refine (tendsto_inv_atTop_zero.comp h).congr fun n => ?_
  simp only [Function.comp_apply, reciprocal, Int.cast_add, Int.cast_natCast]
  ring_nf

theorem hasSum_diskTerm : HasSum (fun i : ℕ => diskTerm (i : ℕ)) (1 / 2 : ℝ) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg diskTerm_nonneg _).mpr
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_reciprocal 0)).div_const (2 : ℝ)
  simp only [Nat.cast_zero, add_zero, sub_zero] at h
  refine h.congr fun n => ?_
  rw [sum_range_diskTerm]
  simp [reciprocal]

private def convolution (n : ℕ) (i : ℤ) : ℝ :=
  diskTerm i * diskTerm ((n : ℤ) - 1 - i)

private def firstCoefficient (n : ℕ) : ℝ := (2 * (2 * (n : ℝ)) * (2 * (n : ℝ) + 2))⁻¹

private def secondCoefficient (n : ℕ) : ℝ := -(2 * (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 4))⁻¹

private theorem convolution_partial_fractions {n : ℕ} (hn : 0 < n) (i : ℤ) :
    convolution n i =
      firstCoefficient n * (reciprocal i + reciprocal ((n : ℤ) - 1 - i)) +
      secondCoefficient n * (reciprocal (i + 1) + reciprocal ((n : ℤ) - i)) := by
  have hi := denominator_ne i
  have hi' := denominator_three_ne i
  have hj := denominator_ne ((n : ℤ) - 1 - i)
  have hj' := denominator_three_ne ((n : ℤ) - 1 - i)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h₁ : 2 * (n : ℝ) ≠ 0 := by positivity
  have h₂ : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
  have h₃ : 2 * (n : ℝ) + 4 ≠ 0 := by positivity
  unfold convolution diskTerm reciprocal firstCoefficient secondCoefficient
  push_cast at hj hj' ⊢
  rw [show 2 * ((i : ℝ) + 1) + 1 = 2 * (i : ℝ) + 3 by ring,
    show 2 * ((n : ℝ) - i) + 1 = 2 * ((n : ℝ) - 1 - i) + 3 by ring]
  field_simp
  ring

private theorem sum_range_reciprocal (m r : ℕ) :
    (∑ j ∈ range (m + m + r), reciprocal ((j : ℤ) - m)) =
      ∑ j ∈ range r, reciprocal ((m : ℤ) + j) := by
  have hnegative : (∑ j ∈ range m, reciprocal ((j : ℤ) - m)) =
      -(∑ j ∈ range m, reciprocal j) := by
    rw [← sum_range_reflect (fun j => reciprocal ((j : ℤ) - m)) m, ← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [show (↑(m - 1 - j) : ℤ) - m = -(j : ℤ) - 1 by omega, reciprocal_neg]
  rw [show m + m + r = m + (m + r) by omega, sum_range_add, hnegative]
  simp only [sum_range_add, Int.natCast_add, add_sub_cancel_left]
  rw [neg_add_cancel_left]

private theorem convolution_reflect (n : ℕ) (i : ℤ) :
    convolution n ((n : ℤ) - 1 - i) = convolution n i := by
  unfold convolution
  rw [show (n : ℤ) - 1 - ((n : ℤ) - 1 - i) = i by omega, mul_comm]

private theorem sum_range_convolution_partial_fractions {n : ℕ} (hn : 0 < n) (N : ℕ) :
    (∑ j ∈ range (n + 2 * (N + 1)), convolution n ((j : ℤ) - (N + 1 : ℕ))) =
      2 * firstCoefficient n * (∑ j ∈ range n, reciprocal ((N : ℤ) + 1 + j)) +
      2 * secondCoefficient n * (∑ j ∈ range (n + 2), reciprocal ((N : ℤ) + j)) := by
  let m := n + 2 * (N + 1)
  have reflect (s : ℤ) :
      (∑ j ∈ range m, reciprocal ((j : ℤ) - (N + 1 : ℕ) + s)) =
      ∑ j ∈ range m, reciprocal ((n : ℤ) - 1 - ((j : ℤ) - (N + 1 : ℕ)) + s) := by
    rw [← sum_range_reflect (fun j => reciprocal ((j : ℤ) - (N + 1 : ℕ) + s)) m]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    congr 1
    dsimp [m] at hj' ⊢
    omega
  have h₀ : (∑ j ∈ range m, reciprocal ((j : ℤ) - (N + 1 : ℕ))) =
      ∑ j ∈ range n, reciprocal ((N : ℤ) + 1 + j) := by
    have hm : m = (N + 1) + (N + 1) + n := by dsimp [m]; omega
    rw [hm, sum_range_reciprocal]
    simp only [Int.natCast_succ]
  have h₁ : (∑ j ∈ range m, reciprocal ((j : ℤ) - N)) =
      ∑ j ∈ range (n + 2), reciprocal ((N : ℤ) + j) := by
    have hm : m = N + N + (n + 2) := by dsimp [m]; omega
    rw [hm, sum_range_reciprocal]
  change (∑ j ∈ range m, _) = _
  simp only [convolution_partial_fractions hn, sum_add_distrib, ← mul_sum]
  have hreflect₀ := reflect 0
  simp only [add_zero] at hreflect₀
  rw [← hreflect₀]
  have hs₁ (j : ℕ) : (j : ℤ) - (N + 1 : ℕ) + 1 = (j : ℤ) - N := by omega
  have hs₂ (j : ℕ) :
      (n : ℤ) - ((j : ℤ) - (N + 1 : ℕ)) =
        (n : ℤ) - 1 - ((j : ℤ) - (N + 1 : ℕ)) + 1 := by omega
  simp only [hs₂, ← reflect 1, hs₁, h₀, h₁]
  ring

private theorem sum_range_convolution_split (n N : ℕ) :
    (∑ j ∈ range (n + 2 * (N + 1)), convolution n ((j : ℤ) - (N + 1 : ℕ))) =
      (∑ j ∈ range n, convolution n j) - 2 * diskTerm n +
      2 * ∑ j ∈ range N, diskTerm j * diskTerm ((n : ℤ) + j + 1) := by
  have hnegative : (∑ j ∈ range (N + 1), convolution n ((j : ℤ) - (N + 1 : ℕ))) =
      ∑ j ∈ range (N + 1), convolution n (-1 - (j : ℤ)) := by
    rw [← sum_range_reflect (fun j => convolution n ((j : ℤ) - (N + 1 : ℕ))) (N + 1)]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    congr 1
    omega
  have hfirst : convolution n (-1) = -diskTerm n := by
    unfold convolution
    rw [show (n : ℤ) - 1 - -1 = n by omega]
    have he : diskTerm (-1) = -1 := by norm_num [diskTerm]
    rw [he, neg_one_mul]
  have htail (j : ℕ) :
      convolution n (-1 - (↑(j + 1) : ℤ)) = diskTerm j * diskTerm ((n : ℤ) + j + 1) := by
    unfold convolution
    rw [show -1 - (↑(j + 1) : ℤ) = -(j : ℤ) - 2 by omega, diskTerm_neg]
    congr 2
    omega
  have hright (j : ℕ) : convolution n ((n : ℤ) + j) = convolution n (-1 - (j : ℤ)) := by
    rw [← convolution_reflect n ((n : ℤ) + j)]
    congr 1
    omega
  have hoffset (j : ℕ) : (↑(N + 1 + j) : ℤ) - (N + 1 : ℕ) = j := by omega
  rw [show n + 2 * (N + 1) = (N + 1) + (n + (N + 1)) by omega,
    sum_range_add, hnegative]
  simp only [hoffset]
  rw [sum_range_add (fun j => convolution n j) n (N + 1)]
  simp only [Int.natCast_add, hright]
  rw [sum_range_succ' (fun j => convolution n (-1 - (j : ℤ))) N]
  simp only [htail, Int.natCast_zero, sub_zero, hfirst]
  ring

theorem diskTerm_le_one (i : ℕ) : diskTerm i ≤ 1 := by
  unfold diskTerm
  push_cast
  apply inv_le_one_of_one_le₀
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  nlinarith

private theorem summable_convolution_tail (n : ℕ) :
    Summable fun j : ℕ => diskTerm j * diskTerm ((n : ℤ) + j + 1) := by
  have hcast (j : ℕ) : (↑(n + j + 1) : ℤ) = (n : ℤ) + j + 1 := by push_cast; rfl
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hasSum_diskTerm.summable
  · rw [← hcast]
    exact mul_nonneg (diskTerm_nonneg j) (diskTerm_nonneg _)
  · rw [← hcast]
    exact mul_le_of_le_one_right (diskTerm_nonneg j) (diskTerm_le_one _)

private theorem tendsto_sum_reciprocal (r c : ℕ) :
    Tendsto (fun N : ℕ => ∑ j ∈ range r, reciprocal ((N : ℤ) + c + j)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (range r) (fun j _ => tendsto_reciprocal (c + j))
  simpa only [Int.natCast_add, add_assoc, sum_const_zero] using h

/-- The finite convolution and the infinite tail combine to give the numerical Tutte identity. -/
theorem diskTerm_recurrence {n : ℕ} (hn : 0 < n) :
    2 * diskTerm n =
      (∑ j ∈ range n, diskTerm (j : ℕ) * diskTerm ((n : ℤ) - 1 - j)) +
      2 * ∑' j : ℕ, diskTerm j * diskTerm ((n : ℤ) + j + 1) := by
  have htail := (summable_convolution_tail n).hasSum.tendsto_sum_nat
  have hleft := (tendsto_const_nhds (x := (∑ j ∈ range n, convolution n j) -
    2 * diskTerm n)).add (htail.const_mul 2)
  have hright := ((tendsto_sum_reciprocal n 1).const_mul (2 * firstCoefficient n)).add
    ((tendsto_sum_reciprocal (n + 2) 0).const_mul (2 * secondCoefficient n))
  simp only [Int.natCast_one, Nat.cast_zero, add_zero, mul_zero] at hright
  have hzero := tendsto_nhds_unique hleft (hright.congr fun N => by
    rw [← sum_range_convolution_split, sum_range_convolution_partial_fractions hn])
  unfold convolution at hzero
  linarith

/-- The candidate disk partition after dividing the perimeter-`2n` cell by `6^n`. -/
@[expose] def diskCandidate (n : ℕ) : ℝ := 3 * diskTerm n

/-- Tutte's equation at the corrected weights, after perimeter rescaling. -/
@[expose] def SatisfiesTutte (f : ℕ → ℝ) : Prop :=
  f 0 = 1 ∧ ∀ n : ℕ, 0 < n →
    HasSum (fun j : ℕ => diskTerm j * f (n + j + 1))
      (f n - (1 / 6 : ℝ) * ∑ i ∈ range n, f i * f (n - 1 - i))

theorem diskCandidate_tutte : SatisfiesTutte diskCandidate := by
  refine ⟨by norm_num [diskCandidate, diskTerm], fun n hn => ?_⟩
  have hsum := ((summable_convolution_tail n).hasSum.mul_left (3 : ℝ))
  have htail :
      HasSum (fun j : ℕ => diskTerm j * diskCandidate (n + j + 1))
        (3 * ∑' j : ℕ, diskTerm j * diskTerm ((n : ℤ) + j + 1)) := by
    convert hsum using 1
    ext j
    simp only [diskCandidate, Int.natCast_add, Int.natCast_one]
    ring
  convert htail using 1
  have hfin : (∑ i ∈ range n, diskCandidate i * diskCandidate (n - 1 - i)) =
      9 * ∑ i ∈ range n, diskTerm (i : ℕ) * diskTerm ((n : ℤ) - 1 - i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have he : (↑(n - 1 - i) : ℤ) = (n : ℤ) - 1 - i := by omega
    rw [diskCandidate, diskCandidate, he]
    ring
  rw [hfin, diskCandidate]
  linarith [diskTerm_recurrence hn]

private theorem exists_pos_max_of_tendsto_zero {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    {i : ℕ} (hi : 0 < d i) : ∃ n, 0 < d n ∧ ∀ j, d j ≤ d n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hd.eventually_lt_const hi)
  obtain ⟨n, -, hn⟩ := exists_max_image (range (max N (i + 1))) d
    ⟨i, mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _))⟩
  have hni := hn i (mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _)))
  refine ⟨n, hi.trans_le hni, fun j => ?_⟩
  by_cases hj : j < max N (i + 1)
  · exact hn j (mem_range.mpr hj)
  · exact (hN j (le_trans (le_max_left _ _) (le_of_not_gt hj))).le.trans hni

/-- A nonnegative solution dominated by the candidate must equal the candidate.
The bound is intended to come from the map sum truncated by edge count. -/
theorem eq_diskCandidate_of_tutte {f : ℕ → ℝ} (hf : SatisfiesTutte f)
    (hf₀ : ∀ n, 0 ≤ f n) (hle : ∀ n, f n ≤ diskCandidate n) :
    f = diskCandidate := by
  let d : ℕ → ℝ := fun n => diskCandidate n - f n
  have hdn (n : ℕ) : 0 ≤ d n := sub_nonneg.mpr (hle n)
  have hc : Tendsto diskCandidate atTop (𝓝 0) := by
    have h := (hasSum_diskTerm.summable.tendsto_cofinite_zero.const_mul (3 : ℝ))
    change Tendsto (fun n : ℕ => 3 * diskTerm (n : ℤ)) atTop (𝓝 0)
    simpa only [Nat.cofinite_eq_atTop, mul_zero] using h
  have hd : Tendsto d atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc hdn
      (fun n => sub_le_self _ (hf₀ n))
  funext i
  by_contra hne
  have hi : 0 < d i := sub_pos.mpr (lt_of_le_of_ne (hle i) hne)
  obtain ⟨n, hn, hmax⟩ := exists_pos_max_of_tendsto_zero hd hi
  have hn' : 0 < n := by
    by_contra h
    have he : n = 0 := by omega
    subst n
    simp [d, diskCandidate_tutte.1, hf.1] at hn

  let quad := fun g : ℕ → ℝ => ∑ j ∈ range n, g j * g (n - 1 - j)
  have htail :
      HasSum (fun j : ℕ => diskTerm j * d (n + j + 1))
        (d n - (1 / 6 : ℝ) * (quad diskCandidate - quad f)) := by
    convert (diskCandidate_tutte.2 n hn').sub (hf.2 n hn') using 1
    · ext j
      dsimp [d]
      ring
    · dsimp [d, quad]
      ring

  have hlin : d n - (1 / 6 : ℝ) * (quad diskCandidate - quad f) ≤ (1 / 2 : ℝ) * d n := by
    rw [← htail.tsum_eq, ← (hasSum_diskTerm.mul_right (d n)).tsum_eq]
    exact htail.summable.tsum_le_tsum
      (fun j => mul_le_mul_of_nonneg_left (hmax (n + j + 1)) (diskTerm_nonneg j))
      (hasSum_diskTerm.mul_right (d n)).summable

  have hquad : quad diskCandidate - quad f ≤
      2 * d n * (∑ j ∈ range n, diskCandidate j) := by
    dsimp [quad]
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ range n,
          (diskCandidate j * d n + d n * diskCandidate (n - 1 - j)) := by
        apply sum_le_sum
        intro j _
        let k := n - 1 - j
        have hprod :
            diskCandidate j * diskCandidate k - f j * f k =
              diskCandidate j * d k + d j * f k := by dsimp [d]; ring
        rw [hprod]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (hmax k) ((hf₀ j).trans (hle j)))
          (mul_le_mul (hmax j) (hle k) (hf₀ k) (hdn n))
      _ = _ := by
        rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_range_reflect diskCandidate n]
        ring

  have hpartial : (∑ j ∈ range n, diskCandidate j) < 3 / 2 := by
    simp only [diskCandidate, ← mul_sum, sum_range_diskTerm]
    have hpos : 0 < (2 * (n : ℝ) + 1)⁻¹ := by positivity
    linarith
  have hstrict := mul_lt_mul_of_pos_left hpartial (show 0 < d n by exact hn)
  linarith

end CriticalCauchyCondensation.RichierPartition

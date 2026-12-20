module

public import BGW.StableTrees.IndexOne.ArmendarizLoulakisAux

/-! A summability-only variant of the library's discrete Karamata tail theorem. -/

public section
noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Analysis.RegularVariation.SlowVariation
open Filter MeasureTheory Set
open scoped Topology

namespace CriticalCauchyCondensation.Lemma17

open BGW.StableTrees.IndexOne.ArmendarizLoulakisAux

-- Adapted from `BGW.StableTrees.IndexOne.ArmendarizLoulakisAux`; the existing
-- summability argument is replaced by the hypothesis `hsum` below.
/-- The index-minus-two discrete Karamata tail limit. -/
theorem karamata_tail_of_summable {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hsum : Summable (fun k : ℕ => L k / (k : ℝ)^2)) :
    Tendsto (fun r : ℕ => (r : ℝ) * natTail (fun k : ℕ => L k / (k : ℝ) ^ 2) r /
      L r) atTop (𝓝 1) := by
  let q : ℕ → ℝ := fun k => L k / (k : ℝ) ^ 2
  let H : ℕ → ℝ := natTail (fun k : ℕ => 1 / (k : ℝ) ^ 2)
  have hq : Summable q := hsum
  have hq0 : ∀ k : ℕ, 0 ≤ q k := by
    intro k
    by_cases hk : k = 0
    · simp [q, hk]
    · exact div_nonneg (hpos _ (by exact_mod_cast Nat.pos_of_ne_zero hk)).le (sq_nonneg _)
  have hqtail0 : ∀ r : ℕ, 0 ≤ natTail q r := fun r => tsum_nonneg fun j => hq0 _
  have hqtailpos : ∀ r : ℕ, 0 < natTail q r := by
    intro r
    unfold natTail
    apply (summable_natTail hq r).tsum_pos (fun j => hq0 _) 1
    have hk : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    exact div_pos (hpos _ hk) (sq_pos_of_pos hk)
  have hsq : Summable (fun k : ℕ => 1 / (k : ℝ) ^ 2) := by simp [one_div]
  obtain ⟨C, hC, N, hPot⟩ := slow_potter_nat hLmeas (fun x hx => (hpos x hx).le) hLsv
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hbound : ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, 1 < M → ∀ᶠ r : ℕ in atTop,
      (1 - δ) * ((r : ℝ) * (H r - H ⌊M * r⌋₊)) ≤
        (r : ℝ) * natTail q r / L r ∧
      (r : ℝ) * natTail q r / L r ≤
        (1 + δ) * ((r : ℝ) * (H r - H ⌊M * r⌋₊)) +
          3 * C * ((r : ℝ) ^ (1 / 2 : ℝ) * (⌊M * r⌋₊ : ℝ) ^ (-1 / 2 : ℝ)) := by
    intro δ hδ M hM
    have hM0 : 0 < M := zero_lt_one.trans hM
    obtain ⟨X, hX⟩ := slow_uniform_convergence hLmeas (fun x hx => (hpos x hx).le) hLsv
      (a := (1 : ℝ)) (b := M) one_pos hM.le hδ
    have hKtop : Tendsto (fun r : ℕ => ⌊M * r⌋₊) atTop atTop :=
      tendsto_nat_floor_mul_atTop M hM0
    filter_upwards [eventually_ge_atTop (max 1 N), eventually_ge_atTop (max 1 ⌈X⌉₊),
      hKtop.eventually_ge_atTop 1] with r hr hrX hK1
    have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
    have hrN : N ≤ r := (le_max_right _ _).trans hr
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
    have hrX' : X ≤ r := by
      exact (Nat.le_ceil X).trans (by exact_mod_cast (le_max_right 1 ⌈X⌉₊).trans hrX)
    have hMnonneg : 0 ≤ M * (r : ℝ) := by positivity
    have hrK : r ≤ ⌊M * r⌋₊ := by
      apply Nat.le_floor
      have hrM : (r : ℝ) ≤ M * r := by nlinarith
      exact hrM
    have hK0 : (0 : ℝ) < ⌊M * r⌋₊ := by exact_mod_cast hK1
    have hLr : 0 < L r := hpos _ hr0
    have hnear : ∀ k ∈ Finset.Ico r ⌊M * r⌋₊,
        (1 - δ) * L r / (k : ℝ) ^ 2 ≤ q k ∧
          q k ≤ (1 + δ) * L r / (k : ℝ) ^ 2 := by
      intro k hk
      have hrk : r ≤ k := (Finset.mem_Ico.1 hk).1
      have hkK : k < ⌊M * r⌋₊ := (Finset.mem_Ico.1 hk).2
      have hk0 : (0 : ℝ) < k := hr0.trans_le (by exact_mod_cast hrk)
      have hkM : (k : ℝ) / r ≤ M := by
        rw [div_le_iff₀ hr0]
        have hfl := Nat.floor_le hMnonneg
        exact (by exact_mod_cast (Nat.le_of_lt hkK) : (k : ℝ) ≤ ⌊M * r⌋₊).trans hfl
      have hk1 : (1 : ℝ) ≤ (k : ℝ) / r := by
        rw [le_div_iff₀ hr0]
        simpa using (show (r : ℝ) ≤ k by exact_mod_cast hrk)
      have hux := hX r hrX' ((k : ℝ) / r) ⟨hk1, hkM⟩
      have hkr : ((k : ℝ) / r) * r = (k : ℝ) := by field_simp [hr0.ne']
      rw [hkr] at hux
      have hb := abs_lt.1 hux
      constructor
      · have hb1 : 1 - δ < L k / L r := by linarith [hb.1]
        have hh := (lt_div_iff₀ hLr).1 hb1
        exact div_le_div_of_nonneg_right hh.le (sq_nonneg _)
      · have hb2 : L k / L r < 1 + δ := by linarith [hb.2]
        have hh := (div_lt_iff₀ hLr).1 hb2
        exact div_le_div_of_nonneg_right hh.le (sq_nonneg _)
    have hsum_near : (1 - δ) * L r * (∑ k ∈ Finset.Ico r ⌊M * r⌋₊,
        1 / (k : ℝ) ^ 2) ≤ ∑ k ∈ Finset.Ico r ⌊M * r⌋₊, q k ∧
        (∑ k ∈ Finset.Ico r ⌊M * r⌋₊, q k) ≤
          (1 + δ) * L r * (∑ k ∈ Finset.Ico r ⌊M * r⌋₊, 1 / (k : ℝ) ^ 2) := by
      constructor
      · rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k hk
        simpa only [one_div, div_eq_mul_inv, mul_assoc, one_mul] using (hnear k hk).1
      · rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k hk
        simpa only [one_div, div_eq_mul_inv, mul_assoc, one_mul] using (hnear k hk).2
    have hQsplit := natTail_eq_sum_Ico_add_natTail hq hrK
    have hHsplit := natTail_eq_sum_Ico_add_natTail hsq hrK
    have hQnonneg : 0 ≤ natTail q ⌊M * r⌋₊ := hqtail0 _
    have hS : (∑ k ∈ Finset.Ico r ⌊M * r⌋₊, 1 / (k : ℝ) ^ 2) =
        H r - H ⌊M * r⌋₊ := by dsimp [H]; linarith
    have hfar : natTail q ⌊M * r⌋₊ ≤
        C * L r * (r : ℝ) ^ (-1 / 2 : ℝ) *
          natTail (fun k : ℕ => (k : ℝ) ^ (-1 / 2 - 1 : ℝ)) ⌊M * r⌋₊ := by
      have hpoint : ∀ j : ℕ, q (⌊M * r⌋₊ + j) ≤
          C * L r * (r : ℝ) ^ (-1 / 2 : ℝ) *
            ((⌊M * r⌋₊ + j : ℕ) : ℝ) ^ (-1 / 2 - 1 : ℝ) := by
        intro j
        let k := ⌊M * r⌋₊ + j
        have hrk : r ≤ k := hrK.trans (Nat.le_add_right _ _)
        have hk0 : (0 : ℝ) < k := hr0.trans_le (by exact_mod_cast hrk)
        have hk1 : (1 : ℝ) ≤ (k : ℝ) / r := by
          rw [le_div_iff₀ hr0]
          simpa using (show (r : ℝ) ≤ k by exact_mod_cast hrk)
        have hp := (hPot r hrN ((k : ℝ) / r) hk1).2
        have hkr : (r : ℝ) * ((k : ℝ) / r) = (k : ℝ) := by field_simp [hr0.ne']
        rw [hkr] at hp
        have hp' : L k ≤ C * ((k : ℝ) / r) ^ (1 / 2 : ℝ) * L r :=
          (div_le_iff₀ hLr).1 hp
        change q k ≤ C * L r * (r : ℝ) ^ (-1 / 2 : ℝ) * (k : ℝ) ^ (-1 / 2 - 1 : ℝ)
        calc
          q k = L k / (k : ℝ) ^ 2 := rfl
          _ ≤ (C * ((k : ℝ) / r) ^ (1 / 2 : ℝ) * L r) / (k : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hp' (sq_nonneg _)
          _ = C * L r * (r : ℝ) ^ (-1 / 2 : ℝ) * (k : ℝ) ^ (-1 / 2 - 1 : ℝ) := by
            rw [Real.div_rpow hk0.le hr0.le]
            rw [show (-1 / 2 - 1 : ℝ) = 1 / 2 + (-1) + (-1) by ring]
            rw [Real.rpow_add hk0, Real.rpow_add hk0]
            simp only [Real.rpow_neg_one]
            norm_num [Real.rpow_two]
            simp only [Real.rpow_neg hr0.le]
            field_simp [hk0.ne', hr0.ne']
      have hsmall : Summable (fun j : ℕ => q (⌊M * r⌋₊ + j)) := summable_natTail hq _
      have hpow : Summable (fun k : ℕ => (k : ℝ) ^ (-1 / 2 - 1 : ℝ)) := by
        apply Real.summable_nat_rpow.2
        norm_num
      have hbig : Summable (fun j : ℕ => C * L r * (r : ℝ) ^ (-1 / 2 : ℝ) *
          ((⌊M * r⌋₊ + j : ℕ) : ℝ) ^ (-1 / 2 - 1 : ℝ)) :=
        (summable_natTail hpow _).mul_left _
      unfold natTail
      rw [← tsum_mul_left]
      exact hsmall.tsum_le_tsum hpoint hbig
    have hpow_tail := natTail_rpow_neg_add_one_le (s := (1 / 2 : ℝ))
      (show (0 : ℝ) < 1 / 2 by norm_num) hK1
    have hQK : natTail q ⌊M * r⌋₊ ≤
        3 * C * L r * (r : ℝ) ^ (-1 / 2 : ℝ) * (⌊M * r⌋₊ : ℝ) ^ (-1 / 2 : ℝ) := by
      calc
        natTail q ⌊M * r⌋₊ ≤ C * L r * (r : ℝ) ^ (-1 / 2 : ℝ) *
            natTail (fun k : ℕ => (k : ℝ) ^ (-1 / 2 - 1 : ℝ)) ⌊M * r⌋₊ := hfar
        _ ≤ C * L r * (r : ℝ) ^ (-1 / 2 : ℝ) *
            ((1 + 1 / (1 / 2 : ℝ)) * (⌊M * r⌋₊ : ℝ) ^ (-1 / 2 : ℝ)) := by
          gcongr
          convert hpow_tail using 1 <;> norm_num
        _ = 3 * C * L r * (r : ℝ) ^ (-1 / 2 : ℝ) *
            (⌊M * r⌋₊ : ℝ) ^ (-1 / 2 : ℝ) := by ring
    have hratioK : (r : ℝ) / L r * natTail q ⌊M * r⌋₊ ≤
        3 * C * ((r : ℝ) ^ (1 / 2 : ℝ) * (⌊M * r⌋₊ : ℝ) ^ (-1 / 2 : ℝ)) := by
      calc
        (r : ℝ) / L r * natTail q ⌊M * r⌋₊ ≤ (r : ℝ) / L r *
            (3 * C * L r * (r : ℝ) ^ (-1 / 2 : ℝ) *
              (⌊M * r⌋₊ : ℝ) ^ (-1 / 2 : ℝ)) := by gcongr
        _ = 3 * C * ((r : ℝ) ^ (1 / 2 : ℝ) *
            (⌊M * r⌋₊ : ℝ) ^ (-1 / 2 : ℝ)) := by
          have hrpow : (r : ℝ) * (r : ℝ) ^ (-1 / 2 : ℝ) = (r : ℝ) ^ (1 / 2 : ℝ) := by
            calc
              (r : ℝ) * (r : ℝ) ^ (-1 / 2 : ℝ) =
                  (r : ℝ) ^ (1 : ℝ) * (r : ℝ) ^ (-1 / 2 : ℝ) := by simp
              _ = (r : ℝ) ^ (1 + (-1 / 2 : ℝ)) := (Real.rpow_add hr0 _ _).symm
              _ = (r : ℝ) ^ (1 / 2 : ℝ) := by norm_num
          field_simp [hLr.ne']
          calc
            _ = (⌊M * r⌋₊ : ℝ) ^ (-1 / 2 : ℝ) *
                  ((r : ℝ) * (r : ℝ) ^ (-1 / 2 : ℝ)) := by ring_nf
            _ = _ := by rw [hrpow]; congr 1; rw [mul_comm (r : ℝ) M]; norm_num
    constructor
    · calc
        (1 - δ) * ((r : ℝ) * (H r - H ⌊M * r⌋₊)) =
            (r : ℝ) / L r * ((1 - δ) * L r *
              (∑ k ∈ Finset.Ico r ⌊M * r⌋₊, 1 / (k : ℝ) ^ 2)) := by
            rw [hS]
            field_simp [hLr.ne']
        _ ≤ (r : ℝ) / L r * (∑ k ∈ Finset.Ico r ⌊M * r⌋₊, q k) := by
          exact mul_le_mul_of_nonneg_left hsum_near.1 (by positivity)
        _ ≤ (r : ℝ) * natTail q r / L r := by
          rw [hQsplit]
          have hratio0 : 0 ≤ (r : ℝ) / L r := by positivity
          have hadd : (∑ k ∈ Finset.Ico r ⌊M * r⌋₊, q k) ≤
              (∑ k ∈ Finset.Ico r ⌊M * r⌋₊, q k) + natTail q ⌊M * r⌋₊ :=
            le_add_of_nonneg_right hQnonneg
          have hmul := mul_le_mul_of_nonneg_left hadd hratio0
          convert hmul using 1; ring
    · calc
        (r : ℝ) * natTail q r / L r = (r : ℝ) / L r *
            ((∑ k ∈ Finset.Ico r ⌊M * r⌋₊, q k) + natTail q ⌊M * r⌋₊) := by
          rw [hQsplit]
          ring
        _ ≤ (r : ℝ) / L r *
            ((1 + δ) * L r * (∑ k ∈ Finset.Ico r ⌊M * r⌋₊, 1 / (k : ℝ) ^ 2) +
              natTail q ⌊M * r⌋₊) := by
          exact mul_le_mul_of_nonneg_left (add_le_add hsum_near.2 le_rfl) (by positivity)
        _ ≤ (r : ℝ) / L r *
            ((1 + δ) * L r * (∑ k ∈ Finset.Ico r ⌊M * r⌋₊, 1 / (k : ℝ) ^ 2)) +
              3 * C * ((r : ℝ) ^ (1 / 2 : ℝ) *
                (⌊M * r⌋₊ : ℝ) ^ (-1 / 2 : ℝ)) := by
          rw [mul_add]
          exact add_le_add le_rfl hratioK
        _ = (1 + δ) * ((r : ℝ) * (H r - H ⌊M * r⌋₊)) +
              3 * C * ((r : ℝ) ^ (1 / 2 : ℝ) *
                (⌊M * r⌋₊ : ℝ) ^ (-1 / 2 : ℝ)) := by
          rw [hS]
          field_simp [hLr.ne']
  rw [tendsto_order]
  constructor
  · intro l hl
    by_cases hl0 : l ≤ 0
    · filter_upwards [eventually_ge_atTop 1] with r hr
      have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
      have hposr : 0 < (r : ℝ) * natTail q r / L r :=
        div_pos (mul_pos hr0 (hqtailpos r)) (hpos _ hr0)
      exact hl0.trans_lt hposr
    have hl0' : 0 < l := lt_of_not_ge hl0
    have hA : Tendsto (fun M : ℝ => 1 - 1 / M) atTop (𝓝 1) := by
      have hi : Tendsto (fun M : ℝ => 1 / M) atTop (𝓝 0) := by
        simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hi
    have hev : ∀ᶠ M : ℝ in atTop, l < 1 - 1 / M ∧ 1 < M :=
      (hA.eventually (Ioi_mem_nhds hl)).and (eventually_gt_atTop 1)
    obtain ⟨M, hlM, hM⟩ := hev.exists
    have hA0 : 0 < 1 - 1 / M := by
      have hM0 : 0 < M := zero_lt_one.trans hM
      rw [sub_pos, div_lt_one hM0]
      exact hM
    let δ := (1 - 1 / M - l) / (2 * (1 - 1 / M))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hlt : l < (1 - δ) * (1 - 1 / M) := by
      have heq : (1 - δ) * (1 - 1 / M) = (1 - 1 / M + l) / 2 := by
        dsimp [δ]
        field_simp [hA0.ne']
        ring
      rw [heq]
      linarith
    have hδ1 : 0 < 1 - δ := by
      have hδlt : δ < 1 := by
        dsimp [δ]
        apply (div_lt_one (by positivity)).2
        nlinarith [hl0', hA0]
      linarith
    filter_upwards [hbound δ hδ M hM,
      (tendsto_nat_mul_inv_sq_tail_sub hM).eventually (Ioi_mem_nhds
        (show l / (1 - δ) < 1 - 1 / M by
          exact (div_lt_iff₀ hδ1).2 (by simpa [mul_comm] using hlt)))] with r hr hnear
    have hnear' : l / (1 - δ) < (r : ℝ) * (H r - H ⌊M * r⌋₊) := hnear
    have hchain : (1 - δ) * ((r : ℝ) * (H r - H ⌊M * r⌋₊)) ≤
        (r : ℝ) * natTail q r / L r := hr.1
    exact ((div_lt_iff₀ hδ1).1 hnear').trans_le (by simpa [mul_comm] using hchain)
  · intro u hu
    have hA : Tendsto (fun M : ℝ => 1 - 1 / M) atTop (𝓝 1) := by
      have hi : Tendsto (fun M : ℝ => 1 / M) atTop (𝓝 0) := by
        simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hi
    have hB : Tendsto (fun M : ℝ => 3 * C * M ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
      have hp := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul (3 * C)
      simpa [neg_div] using hp
    have hAB := hA.add hB
    rw [add_zero] at hAB
    have hev : ∀ᶠ M : ℝ in atTop, 1 - 1 / M + 3 * C * M ^ (-1 / 2 : ℝ) < u ∧ 1 < M :=
      (hAB.eventually (Iio_mem_nhds hu)).and (eventually_gt_atTop 1)
    obtain ⟨M, hMu, hM⟩ := hev.exists
    have hA0 : 0 < 1 - 1 / M := by
      have hM0 : 0 < M := zero_lt_one.trans hM
      rw [sub_pos, div_lt_one hM0]
      exact hM
    let δ := (u - (1 - 1 / M + 3 * C * M ^ (-1 / 2 : ℝ))) / (2 * (1 - 1 / M))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hult : (1 + δ) * (1 - 1 / M) + 3 * C * M ^ (-1 / 2 : ℝ) < u := by
      have heq : (1 + δ) * (1 - 1 / M) + 3 * C * M ^ (-1 / 2 : ℝ) =
          (1 - 1 / M + 3 * C * M ^ (-1 / 2 : ℝ) + u) / 2 := by
        dsimp [δ]
        field_simp [hA0.ne']
        ring
      rw [heq]
      linarith
    have hFar : Tendsto (fun r : ℕ => (r : ℝ) ^ (1 / 2 : ℝ) *
        (⌊M * r⌋₊ : ℝ) ^ (-1 / 2 : ℝ)) atTop (𝓝 (M ^ (-1 / 2 : ℝ))) := by
      have hM0 : 0 < M := zero_lt_one.trans hM
      have hKtop : Tendsto (fun r : ℕ => ⌊M * r⌋₊) atTop atTop :=
        tendsto_nat_floor_mul_atTop M hM0
      have hKr : Tendsto (fun r : ℕ => (⌊M * r⌋₊ : ℝ) / r) atTop (𝓝 M) :=
        (tendsto_nat_floor_mul_div_atTop (R := ℝ) hM0.le).comp tendsto_natCast_atTop_atTop
      have hpow := hKr.rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hM0.ne')
      apply hpow.congr'
      filter_upwards [hKtop.eventually_gt_atTop 0, eventually_gt_atTop 0] with r hK hr
      have hK0 : (0 : ℝ) < ⌊M * r⌋₊ := by exact_mod_cast hK
      have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.div_rpow hK0.le hr0.le,
        Real.rpow_neg hK0.le, Real.rpow_neg hr0.le]
      field_simp [hK0.ne', hr0.ne', (Real.rpow_pos_of_pos hK0 _).ne',
        (Real.rpow_pos_of_pos hr0 _).ne']
    have hUpper := (tendsto_nat_mul_inv_sq_tail_sub hM).const_mul (1 + δ) |>.add
      (hFar.const_mul (3 * C))
    have hUpper' : Tendsto (fun r : ℕ =>
        (1 + δ) * ((r : ℝ) * (H r - H ⌊M * r⌋₊)) +
          3 * C * ((r : ℝ) ^ (1 / 2 : ℝ) * (⌊M * r⌋₊ : ℝ) ^ (-1 / 2 : ℝ))) atTop
        (𝓝 ((1 + δ) * (1 - 1 / M) + 3 * C * M ^ (-1 / 2 : ℝ))) := by
      simpa only [Function.comp_apply] using hUpper
    filter_upwards [hbound δ hδ M hM, hUpper'.eventually (Iio_mem_nhds hult)] with r hr hru
    exact hr.2.trans_lt hru


end CriticalCauchyCondensation.Lemma17

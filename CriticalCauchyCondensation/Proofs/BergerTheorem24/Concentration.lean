/-
Portions copyright (c) 2026 Igor Kortchemski, adapted from BGW under Apache 2.0.
-/
module

public import CriticalCauchyCondensation.Defs
import BGW.StableTrees.IndexOne.Concentration
import BGW.Probability.RandomWalk.LatticeConcentration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Tactic.Ring

public section

noncomputable section

open MeasureTheory Filter Set
open BGW.Analysis.RegularVariation BGW.Probability.RandomWalk BGW.StableTrees.IndexOne
open scoped ENNReal Topology ComplexConjugate

namespace CriticalCauchyCondensation.BergerTheorem24

-- The symmetrization, Fourier envelope and Potter calculations below are
-- adapted from BGW's LatticeConcentration and IndexOne.Concentration modules.
private theorem integer_defect_nonneg (k : ℤ) (t : ℝ) :
    0 ≤ 1 - (Complex.exp (t * (k : ℝ) * Complex.I)).re := by
  simpa [Complex.exp_re] using Real.cos_le_one (t * (k : ℝ))

private theorem integrable_integer_defect {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : Measure α) [IsFiniteMeasure ν]
    (f : α → ℤ) (t : ℝ) :
    Integrable (fun a => 1 - (Complex.exp (t * (f a : ℝ) * Complex.I)).re) ν := by
  refine (integrable_const (2 : ℝ)).mono'
    (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ ?_)
  intro a
  rw [Real.norm_eq_abs]
  calc
    |1 - (Complex.exp (t * (f a : ℝ) * Complex.I)).re| ≤
        |(1 : ℝ)| + |(Complex.exp (t * (f a : ℝ) * Complex.I)).re| := abs_sub _ _
    _ ≤ 1 + ‖Complex.exp (t * (f a : ℝ) * Complex.I)‖ := by
      simpa only [abs_one] using add_le_add (le_refl (1 : ℝ))
        (Complex.abs_re_le_norm (Complex.exp (t * (f a : ℝ) * Complex.I)))
    _ = 2 := by norm_num [Complex.norm_exp, Complex.mul_re]

private theorem integerCharacter_sub (a b : ℤ) (t : ℝ) :
    Complex.exp (t * ((a - b : ℤ) : ℝ) * Complex.I) =
      Complex.exp (t * (a : ℝ) * Complex.I) *
        conj (Complex.exp (t * (b : ℝ) * Complex.I)) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  push_cast
  simp [Complex.conj_I]
  ring

private theorem integerCharFun_symmetrization (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (t : ℝ) :
    1 - ‖integerCharFun ν t‖ ^ 2 =
      ∫ p : ℤ × ℤ, 1 - (Complex.exp (t * ((p.1 - p.2 : ℤ) : ℝ) * Complex.I)).re
        ∂ν.prod ν := by
  have hfg : Integrable (fun p : ℤ × ℤ =>
      Complex.exp (t * ((p.1 - p.2 : ℤ) : ℝ) * Complex.I)) (ν.prod ν) := by
    refine (integrable_const (1 : ℝ)).mono'
      (measurable_of_countable _).aestronglyMeasurable ?_
    exact ae_of_all _ (fun p => by simp [Complex.norm_exp, Complex.mul_re])
  have hid : (∫ p : ℤ × ℤ, Complex.exp (t * ((p.1 - p.2 : ℤ) : ℝ) * Complex.I)
      ∂ν.prod ν) = integerCharFun ν t * conj (integerCharFun ν t) := by
    simp_rw [integerCharacter_sub]
    rw [integerCharFun_apply]
    exact (integral_prod_mul (μ := ν) (ν := ν)
      (fun k : ℤ => Complex.exp (t * (k : ℝ) * Complex.I))
      (fun k : ℤ => conj (Complex.exp (t * (k : ℝ) * Complex.I)))).trans
      (by rw [integral_conj])
  change 1 - ‖integerCharFun ν t‖ ^ 2 =
    ∫ p : ℤ × ℤ, 1 - RCLike.re (Complex.exp (t * ((p.1 - p.2 : ℤ) : ℝ) * Complex.I))
      ∂ν.prod ν
  rw [integral_sub (integrable_const _) hfg.re, integral_const, integral_re hfg, hid,
    Complex.mul_conj']
  simp [← Complex.ofReal_pow]

private theorem integer_defect_minus_one_le (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (t : ℝ) :
    ν.real {-1} * (∫ k : ℤ,
      1 - (Complex.exp (t * ((k + 1 : ℤ) : ℝ) * Complex.I)).re ∂ν) ≤
      1 - ‖integerCharFun ν t‖ ^ 2 := by
  have hpair := integrable_integer_defect (ν.prod ν) (fun p : ℤ × ℤ => p.1 - p.2) t
  have hslice (a : ℤ) :
      ν.real {-1} * (1 - (Complex.exp (t * ((a + 1 : ℤ) : ℝ) * Complex.I)).re) ≤
        ∫ b : ℤ, 1 - (Complex.exp (t * ((a - b : ℤ) : ℝ) * Complex.I)).re ∂ν := by
    have hh := setIntegral_le_integral (s := {-1})
      (integrable_integer_defect ν (fun b : ℤ => a - b) t)
      (ae_of_all _ (fun b => integer_defect_nonneg (a - b) t))
    rw [integral_singleton] at hh
    simpa only [sub_neg_eq_add, smul_eq_mul, measureReal_def] using hh
  rw [integerCharFun_symmetrization, integral_prod _ hpair, ← integral_const_mul]
  exact integral_mono
    ((integrable_integer_defect ν (fun k : ℤ => k + 1) t).const_mul (ν.real {-1}))
    hpair.integral_prod_left hslice

private theorem integer_character_re (k : ℤ) (x : ℝ) :
    (Complex.exp ((2 * Real.pi * x) * (k : ℝ) * Complex.I)).re =
      Real.cos (2 * Real.pi * (k : ℝ) * x) := by
  simp [Complex.exp_re]
  ring_nf

private theorem integer_character_quadratic_lower (k : ℤ) (x : ℝ) (hk : 0 ≤ (k : ℝ))
    (hkx : (k : ℝ) * |x| ≤ 1 / 2) :
    8 * (k : ℝ) ^ 2 * x ^ 2 ≤
      1 - (Complex.exp ((2 * Real.pi * x) * (k : ℝ) * Complex.I)).re := by
  have harg : |2 * Real.pi * (k : ℝ) * x| ≤ Real.pi := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (k : ℝ))]
    nlinarith [Real.pi_pos]
  have hh := Real.cos_le_one_sub_mul_cos_sq harg
  have heq : 2 / Real.pi ^ 2 * (2 * Real.pi * (k : ℝ) * x) ^ 2 =
      8 * (k : ℝ) ^ 2 * x ^ 2 := by field_simp; ring
  rw [heq] at hh
  rw [integer_character_re]
  linarith

private theorem intervalIntegral_le_of_cauchy_weight
    (f : ℝ → ℝ) (hf : Continuous f) {A D : ℝ}
    (hA : 0 < A) (hD : 0 ≤ D)
    (hbound : ∀ t : ℝ, |t| ≤ Real.pi →
      f t * (1 + (A * t / (2 * Real.pi)) ^ 2) ≤ D) :
    (2 * Real.pi)⁻¹ * (∫ t in -Real.pi..Real.pi, f t) ≤ D * Real.pi / A := by
  have hg : Continuous (fun t : ℝ => D * (1 + (A * t / (2 * Real.pi)) ^ 2)⁻¹) := by
    have hi : Continuous (fun t : ℝ => 1 + (A * t / (2 * Real.pi)) ^ 2) := by fun_prop
    exact continuous_const.mul (hi.inv₀ (fun t => ne_of_gt (by positivity)))
  have hmono : (∫ t in -Real.pi..Real.pi, f t) ≤
      ∫ t in -Real.pi..Real.pi, D * (1 + (A * t / (2 * Real.pi)) ^ 2)⁻¹ := by
    apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    intro t ht
    have hh := hbound t (abs_le.mpr ht)
    exact (le_div_iff₀ (by positivity : 0 < 1 + (A * t / (2 * Real.pi)) ^ 2)).mpr hh
  have hc : A / (2 * Real.pi) ≠ 0 := div_ne_zero hA.ne' Real.two_pi_pos.ne'
  have hi : (∫ t in -Real.pi..Real.pi, D * (1 + (A * t / (2 * Real.pi)) ^ 2)⁻¹) =
      D * ((2 * Real.pi) * A⁻¹ *
        (Real.arctan (A / 2) - Real.arctan (-(A / 2)))) := by
    rw [intervalIntegral.integral_const_mul]
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun y : ℝ => (1 + y ^ 2)⁻¹) hc (a := -Real.pi) (b := Real.pi)
    rw [integral_inv_one_add_sq] at hsub
    rw [show (fun t : ℝ => (1 + (A * t / (2 * Real.pi)) ^ 2)⁻¹) =
      (fun y : ℝ => (1 + y ^ 2)⁻¹) ∘ (fun t : ℝ => (A / (2 * Real.pi)) * t) by
        funext t
        simp only [Function.comp_apply]
        congr 2
        ring]
    change D * (∫ t in -Real.pi..Real.pi,
      (1 + (A / (2 * Real.pi) * t) ^ 2)⁻¹) = _
    rw [hsub]
    congr 2
    field_simp [hA.ne', Real.two_pi_pos.ne']
    congr 1 <;> field_simp [Real.pi_ne_zero]
  calc
    (2 * Real.pi)⁻¹ * (∫ t in -Real.pi..Real.pi, f t) ≤
        (2 * Real.pi)⁻¹ * (∫ t in -Real.pi..Real.pi,
          D * (1 + (A * t / (2 * Real.pi)) ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (2 * Real.pi)⁻¹ * (D * ((2 * Real.pi) * A⁻¹ *
        (Real.arctan (A / 2) - Real.arctan (-(A / 2))))) := by rw [hi]
    _ ≤ (2 * Real.pi)⁻¹ * (D * ((2 * Real.pi) * A⁻¹ * Real.pi)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
      apply mul_le_mul_of_nonneg_left _ hD
      apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (2 * Real.pi) * A⁻¹)
      linarith [Real.arctan_lt_pi_div_two (A / 2),
        Real.neg_pi_div_two_lt_arctan (-(A / 2))]
    _ = D * Real.pi / A := by field_simp [hA.ne', Real.two_pi_pos.ne']

/-- Powers of a nonnegative modulus are controlled by an exponential of its square defect,
including the cases `r = 0`, `j = 0`, and `r = 1`. -/
private theorem pow_le_exp_sq_defect {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    r ^ j ≤ Real.exp (-((j : ℝ) / 2) * (1 - r ^ 2)) := by
  by_cases hzero : r = 0
  · subst r
    cases j with
    | zero => simp
    | succ j => simpa using (Real.exp_pos (-(((j + 1 : ℕ) : ℝ) / 2))).le
  have hr0 : 0 < r := lt_of_le_of_ne hr (Ne.symm hzero)
  have hh := Real.log_le_sub_one_of_pos (sq_pos_of_pos hr0)
  rw [Real.log_pow] at hh
  have hlog : Real.log r ≤ -(1 - r ^ 2) / 2 := by norm_num at hh; linarith
  calc
    r ^ j = Real.exp ((j : ℝ) * Real.log r) := by rw [Real.exp_nat_mul, Real.exp_log hr0]
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg j)
      nlinarith)

/-- A nonnegative exponential controls each polynomial with the corresponding factorial
constant, including `s = 0` and `q = 0`. -/
private theorem pow_mul_exp_neg_le_factorial {s : ℝ} (hs : 0 ≤ s) (q : ℕ) :
    s ^ q * Real.exp (-s) ≤ (q.factorial : ℝ) := by
  have hh := mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp s hs q)
    (Real.exp_pos (-s)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hh
  have hfac : 0 < (q.factorial : ℝ) := by positivity
  have heq : s ^ q / (q.factorial : ℝ) * Real.exp (-s) =
      (s ^ q * Real.exp (-s)) / (q.factorial : ℝ) := by ring
  rw [heq] at hh
  exact (div_le_iff₀ hfac).mp hh |>.trans_eq (one_mul _)

/-- Square-root exponential decay gives a uniform Cauchy envelope at scale `n*l²`. -/
private theorem cauchy_weight_of_sqrt_decay {n l κ x b : ℝ}
    (hn : 0 ≤ n) (hl : 0 ≤ l) (hκ : 0 < κ)
    (hb : b ≤ Real.exp (-κ * l * Real.sqrt (n * |x|))) :
    b * (1 + (n * l ^ 2 * x) ^ 2) ≤ 1 + 24 / κ ^ 4 := by
  let s := κ * l * Real.sqrt (n * |x|)
  have hs : 0 ≤ s := by positivity
  have hs4 : s ^ 4 = κ ^ 4 * (n * l ^ 2 * x) ^ 2 := by
    calc
      _ = κ ^ 4 * l ^ 4 * ((Real.sqrt (n * |x|)) ^ 2) ^ 2 := by dsimp [s]; ring
      _ = _ := by rw [Real.sq_sqrt (by positivity), mul_pow, sq_abs]; ring
  have hpoly := pow_mul_exp_neg_le_factorial hs 4
  norm_num at hpoly
  have hscaled : (n * l ^ 2 * x) ^ 2 * Real.exp (-s) ≤ 24 / κ ^ 4 := by
    calc
      _ = (s ^ 4 * Real.exp (-s)) / κ ^ 4 := by rw [hs4]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hpoly (by positivity)
  have hexp : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hb' : b ≤ Real.exp (-s) := by simpa [s, neg_mul] using hb
  have hh := mul_le_mul_of_nonneg_right hb' (show 0 ≤ 1 + (n * l ^ 2 * x) ^ 2 by positivity)
  nlinarith

private theorem berger_middle_decay {L : ℝ → ℝ}
    (hpos : ∀ x : ℝ, 0 < x → 0 < L x) {c C N A : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hA : 0 < A)
    (hpot : ∀ u v : ℝ, N ≤ u → u ≤ v → L v / L u ≤ C * (v / u) ^ (1 / 2 : ℝ))
    {n j : ℕ} (hn : 0 < n) (hnj : n ≤ 3 * j) (hscale : A / 2 ≤ (n : ℝ) * L A)
    {x r : ℝ} (hr : 0 ≤ r) (hx : 0 < |x|) (hxa : 1 / A ≤ |x|)
    (hxN : N ≤ 1 / |x|) (hdef : c * |x| * L (1 / |x|) ≤ 1 - r ^ 2) :
    r ^ j ≤ Real.exp (-(c / (12 * C)) * Real.sqrt (A * |x|)) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hua : 1 / |x| ≤ A := (div_le_iff₀ hx).mpr
    (by have := (div_le_iff₀ hA).mp hxa; nlinarith)
  have hLu : 0 < L (1 / |x|) := hpos _ (by positivity)
  have hLA : 0 < L A := hpos _ hA
  have hdef0 : 0 ≤ 1 - r ^ 2 :=
    (by positivity : 0 ≤ c * |x| * L (1 / |x|)).trans hdef
  have hp := hpot (1 / |x|) A hxN hua
  have hdiv : A / (1 / |x|) = A * |x| := by simp [div_eq_mul_inv]
  rw [hdiv, ← Real.sqrt_eq_rpow] at hp
  have hcomp : L A ≤ C * Real.sqrt (A * |x|) * L (1 / |x|) :=
    (div_le_iff₀ hLu).mp hp
  have hs : (Real.sqrt (A * |x|)) ^ 2 = A * |x| := Real.sq_sqrt (by positivity)
  have he : c / (12 * C) * Real.sqrt (A * |x|) ≤
      (j : ℝ) / 2 * (1 - r ^ 2) := by
    calc
      _ = A / 2 * (c / (6 * C * A) * Real.sqrt (A * |x|)) := by
        field_simp
        ring
      _ ≤ ((n : ℝ) * L A) * (c / (6 * C * A) * Real.sqrt (A * |x|)) :=
        mul_le_mul_of_nonneg_right hscale (by positivity)
      _ = c / (6 * C) * ((n : ℝ) / A) * Real.sqrt (A * |x|) * L A := by
        field_simp
      _ ≤ c / (6 * C) * ((n : ℝ) / A) * Real.sqrt (A * |x|) *
          (C * Real.sqrt (A * |x|) * L (1 / |x|)) :=
        mul_le_mul_of_nonneg_left hcomp (by positivity)
      _ = (n : ℝ) / 6 * (c * |x| * L (1 / |x|)) := by
        calc
          _ = c / (6 * C) * ((n : ℝ) / A) * C * L (1 / |x|) *
              (Real.sqrt (A * |x|)) ^ 2 := by ring
          _ = _ := by rw [hs]; field_simp
      _ ≤ (n : ℝ) / 6 * (1 - r ^ 2) :=
        mul_le_mul_of_nonneg_left hdef (by positivity)
      _ ≤ (j : ℝ) / 2 * (1 - r ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ hdef0
        have hh : (n : ℝ) ≤ 3 * (j : ℝ) := by exact_mod_cast hnj
        linarith
  exact (pow_le_exp_sq_defect hr j).trans (Real.exp_le_exp.mpr (by linarith))


variable {ν : Measure ℤ} [IsProbabilityMeasure ν]

private def tail (ν : Measure ℤ) (x : ℝ) : ℝ := ν.real {z : ℤ | x < (z : ℝ)}

local notation "T" => tail ν

set_option maxHeartbeats 600000 in
/-- A fixed annulus contributes a positive fraction of the index-one tail
to the small-frequency characteristic-function defect. -/
private theorem defect_from_tail (hν : IsIndexOneStepLaw ν) (hminus : 0 < ν.real {-1}) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ x : ℝ, 0 < |x| → |x| ≤ δ →
      c * |x| * ((1 / |x|) * T (1 / |x|)) ≤
        1 - ‖integerCharFun ν (2 * Real.pi * x)‖ ^ 2 := by
  have hlim := hν.tail 2 (by norm_num)
  norm_num [Real.rpow_neg_one] at hlim
  obtain ⟨R, hR⟩ := eventually_atTop.1
    (hlim.eventually (Iio_mem_nhds (show (1 / 2 : ℝ) < 3 / 4 by norm_num)))
  let M := max R 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨ν.real {-1} / 32, 1 / (8 * M), by positivity, by positivity, ?_, ?_⟩
  · apply (div_le_iff₀ (by positivity)).2
    have h := le_max_right R (1 : ℝ)
    change 1 ≤ M at h
    linarith
  intro x hx hxδ
  let u := 1 / (8 * |x|)
  have huM : M ≤ u := by
    apply (le_div_iff₀ (by positivity)).2
    have hh := (le_div_iff₀ (by positivity : 0 < 8 * M)).1 hxδ
    nlinarith
  have hu1 : 1 ≤ u := (le_max_right _ _).trans huM
  have hu : 0 < u := zero_lt_one.trans_le hu1
  have hux : u * |x| = 1 / 8 := by dsimp [u]; field_simp
  have htail := (div_lt_iff₀ (hν.tail_pos u)).1 (hR u ((le_max_left _ _).trans huM))
  change T (2 * u) < 3 / 4 * T u at htail
  let S : Set ℤ := {z | u < (z : ℝ) ∧ (z : ℝ) ≤ 2 * u}
  have hsplit : T u = ν.real S + T (2 * u) := by
    change ν.real _ = ν.real S + ν.real {z : ℤ | 2 * u < (z : ℝ)}
    have hd : Disjoint S {z : ℤ | 2 * u < (z : ℝ)} :=
      Set.disjoint_left.2 fun z hz hw => not_lt_of_ge hz.2 hw
    rw [← measureReal_union (μ := ν) hd MeasurableSet.of_discrete]
    congr 1
    ext z
    change u < (z : ℝ) ↔ (u < (z : ℝ) ∧ (z : ℝ) ≤ 2 * u) ∨ 2 * u < (z : ℝ)
    constructor
    · intro hz
      by_cases hw : (z : ℝ) ≤ 2 * u
      · exact Or.inl ⟨hz, hw⟩
      · exact Or.inr (lt_of_not_ge hw)
    · rintro (hz | hz)
      · exact hz.1
      · linarith
  have hu' : u ≤ 1 / |x| := by
    apply (le_div_iff₀ hx).2
    rw [hux]
    norm_num
  have hmass : T (1 / |x|) / 4 ≤ ν.real S := by
    have hmono : T (1 / |x|) ≤ T u :=
      measureReal_mono (fun _ hz => lt_of_le_of_lt hu' hz) (measure_ne_top ν _)
    linarith only [hmono, hsplit, htail]
  let f := fun k : ℤ =>
    1 - (Complex.exp ((2 * Real.pi * x) * ((k + 1 : ℤ) : ℝ) * Complex.I)).re
  have hint : Integrable f ν := by
    simpa only [f, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      integrable_integer_defect ν (fun k : ℤ => k + 1) (2 * Real.pi * x)
  have hfun : ∀ k ∈ S, (1 / 8 : ℝ) ≤ f k := by
    intro k hk
    have hk' : u < (k : ℝ) ∧ (k : ℝ) ≤ 2 * u := hk
    have hkl : u ≤ ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
    have hku : ((k + 1 : ℤ) : ℝ) ≤ 3 * u := by push_cast; linarith
    have hk0 := hu.le.trans hkl
    have hlow := mul_le_mul_of_nonneg_right hkl hx.le
    have hhigh := mul_le_mul_of_nonneg_right hku hx.le
    rw [hux] at hlow
    have heq : 3 * u * |x| = 3 / 8 := by linarith only [hux]
    rw [heq] at hhigh
    have hb := integer_character_quadratic_lower (k + 1) x hk0 (by linarith)
    rw [← sq_abs x, mul_assoc, ← mul_pow] at hb
    exact (by nlinarith [sq_nonneg (((k + 1 : ℤ) : ℝ) * |x| - 1 / 8)] :
      (1 / 8 : ℝ) ≤ 8 * (((k + 1 : ℤ) : ℝ) * |x|) ^ 2).trans hb
  have hI : ν.real S * (1 / 8) ≤ ∫ k, f k ∂ν := by
    calc
      _ = ∫ _ in S, (1 / 8 : ℝ) ∂ν := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ k in S, f k ∂ν :=
        setIntegral_mono_on (integrable_const _) hint.integrableOn
          MeasurableSet.of_discrete hfun
      _ ≤ _ := setIntegral_le_integral hint
        (ae_of_all _ (fun k => by
          change 0 ≤ f k
          simpa only [f, Complex.ofReal_mul, Complex.ofReal_ofNat] using
            integer_defect_nonneg (k + 1) (2 * Real.pi * x)))
  have hid : ν.real {-1} / 32 * |x| * (1 / |x| * T (1 / |x|)) =
      ν.real {-1} * (T (1 / |x|) / 32) := by field_simp
  rw [hid]
  have hle : T (1 / |x|) / 32 ≤ ∫ k, f k ∂ν := by linarith
  exact (mul_le_mul_of_nonneg_left hle hminus.le).trans (by
    simpa only [f, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      integer_defect_minus_one_le ν (2 * Real.pi * x))

private theorem char_defect_sub (t u : ℝ) :
    1 - ‖integerCharFun ν (t - u)‖ ^ 2 ≤
      2 * (1 - ‖integerCharFun ν t‖ ^ 2) + 2 * (1 - ‖integerCharFun ν u‖ ^ 2) := by
  let d := fun v : ℝ => fun p : ℤ × ℤ =>
    1 - (Complex.exp (v * ((p.1 - p.2 : ℤ) : ℝ) * Complex.I)).re
  have hd v : Integrable (d v) (ν.prod ν) :=
    integrable_integer_defect _ _ _
  rw [integerCharFun_symmetrization, integerCharFun_symmetrization, integerCharFun_symmetrization]
  change ∫ p, d (t - u) p ∂ν.prod ν ≤
    2 * (∫ p, d t p ∂ν.prod ν) + 2 * (∫ p, d u p ∂ν.prod ν)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hd t).const_mul _) ((hd u).const_mul _)]
  apply integral_mono (hd _) (((hd t).const_mul _).add ((hd u).const_mul _))
  intro p
  let E := fun v : ℝ => Complex.exp (v * ((p.1 - p.2 : ℤ) : ℝ) * Complex.I)
  have he v : ‖E v‖ = 1 := by simp [E, Complex.norm_exp, Complex.mul_re]
  have hsub : (E (t - u) - 1) * E u = E t - E u := by
    rw [sub_mul, one_mul]
    congr 1
    dsimp [E]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hn : ‖E (t - u) - 1‖ = ‖E t - E u‖ := by
    rw [← hsub, norm_mul, he, mul_one]
  have hsq v : ‖E v - 1‖ ^ 2 = 2 * d v p := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq, he]
    simp [d, E]
    ring
  have htri := norm_sub_le (E t - 1) (E u - 1)
  rw [sub_sub_sub_cancel_right, ← hn] at htri
  have hpow := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hpow' : ‖E (t - u) - 1‖ ^ 2 ≤
      2 * ‖E t - 1‖ ^ 2 + 2 * ‖E u - 1‖ ^ 2 := by
    nlinarith only [hpow, sq_nonneg (‖E t - 1‖ - ‖E u - 1‖)]
  rw [hsq, hsq, hsq] at hpow'
  dsimp only [Pi.add_apply, Pi.mul_apply, Pi.ofNat_apply]
  linarith only [hpow']

private theorem cauchy_envelope_on_interval (f : ℝ → ℝ) (hf : Continuous f)
    {A D u l r : ℝ} (hA : 0 < A) (hD : 0 ≤ D)
    (hl : -Real.pi ≤ l - u) (hlr : l ≤ r) (hr : r - u ≤ Real.pi)
    (hb : ∀ t ∈ Icc l r, f t * (1 + (A * (t - u) / (2 * Real.pi)) ^ 2) ≤ D) :
    (2 * Real.pi)⁻¹ * (∫ t in l..r, f t) ≤ D * Real.pi / A := by
  let g := fun t : ℝ => D / (1 + (A * t / (2 * Real.pi)) ^ 2)
  have hg : Continuous g := continuous_const.div (by fun_prop) (fun _ => by positivity)
  have hmono : (∫ t in l..r, f t) ≤ ∫ t in l..r, g (t - u) := by
    apply intervalIntegral.integral_mono_on hlr (hf.intervalIntegrable _ _)
      ((hg.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
    intro t ht
    exact (le_div_iff₀ (by positivity)).2 (hb t ht)
  rw [intervalIntegral.integral_comp_sub_right] at hmono
  have hle := intervalIntegral.integral_mono_interval (μ := volume) hl (sub_le_sub_right hlr u) hr
    (ae_of_all _ (fun t => show 0 ≤ g t by dsimp [g]; positivity)) (hg.intervalIntegrable _ _)
  apply (mul_le_mul_of_nonneg_left (hmono.trans hle) (by positivity)).trans
  apply intervalIntegral_le_of_cauchy_weight g hg hA hD
  intro t _
  dsimp [g]
  exact (div_mul_cancel₀ _ (by positivity)).le

set_option maxHeartbeats 1000000 in
/-- Uniform concentration for every integer lattice span, using only the step tail. -/
theorem concentration (hν : IsIndexOneStepLaw ν) (hminus : 0 < ν.real {-1})
    {a : ℕ → ℝ} (ha : IsNorming ν a) :
    ∃ B > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ j : ℕ, n ≤ 3 * j → ∀ z : ℤ,
      intWalkProb ν j z ≤ B / a n := by
  obtain ⟨c, δ, hc, hδ, hδπ, hdef⟩ := defect_from_tail hν hminus
  obtain ⟨C, R, hC, hR, hpot⟩ := hν.scaledTail_potter_bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  let L := fun x : ℝ => x * T x
  have hL : ∀ x : ℝ, 0 < x → 0 < L x := fun x hx => mul_pos hx (hν.tail_pos x)
  let η := min δ (1 / R)
  have hη : 0 < η := lt_min hδ (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_ge (1 / η)
  have hm0 : 0 < (m : ℝ) := (div_pos one_pos hη).trans_le hm
  have hm1 : 1 / (m : ℝ) ≤ η := by
    have hh := (div_le_iff₀ hη).1 hm
    exact (div_le_iff₀ hm0).2 (by simpa only [mul_comm] using hh)
  have htail := hν.tendsto_rescaled_strictTail ha one_pos
  norm_num at htail
  obtain ⟨N, hN⟩ := eventually_atTop.1 (show ∀ᶠ n in atTop,
      0 < a n ∧ 0 < n ∧ (1 / 2 : ℝ) ≤ (n : ℝ) * T (a n) by
    filter_upwards [(hν.tendsto_scale_atTop ha).eventually_gt_atTop 0,
      eventually_gt_atTop (0 : ℕ),
      htail.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))] with n han hn ht
    exact ⟨han, hn, ht.le⟩)
  let κ := (c / 4) / (12 * C)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  let D := 2 + 24 / κ ^ 4
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨m * (D * Real.pi), by positivity, N, ?_⟩
  intro n hn j hj z
  obtain ⟨han, hn0, hscale⟩ := hN n hn
  have hs : a n / 2 ≤ (n : ℝ) * L (a n) := by
    dsimp only [L]
    nlinarith only [mul_le_mul_of_nonneg_left hscale han.le]
  let q := fun k : ℕ => -Real.pi + 2 * Real.pi * (k : ℝ) / m
  have hq0 : q 0 = -Real.pi := by simp [q]
  have hqm : q m = Real.pi := by dsimp [q]; field_simp; ring
  have hq (k : ℕ) : q (k + 1) - q k = 2 * Real.pi / m := by
    dsimp [q]
    push_cast
    ring
  let f := fun t : ℝ => ‖integerCharFun ν t‖ ^ j
  have hchar : Continuous (integerCharFun ν) := continuous_charFun
  have hf : Continuous f := hchar.norm.pow j
  have hb (k : ℕ) :
      (2 * Real.pi)⁻¹ * (∫ t in q k..q (k + 1), f t) ≤ D * Real.pi / a n := by
    have hqle : q k ≤ q (k + 1) := by
      have hh := div_pos Real.two_pi_pos hm0
      linarith only [hq k, hh]
    -- Shift the envelope to a point where the modulus is largest on this interval.
    obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hqle)
      (continuous_const.sub (hchar.norm.pow 2)).continuousOn
    have hu' : q k ≤ u ∧ u ≤ q (k + 1) := hu
    have hdlen : 2 * Real.pi / m ≤ Real.pi := by
      have hh := mul_le_mul_of_nonneg_left
        (hm1.trans ((min_le_left δ (1 / R)).trans hδπ)) Real.two_pi_pos.le
      linarith only [hh, show 2 * Real.pi * (1 / (m : ℝ)) = 2 * Real.pi / m by ring]
    apply cauchy_envelope_on_interval f hf (u := u) han hD.le
      (by linarith only [hq k, hu'.2, hdlen]) hqle (by linarith only [hq k, hu'.1, hdlen])
    intro t ht
    have ht' : q k ≤ t ∧ t ≤ q (k + 1) := ht
    let x := (t - u) / (2 * Real.pi)
    have htx : 2 * Real.pi * x = t - u := by dsimp [x]; field_simp
    have hxη : |x| ≤ η := by
      apply (abs_le.2)
      dsimp [x]
      constructor
      · apply (le_div_iff₀ Real.two_pi_pos).2
        have hh := mul_le_mul_of_nonneg_right hm1 Real.two_pi_pos.le
        linarith only [hh, hq k, ht'.1, hu'.2,
          show (1 / (m : ℝ)) * (2 * Real.pi) = 2 * Real.pi / m by ring]
      · apply (div_le_iff₀ Real.two_pi_pos).2
        have hh := mul_le_mul_of_nonneg_right hm1 Real.two_pi_pos.le
        linarith only [hh, hq k, ht'.2, hu'.1,
          show (1 / (m : ℝ)) * (2 * Real.pi) = 2 * Real.pi / m by ring]
    change f t * (1 + (a n * (t - u) / (2 * Real.pi)) ^ 2) ≤ D
    rw [show a n * (t - u) / (2 * Real.pi) = a n * x by dsimp [x]; ring]
    by_cases hnear : |x| ≤ 1 / a n
    · have hnx : |a n * x| ≤ 1 := by
        rw [abs_mul, abs_of_pos han]
        have hh := (le_div_iff₀ han).1 hnear
        linarith
      have hsq := (sq_le_one_iff_abs_le_one _).2 hnx
      have hnorm : ‖integerCharFun ν t‖ ≤ 1 := by
        simpa only [integerCharFun] using
          (norm_charFun_le_one (μ := ν.map (fun k : ℤ => (k : ℝ))) t)
      have hp : f t ≤ 1 := pow_le_one₀ (norm_nonneg _) hnorm
      change f t * (1 + (a n * x) ^ 2) ≤ D
      dsimp only [D]
      nlinarith only [hsq, mul_le_mul_of_nonneg_right hp (by positivity :
        0 ≤ 1 + (a n * x) ^ 2), show 0 ≤ 24 / κ ^ 4 by positivity]
    · have hx : 0 < |x| := (div_pos one_pos han).trans (lt_of_not_ge hnear)
      have hxR : R ≤ 1 / |x| := by
        have hh := (le_div_iff₀ hR).1 (hxη.trans (min_le_right δ (1 / R)))
        exact (le_div_iff₀ hx).2 (by linarith)
      have hsmall := hdef x hx (hxη.trans (min_le_left δ (1 / R)))
      rw [htx] at hsmall
      have hmin' : 1 - ‖integerCharFun ν u‖ ^ 2 ≤ 1 - ‖integerCharFun ν t‖ ^ 2 :=
        hmin ht
      -- The defect at the difference is at most four times the defect at t.
      have hdiff := char_defect_sub (ν := ν) t u
      have hd : (c / 4) * |x| * L (1 / |x|) ≤ 1 - ‖integerCharFun ν t‖ ^ 2 := by
        change c * |x| * L (1 / |x|) ≤ 1 - ‖integerCharFun ν (t - u)‖ ^ 2 at hsmall
        linarith only [hsmall, hmin', hdiff]
      have hdec := berger_middle_decay hL (div_pos hc (by norm_num)) hC han
        (fun v w hv hvw => (hpot v w hv hvw).2) hn0 hj hs (norm_nonneg _) hx
        (le_of_not_ge hnear) hxR hd
      have H := cauchy_weight_of_sqrt_decay (n := a n) (l := 1) (κ := κ)
        (x := x) (b := f t) han.le zero_le_one hκ (by simpa [f, κ] using hdec)
      simp only [one_pow, mul_one] at H
      exact H.trans (by dsimp only [D]; linarith)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals_Ico (μ := volume) (f := f) (a := q)
    (Nat.zero_le m) (fun k _ => hf.intervalIntegrable (q k) (q (k + 1)))
  rw [hq0, hqm, Nat.Ico_zero_eq_range] at hsum
  refine (intWalk_atom_le_integral_norm_integerCharFun ν j z).trans ?_
  change (2 * Real.pi)⁻¹ * (∫ t in -Real.pi..Real.pi, f t) ≤ _
  rw [← hsum, Finset.mul_sum]
  calc
    _ ≤ ∑ _k ∈ Finset.range m, D * Real.pi / a n := Finset.sum_le_sum (fun k _ => hb k)
    _ = _ := by simp [mul_div_assoc]

end CriticalCauchyCondensation.BergerTheorem24

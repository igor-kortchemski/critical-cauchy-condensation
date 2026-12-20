module

public import CriticalCauchyCondensation.Defs
import all BGW.StableTrees.IndexOne.Tail

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccNormingListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccNormingGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccNormingMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}

variable [IsProbabilityMeasure ν]

namespace CauchyJumps

private theorem centered_indexOne :
    ∃ Q : Measure ℤ, IsProbabilityMeasure Q ∧ IsIndexOneStepLaw Q ∧
      (∫ z, (z : ℝ) ∂Q) = 0 := by
  let R := stepLaw indexOneWitness
  let m := ∫ z : ℤ, (z : ℝ) ∂R
  let p : ℝ := (1 + |m|)⁻¹
  let q : ℝ := (1 - p + p * m) / 2
  let s : ℝ := (1 - p - p * m) / 2
  have hp : 0 < p := by dsimp [p]; positivity
  have hp₁ : p * (1 + |m|) = 1 := inv_mul_cancel₀ (by positivity)
  have he : p * |m| = 1 - p := by linarith [mul_add p 1 |m|]
  have hq : 0 ≤ q := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le m) hp.le
    dsimp [q]
    linarith
  have hs : 0 ≤ s := by
    have := mul_le_mul_of_nonneg_left (le_abs_self m) hp.le
    dsimp [s]
    linarith
  let A : Measure ℤ := ENNReal.ofReal p • R
  let B : Measure ℤ := ENNReal.ofReal q • Measure.dirac (-1)
  let C : Measure ℤ := ENNReal.ofReal s • Measure.dirac 1
  let Q := A + B + C
  have hR : IsIndexOneStepLaw R := indexOneWitness_isIndexOneStepLaw
  have hprob : IsProbabilityMeasure Q := ⟨by
    simp only [Q, A, B, C, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hp.le hq, ← ENNReal.ofReal_add (add_nonneg hp.le hq) hs]
    rw [show p + q + s = 1 by dsimp [q, s]; ring, ENNReal.ofReal_one]⟩
  let _ : IsProbabilityMeasure Q := hprob
  have hA := hR.integrable.smul_measure (c := ENNReal.ofReal p) ENNReal.ofReal_ne_top
  have hB : Integrable (fun z : ℤ => (z : ℝ)) B :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hC : Integrable (fun z : ℤ => (z : ℝ)) C :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨Q, hprob, ⟨?_, (hA.add_measure hB).add_measure hC, ?_⟩, ?_⟩
  · have hm : MeasurableSet {z : ℤ | z < -1} := (Set.to_countable _).measurableSet
    simp [Q, A, B, C, hR.skipFree, Measure.dirac_apply' _ hm]
  · have ht (x : ℝ) (hx : 1 < x) :
        Q.real {z : ℤ | x < (z : ℝ)} = p * R.real {z : ℤ | x < (z : ℝ)} := by
      have hm : MeasurableSet {z : ℤ | x < (z : ℝ)} := (Set.to_countable _).measurableSet
      have hn : ¬ x < -1 := by linarith
      simp [Q, A, B, C, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le,
        Measure.dirac_apply' _ hm, hn, hx.not_gt]
    intro c hc
    apply (hR.tail c hc).congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (tendsto_id.const_mul_atTop hc).eventually_gt_atTop (1 : ℝ)] with x hx hcx
    rw [ht x hx, ht (c * x) hcx, mul_div_mul_left _ _ hp.ne']
  · change (∫ z : ℤ, (z : ℝ) ∂(A + B + C)) = 0
    rw [integral_add_measure (hA.add_measure hB) hC, integral_add_measure hA hB]
    simp only [B, C, integral_smul_measure, ENNReal.toReal_ofReal hp.le,
      ENNReal.toReal_ofReal hq, ENNReal.toReal_ofReal hs, smul_eq_mul,
      integral_dirac,
      Int.cast_neg, Int.cast_one]
    change p * m + q * -1 + s * 1 = 0
    dsimp [q, s]
    ring

theorem exists_indexOne_norming :
    ∃ (Q : Measure ℤ) (_ : IsProbabilityMeasure Q) (L : ℝ → ℝ) (a : ℕ → ℝ),
      HX Q L ∧ IsNorming Q a := by
  obtain ⟨Q, hQ, hstep, hcenter⟩ := centered_indexOne
  let _ : IsProbabilityMeasure Q := hQ
  let L (x : ℝ) := x * rightTail Q x
  have hp (x : ℝ) (hx : 0 < x) :
      0 < rightTail Q x := hstep.nonstrict_tail_pos x
  refine ⟨Q, hQ, L, canonicalA Q, ⟨hstep.skipFree, hstep.integrable, hcenter, ?_, ?_⟩,
    tendsto_mul_tail_tailQuantile Q hstep⟩
  · exact ⟨fun x hx => mul_pos hx (hp x hx), measurable_id.mul (measurable_rightTail Q),
      scaledNonstrictTail_slowlyVarying hstep⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [L]
    field_simp [(hp x hx).ne', hx.ne']

end CauchyJumps
end CriticalCauchyCondensation

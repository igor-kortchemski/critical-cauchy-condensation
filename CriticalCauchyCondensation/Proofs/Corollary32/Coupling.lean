module

public import CriticalCauchyCondensation.Proofs.Theorem30
public import BGW.Probability.SkorokhodRepresentationReal

import all BGW.Looptrees.TailTreeMaximumAux4

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccCorollary32CouplingListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccCorollary32CouplingGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccCorollary32CouplingMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation
namespace Corollary32

variable {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

abbrev Cor32CouplingSpace := Increments × ℝ × Increments

def cor32CouplingMeasure (ν : Measure ℤ) : Measure Cor32CouplingSpace :=
  (walkLaw ν).prod (BGW.Probability.RealCoupling.unitProbability.prod (walkLaw ν))

/-- A strict largest increment is the first maximal out-degree vertex. Adapted from
`TailTreeMaximumAux4`. -/
private theorem maximalVertices_of_strict_step_cor32 {t : PlaneTree} {ω : ℕ → ℤ} {k : ℕ}
    (hcode : (List.range t.size).map ω = t.increments) (hk : k < t.size)
    (hmax : ∀ i < t.size, i ≠ k → ω i < ω k) :
    ∃ u : List ℕ, t.vertices[k]? = some u ∧
      t.maximalVertices = {u} ∧ t.maxDegreeVertex = u ∧ (t.maxDegree : ℤ) = ω k + 1 := by
  classical
  have increment_at_vertex {i : ℕ} {u : List ℕ}
      (hi : t.vertices[i]? = some u) : ω i = (t.degreeAt u : ℤ) - 1 := by
    have hil : i < t.size := by simpa using (List.getElem?_eq_some_iff.mp hi).1
    have hstep := congrArg (fun l : List ℤ => l[i]?) hcode
    rw [PlaneTree.increments, ← t.map_degreeAt_vertices] at hstep
    have hu := (List.getElem?_eq_some_iff.mp hi).2
    simpa [List.getElem?_map, List.getElem?_range, hil, hu] using hstep
  have hkl : k < t.vertices.length := by simpa using hk
  let u := t.vertices[k]
  have hu : t.vertices[k]? = some u := List.getElem?_eq_getElem hkl
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp
    ((t.mem_vertices_iff _).mpr t.maxDegreeVertex_isVertex)
  have hil : i < t.size := by simpa using (List.getElem?_eq_some_iff.mp hi).1
  have heq : i = k := by
    by_contra hik
    have hlt := hmax i hil hik
    rw [increment_at_vertex hi, increment_at_vertex hu,
      t.degreeAt_maxDegreeVertex] at hlt
    have hle := t.degreeAt_le_maxDegree
      ((t.mem_vertices_iff _).mp (List.mem_of_getElem? hu))
    omega
  subst i
  have hv : t.maxDegreeVertex = u := Option.some.inj (hi.symm.trans hu)
  refine ⟨u, hu, ?_, hv, ?_⟩
  · ext v
    constructor
    · intro hv'
      obtain ⟨hmem, hdeg⟩ := Finset.mem_filter.mp hv'
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (List.mem_toFinset.mp hmem)
      have hil : i < t.size := by simpa using (List.getElem?_eq_some_iff.mp hi).1
      have hik : i = k := by
        by_contra hne
        have hlt := hmax i hil hne
        rw [increment_at_vertex hi, increment_at_vertex hu,
          hdeg, ← hv, t.degreeAt_maxDegreeVertex] at hlt
        exact (lt_irrefl _ hlt)
      subst i
      exact Finset.mem_singleton.mpr (Option.some.inj (hi.symm.trans hu))
    · intro h
      rw [Finset.mem_singleton.mp h, ← hv]
      exact t.maxDegreeVertex_mem
  · rw [increment_at_vertex hu, ← hv, t.degreeAt_maxDegreeVertex]
    omega

def cor32ReversePrefix (j : ℕ) (ω : ℕ → ℤ) (i : ℕ) : ℤ :=
  ω (if i < j then j - 1 - i else i)

private def cor32ShiftPrefix (j : ℕ) (ω : ℕ → ℤ) (i : ℕ) : ℤ :=
  ω (j + i)

private theorem walkPath_cor32ShiftPrefix (ω : ℕ → ℤ) (j k : ℕ) :
    walkPath (cor32ShiftPrefix j ω) k = walkPath ω (j + k) - walkPath ω j := by
  simp [walkPath, cor32ShiftPrefix, Finset.sum_range_add]

private theorem walkPath_cor32ReversePrefix (ω : ℕ → ℤ) {j k : ℕ} (hk : k ≤ j) :
    walkPath (cor32ReversePrefix j ω) k = walkPath ω j - walkPath ω (j - k) := by
  have hj : j - k + k = j := Nat.sub_add_cancel hk
  have hs : walkPath ω j = walkPath ω (j - k) + walkPath (cor32ShiftPrefix (j - k) ω) k := by
    rw [walkPath_cor32ShiftPrefix, hj, add_sub_cancel]
  rw [hs, add_sub_cancel_left]
  unfold walkPath
  rw [← Finset.sum_range_reflect (fun i => cor32ShiftPrefix (j - k) ω i)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  simp only [cor32ReversePrefix, cor32ShiftPrefix, ite_eq_left (show i < j by omega)]
  congr 1
  omega

private def cor32LastMaximumEvent (n j : ℕ) : Set (ℕ → ℤ) :=
  {ω | (∀ k ≤ j, walkPath ω k ≤ walkPath ω j) ∧
    ∀ k ≤ n, j < k → walkPath ω k < walkPath ω j}

private def cor32EntranceEvent (j : ℕ) : Set (ℕ → ℤ) :=
  {ω | ∀ k < j + 1, 0 ≤ walkPath ω k}

private def cor32NegativeEvent (k : ℕ) : Set (ℕ → ℤ) :=
  {ω | ∀ i < k, walkPath ω (i + 1) < 0}

private theorem cor32LastMaximumEvent_eq {n j : ℕ} (hj : j ≤ n) :
    cor32LastMaximumEvent n j =
      cor32ReversePrefix j ⁻¹' cor32EntranceEvent j ∩ cor32ShiftPrefix j ⁻¹' cor32NegativeEvent (n - j) := by
  ext ω
  change ( (∀ k ≤ j, walkPath ω k ≤ walkPath ω j) ∧
    (∀ k ≤ n, j < k → walkPath ω k < walkPath ω j)) ↔
    (∀ k < j + 1, 0 ≤ walkPath (cor32ReversePrefix j ω) k) ∧
    (∀ k < n - j, walkPath (cor32ShiftPrefix j ω) (k + 1) < 0)
  constructor
  · rintro ⟨hl, hr⟩
    constructor
    · intro k hk
      rw [walkPath_cor32ReversePrefix ω (by omega : k ≤ j), sub_nonneg]
      exact hl _ (by omega)
    · intro k hk
      rw [walkPath_cor32ShiftPrefix, sub_neg]
      exact hr _ (by omega) (by omega)
  · rintro ⟨hl, hr⟩
    constructor
    · intro k hk
      have h := hl (j - k) (by omega)
      rwa [walkPath_cor32ReversePrefix ω (by omega : j - k ≤ j),
        Nat.sub_sub_self hk, sub_nonneg] at h
    · intro k hk hjk
      have h := hr (k - j - 1) (by omega)
      rw [walkPath_cor32ShiftPrefix, sub_neg] at h
      rwa [show j + (k - j - 1 + 1) = k by omega] at h

private theorem measurable_cor32ReversePrefix (j : ℕ) : Measurable (cor32ReversePrefix j) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private theorem measurable_cor32ShiftPrefix (j : ℕ) : Measurable (cor32ShiftPrefix j) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private theorem map_cor32ReversePrefix (ν : Measure ℤ) [IsProbabilityMeasure ν] (j : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ν).map (cor32ReversePrefix j) =
      Measure.infinitePi fun _ : ℕ => ν := by
  have hrev : Function.Injective (fun i => if i < j then j - 1 - i else i) := by
    intro i k hik
    dsimp at hik
    split_ifs at hik <;> omega
  exact Measure.map_infinitePi_infinitePi_of_inj hrev

private theorem map_cor32ShiftPrefix (ν : Measure ℤ) [IsProbabilityMeasure ν] (j : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ν).map (cor32ShiftPrefix j) =
      Measure.infinitePi fun _ : ℕ => ν :=
  Measure.map_infinitePi_infinitePi_of_inj (add_right_injective j)



/-- Under the uniform Cauchy path bounds, the inserted jump is the unique maximum
before the first passage. Adapted from the tree estimate in `TailTreeMaximumAux6`. -/
private theorem ustar_splice_of_bounds {n K : ℕ} (hn : 0 < n) {B r e : ℝ}
    (hB : 0 < B) (_he : 0 < e) (he' : e ≤ 1 / 12)
    (hr : 1 ≤ r) (hrK : r + 1 ≤ (K : ℝ)) (hsmall : 1 / (n : ℝ) < e)
    (α β : Increments) (x : ℤ)
    (hk : (I n α : ℝ) / n < e) (hx : |(x : ℝ) / B - r| < e)
    (hα : ∀ j ≤ n, |(W α j : ℝ) / B + (j : ℝ) / n| ≤ e)
    (hβ : ∀ j ≤ K * n, |(W β j : ℝ) / B + (j : ℝ) / n| ≤ e)
    (hαskip : ∀ i, -1 ≤ α i) (hβskip : ∀ i, -1 ≤ β i) :
    Ustar (firstPassagePlaneTree
      (spliceIncrements (I n α) (cor32ReversePrefix (I n α) α) x β)) = I n α := by
  let k := I n α
  let w := spliceIncrements k (cor32ReversePrefix k α) x β
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnInv : (0 : ℝ) < 1 / n := one_div_pos.mpr hnR
  have hk' : k ≤ n := (lastWeakLadder_mem n α).1
  have hk0 : 2 ≤ K := by exact_mod_cast (show (2 : ℝ) ≤ K by linarith)
  have hxpos : 0 < x := by
    have hh := abs_lt.mp hx
    have hxr : (0 : ℝ) < (x : ℝ) / B := by linarith
    have hxr0 : (0 : ℝ) / B < (x : ℝ) / B := by simpa only [zero_div] using hxr
    have hxr' := (div_lt_iff₀ hB).mp hxr0
    have hxR : (0 : ℝ) < x := by
      have h := mul_pos hxr hB
      rwa [div_mul_cancel₀ _ hB.ne'] at h
    exact_mod_cast hxR
  have hrevskip : ∀ i, -1 ≤ cor32ReversePrefix k α i := by
    intro i
    unfold cor32ReversePrefix
    split_ifs <;> apply hαskip
  have hskip : ∀ i, -1 ≤ w i := by
    intro i
    rcases lt_trichotomy i k with hik | rfl | hki
    · simpa only [w, spliceIncrements_apply_of_lt hik] using hrevskip i
    · simpa only [w, spliceIncrements_apply_self] using (show (-1 : ℤ) ≤ x by omega)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ i by omega)
      simpa only [w, show k + 1 + m = k + m + 1 by omega,
        spliceIncrements_apply_add] using hβskip m
  have hpre (j : ℕ) (hj : j ≤ k) : 0 ≤ W w j := by
    rw [show W w j = W α k - W α (k - j) from
      (walkPath_splice_before k j _ _ _ hj).trans (walkPath_cor32ReversePrefix α hj)]
    exact sub_nonneg.mpr ((lastWeakLadder_mem n α).2.2.1 _ (Nat.sub_le _ _))
  have hincr_prefix (i : ℕ) (hi : i < k) : (w i : ℝ) / B ≤ 2 * e + 1 / n := by
    have hiN : k - 1 - i < n := by omega
    have h1 := abs_le.mp (hα (k - i) (by omega))
    have h0 := abs_le.mp (hα (k - 1 - i) (by omega))
    have hww : W α (k - i) = W α (k - 1 - i) + α (k - 1 - i) := by
      have hsucc : k - i = (k - 1 - i) + 1 := by omega
      rw [hsucc]
      exact walkPath_succ α (k - 1 - i)
    have hwi : w i = α (k - 1 - i) := by
      rw [show w i = cor32ReversePrefix k α i from spliceIncrements_apply_of_lt hi _ _ _]
      simp [cor32ReversePrefix, hi]
    rw [hwi]
    have heq : (α (k - 1 - i) : ℝ) / B =
        (W α (k - i) : ℝ) / B - (W α (k - 1 - i) : ℝ) / B := by
      rw [hww]
      push_cast
      ring
    rw [heq]
    have hm1 : ((k - i : ℕ) : ℝ) / n = ((k - 1 - i : ℕ) : ℝ) / n + 1 / n := by
      have hnat : k - i = (k - 1 - i) + 1 := by omega
      rw [hnat]
      push_cast
      ring
    rw [hm1] at h1
    calc
      (W α (k - i) : ℝ) / B - (W α (k - 1 - i) : ℝ) / B =
          ((W α (k - i) : ℝ) / B + (((k - 1 - i : ℕ) : ℝ) / n + 1 / n)) -
            ((W α (k - 1 - i) : ℝ) / B + ((k - 1 - i : ℕ) : ℝ) / n) - 1 / n := by ring
      _ ≤ e - (-e) - 1 / n := by linarith only [h1.2, h0.1]
      _ ≤ 2 * e + 1 / n := by linarith only [hnInv]
  have hpost (j : ℕ) (hj : k + 1 ≤ j) (hjK : j ≤ K * n) :
      |(W w j : ℝ) / B - (r - (j : ℝ) / n)| ≤ 6 * e := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    have hw : W w (k + 1 + i) = W α k + x + W β i := by
      change W (spliceIncrements k (cor32ReversePrefix k α) x β) (k + 1 + i) = _
      have hkw : W (cor32ReversePrefix k α) k = W α k := by
        have h := walkPath_cor32ReversePrefix α (show k ≤ k from le_rfl)
        simpa only [Nat.sub_self, walkPath_zero, sub_zero] using h
      calc
        W (spliceIncrements k (cor32ReversePrefix k α) x β) (k + 1 + i) =
            W (cor32ReversePrefix k α) k + x + W β i :=
          walkPath_splice_after k i (cor32ReversePrefix k α) β x
        _ = W α k + x + W β i := by rw [hkw]
    rw [hw]
    have h1 := abs_le.mp (hα k hk')
    have h2 := abs_le.mp (hβ i (by omega))
    have h3 := abs_lt.mp hx
    have h6 : 0 ≤ (W α k : ℝ) / B := div_nonneg (by
      have h := (lastWeakLadder_mem n α).2.2.1 0 (Nat.zero_le k)
      rw [walkPath_zero] at h
      exact_mod_cast h) hB.le
    have hkn : (k : ℝ) / n < e := hk
    have hnonneg : 0 ≤ ((k + 1 + i : ℕ) : ℝ) / n := by positivity
    have hipos : 0 ≤ (i : ℝ) / n := by positivity
    have hpn : ((k + 1 : ℕ) : ℝ) / n < 2 * e := by
      rw [Nat.cast_add, Nat.cast_one, add_div]
      nlinarith
    push_cast at *
    rw [add_div, add_div]
    apply abs_le.mpr
    have heq : (W α k : ℝ) / B + (x : ℝ) / B + (W β i : ℝ) / B -
        (r - ((k : ℝ) + 1 + (i : ℝ)) / n) =
        ((W α k : ℝ) / B + (k : ℝ) / n) +
          ((W β i : ℝ) / B + (i : ℝ) / n) + ((x : ℝ) / B - r) + 1 / n := by ring
    rw [heq]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hnInv]
  have hpKn : k + 1 ≤ K * n := by
    have hke : (k : ℝ) / n < 1 := hk.trans_le (by linarith)
    have hklt : (k : ℝ) < n := (div_lt_one hnR).mp hke
    have hklt' : k < n := by exact_mod_cast hklt
    calc
      k + 1 ≤ n := hklt'
      n = 1 * n := by rw [one_mul]
      _ ≤ K * n := Nat.mul_le_mul_right n (by omega)
  have hneg : W w (K * n) < 0 := by
    have hh := (abs_le.mp (hpost (K * n) hpKn le_rfl)).2
    have hKcast : ((K * n : ℕ) : ℝ) / n = K := by
      push_cast
      field_simp [hnR.ne']
    rw [hKcast] at hh
    have hreal : (W w (K * n) : ℝ) < 0 := by
      have hdiv : (W w (K * n) : ℝ) / B < 0 := by nlinarith
      have := (div_lt_iff₀ hB).mp hdiv
      simpa only [zero_mul] using this
    exact_mod_cast hreal
  have hhit : walkHitting w ≤ (↑(K * n) : ℕ∞) := by
    exact hittingAfter_le_of_mem (u := fun i (ω : ℕ → ℤ) => W ω i)
      (s := Iio 0) (n := 1) (by omega) hneg
  have hfin : walkHitting w ≠ ⊤ :=
    ne_of_lt (hhit.trans_lt (ENat.natCast_lt_top (K * n)))
  obtain ⟨l, hl⟩ := ENat.ne_top_iff_exists.mp hfin
  have hlK : l ≤ K * n := by
    rw [← hl] at hhit
    exact ENat.natCast_le_natCast.mp hhit
  have hkl : k + 1 ≤ l := by
    have hpre' : w ∈ prefixEvent (k + 1) := by
      intro i hi
      exact hpre i (by omega)
    rw [prefixEvent_eq_le_walkHitting] at hpre'
    change ((k + 1 : ℕ) : ℕ∞) ≤ walkHitting w at hpre'
    rw [← hl] at hpre'
    exact ENat.natCast_le_natCast.mp hpre'
  have hcode := increments_firstPassagePlaneTree hl.symm (fun i _ => hskip i)
  have hsize : (firstPassagePlaneTree w).size = l :=
    size_firstPassagePlaneTree hl.symm (fun i _ => hskip i)
  have hmax (i : ℕ) (hi : i < (firstPassagePlaneTree w).size) (hne : i ≠ k) : w i < w k := by
    rw [show w k = x from spliceIncrements_apply_self k _ _ _]
    have hiK : i ≤ K * n := by rw [hsize] at hi; omega
    suffices hh : (w i : ℝ) / B < (x : ℝ) / B by
      have := (div_lt_div_iff_of_pos_right hB).mp hh
      exact_mod_cast this
    have hxlow : 3 * e < (x : ℝ) / B := by
      have h := abs_lt.mp hx
      nlinarith
    rcases lt_or_gt_of_ne hne with hik | hki
    · have hiB := hincr_prefix i hik
      have hiB' : (w i : ℝ) / B < 3 * e := by nlinarith
      exact hiB'.trans hxlow
    · have hpreK : k + 1 ≤ i := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hpreK
      have hmK : m ≤ K * n := by omega
      have h1 := abs_le.mp (hβ (m + 1) (by omega))
      have h0 := abs_le.mp (hβ m hmK)
      have hw : w (k + 1 + m) = β m := by
        rw [show k + 1 + m = k + m + 1 by omega]
        exact spliceIncrements_apply_add k m _ _ _
      rw [hw]
      have hww : W β (m + 1) = W β m + β m := walkPath_succ β m
      have heq : (β m : ℝ) / B = (W β (m + 1) : ℝ) / B - (W β m : ℝ) / B := by
        rw [hww]
        push_cast
        ring
      have hmnonneg : 0 ≤ (m : ℝ) / n := by positivity
      have hdiv : (β m : ℝ) / B ≤ 2 * e + 1 / n := by
        rw [heq]
        have hm1 : ((m + 1 : ℕ) : ℝ) / n = (m : ℝ) / n + 1 / n := by push_cast; ring
        rw [hm1] at h1
        calc
          (W β (m + 1) : ℝ) / B - (W β m : ℝ) / B =
              ((W β (m + 1) : ℝ) / B + ((m : ℝ) / n + 1 / n)) -
                ((W β m : ℝ) / B + (m : ℝ) / n) - 1 / n := by ring
          _ ≤ e - (-e) - 1 / n := by linarith only [h1.2, h0.1]
          _ ≤ 2 * e + 1 / n := by linarith only [hnInv]
      have hlt : (β m : ℝ) / B < 3 * e := by nlinarith
      exact hlt.trans hxlow
  obtain ⟨u, hu, -, hv, -⟩ := maximalVertices_of_strict_step_cor32
    (by rw [hsize]; exact hcode.symm) (by omega) hmax
  have hget : (firstPassagePlaneTree w).vertices[k]? =
      some (firstPassagePlaneTree w).maxDegreeVertex := by rw [hu, hv]
  unfold Ustar
  obtain ⟨hklen, heq⟩ := List.getElem?_eq_some_iff.mp hget
  rw [← heq]
  exact (PlaneTree.nodup_vertices _).idxOf_getElem k hklen


private theorem cor32_measure_error_comp {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {M : Measure Ω} {P : Measure E} {f : Ω → E} (hf : MeasurePreserving f M P)
    {g : ℕ → E → ℝ} {h : E → ℝ} (hg : ∀ n, Measurable (g n)) (hh : Measurable h)
    (ht : TendstoInMeasure P g atTop h) (e : ℝ) (he : 0 < e) :
    Tendsto (fun n => M {ω | e ≤ dist (g n (f ω)) (h (f ω))}) atTop (𝓝 0) := by
  apply ((tendstoInMeasure_iff_dist.mp ht) e he).congr
  intro n
  rw [← hf.map_eq, Measure.map_apply hf.measurable
    (measurableSet_le measurable_const ((hg n).dist hh))]
  rfl


private def cor32CutPrefix (k : ℕ) (ω : Increments) : Increments :=
  fun i => if i < k then ω i else 0

private theorem measurable_cor32CutPrefix (k : ℕ) : Measurable (cor32CutPrefix k) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i < k
  · simpa [cor32CutPrefix, hi] using (measurable_pi_apply i : Measurable (fun ω : Increments => ω i))
  · simpa only [cor32CutPrefix, hi, ite_false] using (measurable_const (a := (0 : ℤ)))

private theorem splice_cor32CutPrefix (k : ℕ) (α β : Increments) (x : ℤ) :
    spliceIncrements k (cor32CutPrefix k α) x β = spliceIncrements k α x β := by
  funext i
  by_cases h : i < k
  · simp [spliceIncrements_apply_of_lt h, cor32CutPrefix, h]
  · unfold spliceIncrements
    simp [h]

-- On the event that the last record is at `k`, reversal turns the left block into a meander.
-- The strict negative condition on the right block uses disjoint coordinates.

private theorem cor32_map_reversed_ladder_prefix (hν : HX ν L) {n k : ℕ} (hk : k ≤ n) :
    ((walkLaw ν).restrict {ω | I n ω = k}).map (cor32CutPrefix k ∘ cor32ReversePrefix k) =
      ENNReal.ofReal ((walkLaw ν).real {ω | I n ω = k}) •
        ((conditionedPathLaw ν (k + 1)).toMeasure.map (cor32CutPrefix k)) := by
  let μ := walkLaw ν
  let : IsProbabilityMeasure μ := by unfold μ walkLaw; infer_instance
  let e := prefixEvent (k + 1)
  let N := cor32NegativeEvent (n - k)
  let C := cor32CutPrefix k
  let rev := cor32ReversePrefix k
  let shift := cor32ShiftPrefix k
  let E := {ω : Increments | I n ω = k}
  have hE : MeasurableSet E :=
    (measurable_lastWeakLadder n) (measurableSet_singleton k)
  have he : MeasurableSet e := measurableSet_prefixEvent _
  have hN : MeasurableSet N := measurableSet_weakLadderTail _
  have hcase : E = rev ⁻¹' e ∩ shift ⁻¹' N := by
    change {ω | lastWeakLadder n ω = k} =
      cor32ReversePrefix k ⁻¹' cor32EntranceEvent k ∩ cor32ShiftPrefix k ⁻¹' cor32NegativeEvent (n - k)
    rw [← cor32LastMaximumEvent_eq hk]
    ext ω
    rw [mem_ofPred_eq, lastWeakLadder_eq_iff]
    exact and_iff_right hk
  have he0 : μ e ≠ 0 := Theorem30.prefixEvent_ne_zero hν k
  have hmeas : Measurable C := measurable_cor32CutPrefix k
  ext S hS
  have hA : MeasurableSet (C ⁻¹' S ∩ e) := (hmeas hS).inter he
  let left (ω : Increments) (i : Iio k) := ω i
  let right (ω : Increments) (i : Ici k) := ω i
  let leftCut (x : Iio k → ℤ) (i : ℕ) :=
    if hi : i < k then x ⟨k - 1 - i, by show k - 1 - i < k; omega⟩ else 0
  let rightShift (x : Ici k → ℤ) (i : ℕ) := x ⟨k + i, by simp⟩
  have hind : IndepFun left right μ :=
    (iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ z => z) (by fun_prop)).indepFun_set
      _ _ (Set.Iio_disjoint_Ici le_rfl) (by fun_prop)
  have hleft : leftCut ∘ left = C ∘ rev := by
    funext ω i
    by_cases hi : i < k <;> simp [leftCut, left, C, cor32CutPrefix, rev, cor32ReversePrefix, hi]
  have hright : rightShift ∘ right = shift := rfl
  have hml : Measurable leftCut := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i < k
    · simpa [leftCut, hi] using
        (measurable_pi_apply (⟨k - 1 - i, by change k - 1 - i < k; omega⟩ : Iio k) :
          Measurable (fun w : Iio k → ℤ => w _))
    · simpa only [leftCut, hi, dite_false] using (measurable_const (a := (0 : ℤ)))
  have hmr : Measurable rightShift := Measurable.of_eval fun _ => measurable_pi_apply _
  have hcutW (ω : Increments) (j : ℕ) (hj : j ≤ k) : W (C ω) j = W ω j := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [C, cor32CutPrefix, (Finset.mem_range.mp hi).trans_le hj]
  have hcutE : C ⁻¹' e = e := by
    ext ω
    change (∀ j < k + 1, 0 ≤ W (C ω) j) ↔ (∀ j < k + 1, 0 ≤ W ω j)
    exact forall_congr' fun j => imp_congr_right (fun hj => by rw [hcutW ω j (by omega)])
  have hleft' : left ⁻¹' (leftCut ⁻¹' (S ∩ e)) = rev ⁻¹' (C ⁻¹' S ∩ e) := by
    rw [← Set.preimage_comp, hleft, Set.preimage_comp, Set.preimage_inter, hcutE]
  have hright' : right ⁻¹' (rightShift ⁻¹' N) = shift ⁻¹' N := rfl
  have hmeasure := hind.measure_inter_preimage_eq_mul _ _
    (hml (hS.inter he)) (hmr hN)
  rw [hleft', hright', ← Measure.map_apply (measurable_cor32ReversePrefix k) hA,
    ← Measure.map_apply (measurable_cor32ShiftPrefix k) hN,
    show μ.map rev = μ from map_cor32ReversePrefix ν k,
    show μ.map shift = μ from map_cor32ShiftPrefix ν k] at hmeasure
  have heq : (C ∘ rev) ⁻¹' S ∩ E = rev ⁻¹' (C ⁻¹' S ∩ e) ∩ shift ⁻¹' N := by
    rw [hcase, ← inter_assoc, Set.preimage_comp, ← Set.preimage_inter]
  have hweight : ENNReal.ofReal (μ.real E) = μ e * μ N := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), hcase]
    have h := hind.measure_inter_preimage_eq_mul _ _ (hml he) (hmr hN)
    have hleftE : left ⁻¹' (leftCut ⁻¹' e) = rev ⁻¹' e := by
      rw [← Set.preimage_comp, hleft, Set.preimage_comp, hcutE]
    rw [hleftE, hright', ← Measure.map_apply (measurable_cor32ReversePrefix k) he,
      ← Measure.map_apply (measurable_cor32ShiftPrefix k) hN,
      show μ.map rev = μ from map_cor32ReversePrefix ν k,
      show μ.map shift = μ from map_cor32ShiftPrefix ν k] at h
    exact h
  change ((μ.restrict E).map (C ∘ rev)) S =
    (ENNReal.ofReal (μ.real E) • ((conditionedPathLaw ν (k + 1)).toMeasure.map C)) S
  rw [Measure.map_apply (hmeas.comp (measurable_cor32ReversePrefix k)) hS,
    Measure.restrict_apply ((hmeas.comp (measurable_cor32ReversePrefix k)) hS), heq, hmeasure,
    Measure.smul_apply, smul_eq_mul, hweight, Measure.map_apply hmeas hS,
    conditionedPathLaw_toMeasure ν he0, cond_apply' (hmeas hS)]
  change μ (C ⁻¹' S ∩ e) * μ N = μ e * μ N * ((μ e)⁻¹ * μ (e ∩ C ⁻¹' S))
  rw [inter_comm e]
  rw [mul_comm (μ e) (μ N), mul_assoc (μ N), ← mul_assoc (μ e),
    ENNReal.mul_inv_cancel he0 (measure_ne_top _ _), one_mul, mul_comm]



private theorem cor32_measurable_splice_reversed (n : ℕ) {X : ℝ → ℤ} (hX : Measurable X) :
    Measurable (fun q : Cor32CouplingSpace =>
      spliceIncrements (I n q.1) (cor32ReversePrefix (I n q.1) q.1) (X q.2.1) q.2.2) := by
  let f (k : ℕ) (q : Cor32CouplingSpace) :=
    spliceIncrements k (cor32ReversePrefix k q.1) (X q.2.1) q.2.2
  have hf (k : ℕ) : Measurable (f k) :=
    (measurable_spliceIncrements k).comp
      (((measurable_cor32ReversePrefix k).comp measurable_fst).prodMk
        ((hX.comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)))
  have hg (S : Set Increments) (hS : MeasurableSet S) :
      MeasurableSet {q : Cor32CouplingSpace | f (I n q.1) q ∈ S} := by
    have he : {q : Cor32CouplingSpace | f (I n q.1) q ∈ S} =
        ⋃ k : ℕ, {q | I n q.1 = k} ∩ f k ⁻¹' S := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, h, hq⟩ => h.symm ▸ hq⟩
    rw [he]
    exact MeasurableSet.iUnion fun k =>
      (((measurable_lastWeakLadder n).comp measurable_fst) (measurableSet_singleton k)).inter
        (hf k hS)
  exact fun S hS => hg S hS

private theorem cor32_map_reversed_splice (hν : HX ν L) (n : ℕ) (B : ℝ) {X : ℝ → ℤ}
    (hX : Measurable X) (hXlaw : BGW.Probability.RealCoupling.unitProbability.map X =
      (tailStepLaw ν B).toMeasure) :
    (cor32CouplingMeasure ν).map (fun q : Cor32CouplingSpace =>
      spliceIncrements (I n q.1) (cor32ReversePrefix (I n q.1) q.1) (X q.2.1) q.2.2) =
      Measure.sum fun k : Fin (n + 1) =>
        ENNReal.ofReal ((walkLaw ν).real {ω | I n ω = k.1}) •
          (((conditionedPathLaw ν (k.1 + 1)).toMeasure).prod
            ((tailStepLaw ν B).toMeasure.prod (walkLaw ν))).map
              (fun q : Increments × ℤ × Increments => spliceIncrements k.1 q.1 q.2.1 q.2.2) := by
  let U := BGW.Probability.RealCoupling.unitProbability
  let P := walkLaw ν
  let : IsProbabilityMeasure P := by unfold P walkLaw; infer_instance
  let : IsProbabilityMeasure U := inferInstance
  let M := cor32CouplingMeasure ν
  let F (q : Cor32CouplingSpace) :=
    spliceIncrements (I n q.1) (cor32ReversePrefix (I n q.1) q.1) (X q.2.1) q.2.2
  let A (k : Fin (n + 1)) := {ω : Increments | I n ω = k.1}
  let E (k : Fin (n + 1)) := A k ×ˢ (univ : Set (ℝ × Increments))
  have hA (k : Fin (n + 1)) : MeasurableSet (A k) :=
    (measurable_lastWeakLadder n) (measurableSet_singleton _)
  have hpart : (⋃ k, E k) = univ := by
    refine eq_univ_of_forall fun q => ?_
    exact Set.mem_iUnion.mpr ⟨⟨I n q.1, Nat.lt_succ_of_le (lastWeakLadder_mem n q.1).1⟩,
      rfl, Set.mem_univ _⟩
  have hdis : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro q hqi hqj
    exact hij (Fin.ext (hqi.1.symm.trans hqj.1))
  have hsum : M = Measure.sum (fun k => M.restrict (E k)) := by
    rw [← Measure.restrict_iUnion hdis (fun k => (hA k).prod MeasurableSet.univ),
      hpart, Measure.restrict_univ]
  change M.map F = _
  rw [hsum, Measure.map_sum (cor32_measurable_splice_reversed n hX).aemeasurable]
  congr 1
  funext k
  let G (q : Increments × ℤ × Increments) := spliceIncrements k.1 q.1 q.2.1 q.2.2
  let C := cor32CutPrefix k.1
  let R := (conditionedPathLaw ν (k.1 + 1)).toMeasure
  let V := (tailStepLaw ν B).toMeasure
  let τ (q : Cor32CouplingSpace) := (C (cor32ReversePrefix k.1 q.1), X q.2.1, q.2.2)
  have hmG : Measurable G := measurable_spliceIncrements k.1
  have hmτ : Measurable τ :=
    (((measurable_cor32CutPrefix k.1).comp (measurable_cor32ReversePrefix k.1)).comp measurable_fst).prodMk
      ((hX.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  have hae : F =ᵐ[M.restrict (E k)] G ∘ τ := by
    filter_upwards [ae_restrict_mem ((hA k).prod MeasurableSet.univ)] with q hq
    have hq' : I n q.1 = k.1 := hq.1
    simp only [F, G, τ, C, Function.comp_apply, hq', splice_cor32CutPrefix]
  have hmap : (M.restrict (E k)).map τ =
      ENNReal.ofReal (P.real (A k)) • (R.map C).prod (V.prod P) := by
    change ((P.prod (U.prod P)).restrict (A k ×ˢ univ)).map
      (Prod.map (C ∘ cor32ReversePrefix k.1) (Prod.map X id)) = _
    rw [← Measure.restrict_prod_eq_prod_univ, ← Measure.map_prod_map _ _
      ((measurable_cor32CutPrefix k.1).comp (measurable_cor32ReversePrefix k.1))
      (hX.prodMap measurable_id), ← Measure.map_prod_map _ _ hX measurable_id,
      Measure.map_id, hXlaw, cor32_map_reversed_ladder_prefix hν (Nat.le_of_lt_succ k.2),
      Measure.prod_smul_left]
  rw [Measure.map_congr hae, ← Measure.map_map hmG hmτ, hmap,
    Measure.map_smul _ hmG.aemeasurable]
  congr 1
  have hC : Measurable C := measurable_cor32CutPrefix k.1
  have hprod : (R.map C).prod (V.prod P) = (R.prod (V.prod P)).map (Prod.map C id) := by
    rw [← Measure.map_prod_map _ _ hC measurable_id, Measure.map_id]
  rw [hprod, Measure.map_map hmG (hC.prodMap measurable_id)]
  congr 1
  funext q
  exact splice_cor32CutPrefix _ _ _ _


/-- The decoded first-maximum index agrees with the last-ladder index with high probability
on the Cauchy three-block coupling. -/
theorem coupling_ustar_ne_tendsto_zero (hν : HX ν L) (ha : IsNorming ν a) :
    ∃ X : ℕ → ℝ → ℤ, ∃ J : ℝ → ℝ,
      (∀ n, Measurable (X n)) ∧ Measurable J ∧
      (∀ᶠ n in atTop, BGW.Probability.RealCoupling.unitProbability.map (X n) =
        (tailStepLaw ν |b ν a n|).toMeasure) ∧
      BGW.Probability.RealCoupling.unitProbability.map J = JLaw ∧
      Tendsto (fun n => (cor32CouplingMeasure ν).real {q : Cor32CouplingSpace |
        Ustar (firstPassagePlaneTree (spliceIncrements (I n q.1)
          (cor32ReversePrefix (I n q.1) q.1) (X n q.2.1) q.2.2)) ≠ I n q.1}) atTop (𝓝 0) := by
  obtain ⟨X, J, hX, hJ, hXlaw, hJlaw, hXJ⟩ :=
    Theorem30.tailJump_coupling hν (Theorem30.absCenter_atTop hν ha)
  refine ⟨X, J, hX, hJ, hXlaw, hJlaw, ?_⟩
  let P := walkLaw ν
  let U := BGW.Probability.RealCoupling.unitProbability
  let M := cor32CouplingMeasure ν
  let : IsProbabilityMeasure P := by unfold P walkLaw; infer_instance
  let : IsProbabilityMeasure U := inferInstance
  let : IsProbabilityMeasure M := by
    change IsProbabilityMeasure (P.prod (U.prod P))
    infer_instance
  let _ : IsProbabilityMeasure JLaw := isProbabilityMeasure_paretoMeasure one_pos one_pos
  have hfst : MeasurePreserving Prod.fst M P := measurePreserving_fst
  have hmid : MeasurePreserving (fun q : Cor32CouplingSpace => q.2.1) M U :=
    (measurePreserving_fst (μ := U) (ν := P)).comp
      (measurePreserving_snd (μ := P))
  have hsnd : MeasurePreserving (fun q : Cor32CouplingSpace => q.2.2) M P :=
    (measurePreserving_snd (μ := U) (ν := P)).comp (measurePreserving_snd (μ := P))
  have hskipP : ∀ᵐ ω ∂P, ∀ i, -1 ≤ ω i := by
    apply ae_all_iff.mpr
    intro i
    change ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => ν), -1 ≤ ω i
    apply (ae_map_iff (measurable_pi_apply i).aemeasurable MeasurableSet.of_discrete).mp
    rw [Measure.infinitePi_map_eval]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hν.skipFree] with z hz
    exact le_of_not_gt hz
  have hmain : Tendsto (fun n => M {q : Cor32CouplingSpace |
      Ustar (firstPassagePlaneTree (spliceIncrements (I n q.1)
        (cor32ReversePrefix (I n q.1) q.1) (X n q.2.1) q.2.2)) ≠ I n q.1}) atTop (𝓝 0) := by
    rw [tendsto_order]
    constructor
    · intro l hl
      exact Eventually.of_forall fun _ => hl.trans_le bot_le
    · intro η hη
      let e : ℝ := 1 / 12
      have he : 0 < e := by norm_num [e]
      have he' : e ≤ 1 / 12 := le_rfl
      have hη5 : 0 < η / 5 := ENNReal.div_pos hη.ne' (by norm_num)
      obtain ⟨K, hK⟩ := exists_nat_gt (max 2 ((η / 5).toReal)⁻¹ + 2)
      have hK' : max (2 : ℝ) ((η / 5).toReal)⁻¹ ≤ K := by linarith
      have hK2 : (2 : ℝ) ≤ K := le_trans (le_max_left _ _) hK'
      have hK1 : 1 ≤ (K : ℝ) - 1 := by linarith
      have hqTail : M {q : Cor32CouplingSpace | (K : ℝ) - 1 < J q.2.1} < η / 5 := by
        have hp : (M.map (J ∘ fun q : Cor32CouplingSpace => q.2.1)) = JLaw := by
          rw [← Measure.map_map hJ hmid.measurable, hmid.map_eq, hJlaw]
        have hs : M {q : Cor32CouplingSpace | (K : ℝ) - 1 < J q.2.1} =
            JLaw (Ioi ((K : ℝ) - 1)) := by
          rw [← hp, Measure.map_apply (hJ.comp hmid.measurable) measurableSet_Ioi]
          rfl
        rw [hs]
        by_cases hη' : η = ⊤
        · rw [hη', ENNReal.top_div_of_ne_top (by norm_num)]
          exact measure_lt_top _ _
        · have htpos : 0 < (η / 5).toReal := ENNReal.toReal_pos
            hη5.ne' (ENNReal.div_ne_top hη' (by norm_num))
          have hr : (JLaw.real (Ici ((K : ℝ) - 1))) = 1 / ((K : ℝ) - 1) := by
            simpa using paretoJumpLaw_real_Ici one_pos one_pos hK1
          refine (measure_mono Ioi_subset_Ici_self).trans_lt ?_
          apply (ENNReal.toReal_lt_toReal (measure_ne_top _ _)
            (ENNReal.div_ne_top hη' (by norm_num))).mp
          rw [← measureReal_def, hr]
          apply (div_lt_iff₀ (by linarith : (0 : ℝ) < (K : ℝ) - 1)).mpr
          have hR : ((η / 5).toReal)⁻¹ < (K : ℝ) - 1 := by
            linarith [le_max_right (2 : ℝ) ((η / 5).toReal)⁻¹]
          have hmul := mul_lt_mul_of_pos_left hR htpos
          rwa [mul_inv_cancel₀ htpos.ne'] at hmul
      have hqLow : M {q : Cor32CouplingSpace | J q.2.1 < 1} = 0 := by
        have hae := hmid.quasiMeasurePreserving.ae hXJ
        simpa only [not_not] using ae_iff.mp (hae.mono fun _ h => not_lt_of_ge h.1)
      let d (K n : ℕ) (ω : Increments) :=
        a n / |b ν a n| * Theorem30.centeredRadius (ν := ν) (a := a) K n ω
      have hmd (K n : ℕ) : Measurable (d K n) :=
        (Theorem30.measurable_centeredRadius K n).const_mul _
      have hα := cor32_measure_error_comp hfst (hmd 1) measurable_const
        (Theorem30.centeredRadius_scaled_inProbability hν ha 1) e he
      have hβ := cor32_measure_error_comp hsnd (hmd K) measurable_const
        (Theorem30.centeredRadius_scaled_inProbability hν ha K) e he
      have hk := cor32_measure_error_comp hfst
        (fun n => (((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
          (measurable_lastWeakLadder n)).div_const _)) measurable_const
          (Theorem30.ladder_inMeasure hν) e he
      have hjm (n : ℕ) : Measurable (fun u => (X n u : ℝ) / |b ν a n|) :=
        ((measurable_of_countable (fun x : ℤ => (x : ℝ))).comp (hX n)).div_const _
      have hJp := tendstoInMeasure_of_tendsto_ae (fun n => (hjm n).aestronglyMeasurable)
        (hXJ.mono fun _ h => h.2)
      have hj := cor32_measure_error_comp hmid hjm hJ hJp e he
      have hB := Theorem30.absCenter_atTop hν ha
      filter_upwards [hα.eventually_lt_const hη5, hβ.eventually_lt_const hη5,
        hk.eventually_lt_const hη5, hj.eventually_lt_const hη5,
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const he,
        hB.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ),
        Theorem30.uniform_drift_bound hν ha 1, Theorem30.uniform_drift_bound hν ha K]
        with n hαn hβn hkn hjn hsmall hBn hn hdn₁ hdnK
      let A := {q : Cor32CouplingSpace | e ≤ dist (d 1 n q.1) 0}
      let C := {q : Cor32CouplingSpace | e ≤ dist (d K n q.2.2) 0}
      let D := {q : Cor32CouplingSpace | e ≤ dist ((I n q.1 : ℝ) / n) 0}
      let E := {q : Cor32CouplingSpace |
        e ≤ dist ((X n q.2.1 : ℝ) / |b ν a n|) (J q.2.1)}
      let F := {q : Cor32CouplingSpace | (K : ℝ) - 1 < J q.2.1}
      let Z := {q : Cor32CouplingSpace | J q.2.1 < 1}
      change M D < η / 5 at hkn
      have hsub : {q : Cor32CouplingSpace |
          Ustar (firstPassagePlaneTree (spliceIncrements (I n q.1)
            (cor32ReversePrefix (I n q.1) q.1) (X n q.2.1) q.2.2)) ≠ I n q.1} ≤ᵐ[M]
          A ∪ (C ∪ (D ∪ (E ∪ (F ∪ Z)))) := by
        filter_upwards [hfst.quasiMeasurePreserving.ae hskipP,
          hsnd.quasiMeasurePreserving.ae hskipP] with q hαskip hβskip
        intro hq
        by_contra! hbad
        simp only [A, C, D, E, F, Z, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le,
          not_lt, Real.dist_eq, sub_zero] at hbad
        have hu := ustar_splice_of_bounds hn hBn he he' hbad.2.2.2.2.2
          (by linarith [hbad.2.2.2.2.1]) hsmall q.1 q.2.2 (X n q.2.1)
          ((le_abs_self _).trans_lt hbad.2.2.1) hbad.2.2.2.1
          (fun j hj => (hdn₁ q.1 j (by simpa using hj)).trans
            ((le_abs_self _).trans hbad.1.le))
          (fun j hj => (hdnK q.2.2 j hj).trans ((le_abs_self _).trans hbad.2.1.le))
          hαskip hβskip
        exact hq hu
      change M {q : Cor32CouplingSpace | Ustar (firstPassagePlaneTree
        (spliceIncrements (I n q.1) (cor32ReversePrefix (I n q.1) q.1)
          (X n q.2.1) q.2.2)) ≠ I n q.1} < η
      calc
        _ ≤ M A + (M C + (M D + (M E + (M F + M Z)))) :=
          (measure_mono_ae hsub).trans
            ((measure_union_le _ _).trans (add_le_add_right
              ((measure_union_le _ _).trans (add_le_add_right
                ((measure_union_le _ _).trans (add_le_add_right
                  ((measure_union_le _ _).trans
                    (add_le_add_right (measure_union_le _ _) _)) _)) _)) _))
        _ < η := by
          rw [show M Z = 0 from hqLow, add_zero]
          have hlt : M A + (M C + (M D + (M E + M F))) <
              η / 5 + (η / 5 + (η / 5 + (η / 5 + η / 5))) := by gcongr
          refine hlt.trans_le (le_of_eq ?_)
          calc
            _ = 5 * (η / 5) := by ring
            _ = η := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  simpa only [measureReal_def] using
    (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mpr hmain

/-- The coupled splice has the public three-block increment law. -/
theorem map_splice_eq_threeBlock (hν : HX ν L) (_ha : IsNorming ν a) {n : ℕ}
    {X : ℝ → ℤ} (hX : Measurable X)
    (hXlaw : BGW.Probability.RealCoupling.unitProbability.map X =
      (tailStepLaw ν |b ν a n|).toMeasure) :
      (cor32CouplingMeasure ν).map (fun q : Cor32CouplingSpace =>
        spliceIncrements (I n q.1) (cor32ReversePrefix (I n q.1) q.1) (X q.2.1) q.2.2) =
        (threeBlockLaw ν a n) := by
  rw [cor32_map_reversed_splice hν n |b ν a n| hX hXlaw, threeBlockLaw,
    cauchyThreeBlockLaw_toMeasure]
  congr 1
  funext k
  rw [oneBigJumpAtLaw_toMeasure]
  simp only [walkLaw, iidStepLaw_toMeasure, Nat.cast_one, mul_one]

/-- Measurability of the same coupled splice. -/
theorem measurable_splice_cor32 {n : ℕ} {X : ℝ → ℤ} (hX : Measurable X) :
    Measurable (fun q : Cor32CouplingSpace =>
      spliceIncrements (I n q.1) (cor32ReversePrefix (I n q.1) q.1) (X q.2.1) q.2.2) :=
  cor32_measurable_splice_reversed n hX

theorem isProbabilityMeasure_cor32Coupling (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (cor32CouplingMeasure ν) := by
  let P := walkLaw ν
  let U := BGW.Probability.RealCoupling.unitProbability
  let : IsProbabilityMeasure P := by unfold P walkLaw; infer_instance
  let : IsProbabilityMeasure U := inferInstance
  change IsProbabilityMeasure (P.prod (U.prod P))
  infer_instance

theorem measurePreserving_cor32_fst (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    MeasurePreserving Prod.fst (cor32CouplingMeasure ν) (walkLaw ν) := by
  let P := walkLaw ν
  let U := BGW.Probability.RealCoupling.unitProbability
  let : IsProbabilityMeasure P := by unfold P walkLaw; infer_instance
  let : IsProbabilityMeasure U := inferInstance
  change MeasurePreserving Prod.fst (P.prod (U.prod P)) P
  exact measurePreserving_fst

end Corollary32
end CriticalCauchyCondensation

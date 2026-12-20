module

public import CriticalCauchyCondensation.Defs
import all BGW.Looptrees.LoopHeight
import all BGW.Looptrees.DiscreteDist
import BGW.Looptrees.DominantCycle
import BGW.MetricMeasure.RootedScaling
import BGW.MetricMeasure.Decoration

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccTheorem1GeometryListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTheorem1GeometryGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTheorem1GeometryMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Theorem1

open BGW.MetricMeasure

private theorem scaledLoop_eq (t : PlaneTree) (c : Set.Ioi (0 : ℝ)) :
    scaledLoop c t = toGHSpace (ScaledMetric c (LoopPrimePoint t)) := by
  obtain ⟨e⟩ : Nonempty ((toGHSpace (LoopPrimePoint t)).Rep ≃ᵢ LoopPrimePoint t) :=
    toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp (GHSpace.toGHSpace_rep _)
  have hc : 0 < (c : ℝ) := c.2
  rw [scaledLoop, scaleGH, dite_eq_left hc]
  exact toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ⟨ScaledMetric.isometryEquiv c e⟩

-- The cycle comparison is adapted from BGW.Looptrees.DominantCycle.
private theorem dist_scaledLoop_circle_le_of_dense (t : PlaneTree) (w : t.Vertex)
    (c : Set.Ioi (0 : ℝ)) {r : ℝ} (hr : 0 ≤ r)
    (hd : ∀ x : LoopPrimePoint t, ∃ i, dist x (vertexCyclePoint t w i) ≤ r) :
    dist (scaledLoop c t) (circleGH ((c : ℝ) * (childCount t w.1 + 1))) ≤
      (c : ℝ) * (r + 1 / 2) := by
  classical
  let d := childCount t w.1 + 1
  have hdpos : 0 < (d : ℝ) := by positivity
  let : Fact (0 < (d : ℝ)) := ⟨hdpos⟩
  let e (i : Fin d) := ScaledMetric.toScaled c (vertexCyclePoint t w i)
  let B := Set.range e
  have hnear (x : ScaledMetric c (LoopPrimePoint t)) :
      ∃ z : B, dist x z.1 ≤ (c : ℝ) * r := by
    obtain ⟨i, hi⟩ := hd (ScaledMetric.ofScaled c x)
    refine ⟨⟨e i, ⟨i, rfl⟩⟩, ?_⟩
    change dist x (ScaledMetric.toScaled c (vertexCyclePoint t w i)) ≤ _
    rw [← ScaledMetric.toScaled_ofScaled c x, ScaledMetric.dist_toScaled]
    exact mul_le_mul_of_nonneg_left hi c.2.le
  let D : BaseDecoration B (ScaledMetric c (LoopPrimePoint t)) :=
    { base := Subtype.val
      base_isometry := isometry_subtype_coe
      foot := fun x => if hx : x ∈ B then ⟨x, hx⟩ else (hnear x).choose
      foot_base := fun z => by simp [z.2] }
  have hD : D.WithinHeight ((c : ℝ) * r) := by
    intro x
    change dist x (if hx : x ∈ B then (⟨x, hx⟩ : B) else (hnear x).choose).1 ≤ _
    split
    · simpa only [dist_self] using mul_nonneg c.2.le hr
    · exact (hnear x).choose_spec
  let pos (z : B) : Fin d := z.2.choose
  have hpos (z : B) : e (pos z) = z.1 := z.2.choose_spec
  let f (z : B) := ScaledMetric.toScaled c (((pos z : ℕ) : ℝ) : AddCircle (d : ℝ))
  have hdis (z z' : B) : |dist z.1 z'.1 - dist (f z) (f z')| ≤ 2 * (0 : ℝ) := by
    rw [← hpos z, ← hpos z']
    simp [e, f, d, dist_vertexCyclePoint, dist_addCircle_natCast_eq_cycleDist]
  have hdense (y : ScaledMetric c (AddCircle (d : ℝ))) :
      ∃ z, dist y (f z) ≤ (c : ℝ) / 2 := by
    obtain ⟨i, hi⟩ := exists_cycle_grid_dist_le (Nat.succ_pos (childCount t w.1))
      (ScaledMetric.ofScaled c y)
    let z : B := ⟨e i, ⟨i, rfl⟩⟩
    have hp : pos z = i :=
      vertexCyclePoint_injective t w (congrArg (ScaledMetric.ofScaled c) (hpos z))
    refine ⟨z, ?_⟩
    change dist y (ScaledMetric.toScaled c (((pos z : ℕ) : ℝ) : AddCircle (d : ℝ))) ≤ _
    rw [hp, ← ScaledMetric.toScaled_ofScaled c y, ScaledMetric.dist_toScaled]
    exact (mul_le_mul_of_nonneg_left hi c.2.le).trans_eq (by ring)
  have hg := ghDist_le_of_base_approx D
    (BaseDecoration.id (ScaledMetric c (AddCircle (d : ℝ)))) hD
    (BaseDecoration.id_withinHeight_zero _) f hdis hdense
  have hh : toGHSpace (ScaledMetric c (AddCircle (d : ℝ))) =
      circleGH ((c : ℝ) * (childCount t w.1 + 1)) := by
    have he : (childCount t w.1 : ℝ) + 1 = (d : ℝ) := by simp [d]
    rw [he, circleGH_of_pos (mul_pos c.2 hdpos)]
    exact toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ⟨scaledAddCircleUnitEquiv c hdpos⟩
  rw [scaledLoop_eq, ← hh]
  change ghDist (ScaledMetric c (LoopPrimePoint t)) (ScaledMetric c (AddCircle (d : ℝ))) ≤ _
  exact hg.trans_eq (by ring)

private theorem dist_root_le (t : PlaneTree) (j : Fin t.size) :
    dist (⟨⟨[], PlaneTree.isVertex_nil t⟩⟩ : LoopPrimePoint t) ⟨t.dfsEquiv j⟩ ≤
      (t.treeHeight : ℝ) + (t.lukasiewicz j : ℝ) := by
  rw [dist_loopPrime_eq, ← loopHeight_eq_dist]
  have h : (t.height j : ℤ) ≤ t.treeHeight := by
    exact_mod_cast Finset.le_sup (f := t.height) (Finset.mem_univ j)
  exact_mod_cast (loopHeight_le_height_add_lukasiewicz t j).trans (add_le_add_left h _)

private theorem dfs_prefix_le (t : PlaneTree) {i j : Fin t.size}
    (h : (t.dfsEquiv i).1 <+: (t.dfsEquiv j).1) : i.val ≤ j.val := by
  obtain ⟨s, hs⟩ := (t.dfsEquiv i).2
  exact ((PlaneTree.isPrefix_iff_dfs_in_fringe (t.getElem?_vertices_dfsEquiv i)
    (t.getElem?_vertices_dfsEquiv j) hs).mp h).1

private theorem dense_of_drawup (t : PlaneTree) (i : Fin t.size) {D : ℤ} (hD : 0 ≤ D)
    (hL : ∀ p q : ℕ, p ≤ q → q ≤ i.val → t.lukasiewicz q - t.lukasiewicz p ≤ D)
    (hR : ∀ p q : ℕ, i.val < p → p ≤ q → q < t.size →
      t.lukasiewicz q - t.lukasiewicz p ≤ D) :
    ∀ x : LoopPrimePoint t, ∃ j, dist x (vertexCyclePoint t (t.dfsEquiv i) j) ≤
      2 * (t.treeHeight : ℝ) + 3 * (D : ℝ) := by
  intro x
  let j := t.dfsEquiv.symm x.val
  have hx : (⟨t.dfsEquiv j⟩ : LoopPrimePoint t) = x := by simp [j]
  have hi : t.lukasiewicz i ≤ D := by simpa [PlaneTree.lukasiewicz] using hL 0 i (Nat.zero_le _) le_rfl
  by_cases hj : (t.dfsEquiv i).1 <+: (t.dfsEquiv j).1
  · obtain ⟨suffix, hs⟩ := hj
    cases suffix with
    | nil =>
      have he : t.dfsEquiv i = t.dfsEquiv j := Subtype.ext (by simpa using hs)
      refine ⟨0, ?_⟩
      rw [← hx, ← he]
      have hzero : vertexCyclePoint t (t.dfsEquiv i) 0 = ⟨t.dfsEquiv i⟩ := by
        apply LoopPrimePoint.ext
        exact Subtype.ext (by simp)
      rw [hzero, dist_self]
      positivity
    | cons a suffix =>
      let w := t.dfsEquiv i
      have ha : w.1 ++ [a] <+: (t.dfsEquiv j).1 := ⟨suffix, by simpa using hs⟩
      have hv : t.IsVertex (w.1 ++ [a]) := by
        apply PlaneTree.IsVertex.prefix (v := suffix)
        rw [List.append_assoc]
        change t.IsVertex ((t.dfsEquiv i).1 ++ a :: suffix)
        rw [hs]
        exact (t.dfsEquiv j).2
      let k := t.dfsEquiv.symm ⟨w.1 ++ [a], hv⟩
      have hk : t.dfsEquiv k = ⟨w.1 ++ [a], hv⟩ := t.dfsEquiv.apply_symm_apply _
      have hik' : w.1 <+: (t.dfsEquiv k).1 := ⟨[a], by rw [hk]⟩
      have hik : i.val < k.val := by
        apply lt_of_le_of_ne (dfs_prefix_le t hik')
        intro h
        have h' := congrArg (fun l : Fin t.size => (t.dfsEquiv l).1) (Fin.ext h)
        rw [hk] at h'
        have hh := congrArg List.length h'
        simp [w] at hh
      have hkj' : (t.dfsEquiv k).1 <+: (t.dfsEquiv j).1 := by rw [hk]; exact ha
      have hkj := dfs_prefix_le t hkj'
      have haD := child_lt hv
      let r : Fin (childCount t w.1 + 1) := ⟨a + 1, by omega⟩
      have hp : vertexCyclePoint t w r = ⟨t.dfsEquiv k⟩ := by
        apply LoopPrimePoint.ext
        apply Subtype.ext
        rw [vertexCyclePoint_val_coe, hk]
        simp [cycleVertex, r]
      refine ⟨r, ?_⟩
      rw [← hx, hp, dist_comm, dist_loopPrime_eq]
      have hd := dist_loopPrime_le_of_prefix t k j hkj'
      have hW := hR k j hik hkj j.isLt
      have hH : (t.height j : ℤ) ≤ t.treeHeight := by
        exact_mod_cast Finset.le_sup (f := t.height) (Finset.mem_univ j)
      have hd' : ((loopPrimeGraph t).dist ⟨t.dfsEquiv k⟩ ⟨t.dfsEquiv j⟩ : ℤ) ≤
          2 * (t.treeHeight : ℤ) + 3 * D := by omega
      exact_mod_cast hd'
  · have hJ : t.lukasiewicz j ≤ 2 * D := by
      by_cases hj' : j.val ≤ i.val
      · have := hL 0 j (Nat.zero_le _) hj'
        simp only [PlaneTree.lukasiewicz, List.take_zero, List.sum_nil, sub_zero] at this
        exact this.trans (by omega)
      · have hrecord := (PlaneTree.isPrefix_iff_lukasiewicz_recordMin
          (t.getElem?_vertices_dfsEquiv i) (t.getElem?_vertices_dfsEquiv j) (by omega)).not.mp hj
        push Not at hrecord
        obtain ⟨k, hik, hkj, hk⟩ := hrecord
        have hik' : i.val < k := by
          refine lt_of_le_of_ne hik ?_
          intro h
          subst k
          exact (lt_irrefl _ hk)
        have := hR k j hik' hkj j.isLt
        omega
    refine ⟨0, ?_⟩
    have hzero : vertexCyclePoint t (t.dfsEquiv i) 0 = ⟨t.dfsEquiv i⟩ := by
      apply LoopPrimePoint.ext
      exact Subtype.ext (by simp)
    rw [← hx, hzero]
    let r : LoopPrimePoint t := ⟨⟨[], PlaneTree.isVertex_nil t⟩⟩
    have h1 := dist_root_le t i
    have h2 := dist_root_le t j
    have hJ' : (t.lukasiewicz j : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hJ
    have hi' : (t.lukasiewicz i : ℝ) ≤ (D : ℝ) := by exact_mod_cast hi
    have h := dist_triangle (⟨t.dfsEquiv j⟩ : LoopPrimePoint t) r ⟨t.dfsEquiv i⟩
    rw [dist_comm _ r] at h
    linarith

theorem dist_scaledLoop_circle_le (t : PlaneTree) (i : Fin t.size)
    (c : Set.Ioi (0 : ℝ)) {D : ℤ} (hD : 0 ≤ D)
    (hL : ∀ p q : ℕ, p ≤ q → q ≤ i.val → t.lukasiewicz q - t.lukasiewicz p ≤ D)
    (hR : ∀ p q : ℕ, i.val < p → p ≤ q → q < t.size →
      t.lukasiewicz q - t.lukasiewicz p ≤ D) :
    dist (scaledLoop c t) (circleGH ((c : ℝ) * (childCount t (t.dfsEquiv i).1 + 1))) ≤
      (c : ℝ) * (2 * (t.treeHeight : ℝ) + 3 * (D : ℝ) + 1 / 2) := by
  exact dist_scaledLoop_circle_le_of_dense t _ c (by positivity) (dense_of_drawup t i hD hL hR)

end Theorem1

end CriticalCauchyCondensation

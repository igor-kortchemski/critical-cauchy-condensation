module

public import CriticalCauchyCondensation.Proofs.Theorem6.DiscreteRanks
public import CriticalCauchyCondensation.Proofs.Theorem6.StepRanks
import BGW.Looptrees.TailTreeMaximum
import all BGW.Probability.RandomWalk.WienerHopf

@[expose] public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccTheorem6SpliceDegreesListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTheorem6SpliceDegreesGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTheorem6SpliceDegreesMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Theorem6

private def degreesOf (ω : Increments) (h : ℕ) : List ℕ :=
  (List.range h).map fun j => (ω j + 1).toNat

private theorem degrees_firstPassage {ω : Increments} {h : ℕ} (hhit : ζ ω = h)
    (hskip : ∀ j < h, -1 ≤ ω j) :
    (firstPassagePlaneTree ω).degrees = degreesOf ω h := by
  have he := congrArg (List.map fun z : ℤ => (z + 1).toNat)
    (increments_firstPassagePlaneTree hhit hskip)
  simpa [PlaneTree.increments, degreesOf, List.map_map, Function.comp_def] using he

private theorem degreeWord_splice (p h : ℕ) (α β : Increments) (x : ℤ) :
    degreesOf (spliceIncrements p α x β) (p + 1 + h) =
      degreesOf α p ++ (x + 1).toNat :: degreesOf β h := by
  apply List.ext_getElem (by simp [degreesOf, Nat.add_comm, Nat.add_left_comm])
  intro j hj hj'
  simp only [degreesOf, List.getElem_map, List.getElem_range]
  by_cases hp : j < p
  · have hh : j < ((List.range p).map (fun j => (α j + 1).toNat)).length := by simpa using hp
    rw [List.getElem_append_left hh]
    simp [spliceIncrements, hp]
  · have hh : ((List.range p).map (fun j => (α j + 1).toNat)).length ≤ j := by simpa using hp
    rw [List.getElem_append_right hh]
    simp only [List.length_map, List.length_range]
    by_cases he : j = p
    · subst j
      simp [spliceIncrements]
    · have hpos : 0 < j - p := by omega
      obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      simp only [hi, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
      simp [spliceIncrements, hp, he, show j - p - 1 = i by omega]

omit [IsProbabilityMeasure ν] in
/-- The non-condensation degrees are read from the suffix with an error bounded by the largest
degree before the large jump and the increment-to-degree correction. -/
theorem degreeVector_splice {n p h k : ℕ}
    (hn : 0 < n) {K : ℝ≥0} (hh : (h : ℝ) / n ≤ K)
    {α β : Increments} {x : ℤ} {δ : ℝ}
    (hA : 0 < a n) (hδ : 0 ≤ δ)
    (hα : ∀ j < p, -1 ≤ α j) (hβ : ∀ j < h, -1 ≤ β j) (hx : -1 ≤ x)
    (hpre : ∀ j < p, ((α j : ℝ) + 1) / a n ≤ δ)
    (hmaxα : ∀ j < p, α j ≤ x) (hmaxβ : ∀ j < h, β j ≤ x)
    (hhit : ζ (spliceIncrements p α x β) = (p + 1 + h : ℕ)) :
    let t := firstPassagePlaneTree (spliceIncrements p α x β)
    (degreeVector a ν n k t).1 = ((x : ℝ) + 1) / |b ν a n| ∧
    ∀ i : Fin k, |(degreeVector a ν n k t).2 i -
      jumpRank i.val (cutPath K ((centeredWalkD n (a n) (b ν a n) β).restrict K)
        (gridTime hh))| ≤ δ + 1 / a n := by
  let t := firstPassagePlaneTree (spliceIncrements p α x β)
  let l := degreesOf α p
  let m := degreesOf β h
  let d := (x + 1).toNat
  have hskip (j : ℕ) (hj : j < p + 1 + h) : -1 ≤ spliceIncrements p α x β j := by
    by_cases hp : j < p
    · simpa [spliceIncrements, hp] using hα j hp
    · by_cases he : j = p
      · subst j
        simpa [spliceIncrements] using hx
      · simpa [spliceIncrements, hp, he, show j - (p + 1) = j - p - 1 by omega] using
          hβ (j - p - 1) (by omega)
  have heq : t.degrees = l ++ d :: m :=
    (degrees_firstPassage hhit hskip).trans (degreeWord_splice p h α β x)
  have hperm : t.degrees.Perm (d :: (l ++ m)) := by
    rw [heq]
    exact List.perm_middle
  have hmax : ∀ z ∈ l ++ m, z ≤ d := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
      exact Int.toNat_le_toNat (add_le_add_left (hmaxα j (List.mem_range.mp hj)) _)
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
      exact Int.toNat_le_toNat (add_le_add_left (hmaxβ j (List.mem_range.mp hj)) _)
  have hdl : (d : ℝ) = (x : ℝ) + 1 := by
    dsimp [d]
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ x + 1 by omega)
  refine ⟨?_, ?_⟩
  · change (Δ t : ℝ) / |b ν a n| = _
    rw [maxDegree_of_degrees_perm t _ d hperm hmax, hdl]
  · intro i
    have hl (z : ℕ) (hz : z ∈ l) : (z : ℝ) / a n ≤ δ := by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
      have hh := List.mem_range.mp hj
      have hc : (((α j + 1).toNat : ℕ) : ℝ) = (α j : ℝ) + 1 := by
        exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ α j + 1 by linarith [hα j hh])
      rw [hc]
      exact hpre j hh
    have hs := sorted_cons_of_max t.degrees (l ++ m) d hperm hmax
    change |(rankedDegree t (i.val + 1) : ℝ) / a n - _| ≤ _
    rw [rankedDegree, hs, List.getElem?_cons_succ, ← rank_degrees _ hA,
      jumpRank_cutPath_gridTime hn hh]
    have hlen : m.length = h := by simp [m, degreesOf]
    let e := finCongr hlen
    let V (j : Fin m.length) := (m[j.val] : ℝ) / a n
    let U (j : Fin h) := (β j.val : ℝ) / a n
    have hv (j : Fin m.length) : V j = U (e j) + 1 / a n := by
      have hj : j.val < h := by have := j.isLt; omega
      have hc : (((β j.val + 1).toNat : ℕ) : ℝ) = (β j.val : ℝ) + 1 := by
        exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ β j.val + 1 by linarith [hβ j.val hj])
      change ((degreesOf β h)[j.val] : ℝ) / a n = (β j.val : ℝ) / a n + 1 / a n
      simp only [degreesOf, List.getElem_map, List.getElem_range]
      rw [hc, add_div]
    have hVM := rank_le_add_of_embedding (v := V) (w := U) (Set.finite_range _).bddAbove i.val
      (by positivity : 0 ≤ 1 / a n) e.toEmbedding (fun j => (hv j).le)
    have hUM := rank_le_add_of_embedding (v := U) (w := V) (Set.finite_range _).bddAbove i.val
      (show (0 : ℝ) ≤ 0 from le_rfl) e.symm.toEmbedding (fun j => by
        change U j ≤ V (e.symm j) + 0
        rw [add_zero, hv, Equiv.apply_symm_apply]
        exact le_add_of_nonneg_right (by positivity))
    have hb := rank_append_bounds l m hδ hl i.val
    change rank V i.val ≤ rank U i.val + 1 / a n at hVM
    change rank U i.val ≤ rank V i.val + 0 at hUM
    change rank V i.val ≤ _ ∧ _ ≤ rank V i.val + δ at hb
    rw [abs_le]
    constructor <;> linarith [hb.1, hb.2, hVM, hUM, show 0 ≤ 1 / a n by positivity]

end Theorem6
end CriticalCauchyCondensation

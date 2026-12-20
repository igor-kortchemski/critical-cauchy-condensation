module

public import CriticalCauchyCondensation.Proofs.Lemma17
public import CriticalCauchyCondensation.Proofs.CauchyFunctionalLimit
public import BGW.LocallyFinite.MaximumDeletionTV

/-!
# Proof of Proposition 20

The finite exchangeability argument and the ordered-deletion estimate are supplied by
`BGW.LocallyFinite.MaximumDeletionTV`.  This module identifies its count-bridge law with the
conditioned infinite walk from `Defs.lean`.
-/

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccProposition20ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccProposition20GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccProposition20MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Proposition20

open BGW.LocallyFinite BGW.Probability.WordStatistics

/-- Extend a finite integer prefix by zero. -/
private def extendPrefix {n : ℕ} (x : Fin n → ℤ) : Increments :=
  fun j => if h : j < n then x ⟨j, h⟩ else 0

private theorem extendPrefix_apply {n : ℕ} (x : Fin n → ℤ) {j : ℕ} (hj : j < n) :
    extendPrefix x j = x ⟨j, hj⟩ := by
  simp [extendPrefix, hj]

private theorem extendPrefix_prefix_apply {n : ℕ} (ω : Increments) {j : ℕ} (hj : j < n) :
    extendPrefix (fun i : Fin n => ω i) j = ω j := by
  simp [extendPrefix, hj]

/-- The first-maximum statistic depends only on the first `n` coordinates. -/
private theorem firstMaxJump_prefix (n : ℕ) (ω : Increments) :
    firstMaxJump n (extendPrefix (fun i : Fin n => ω i)) = firstMaxJump n ω := by
  unfold firstMaxJump
  apply congrArg sInf
  ext j
  simp only [Set.mem_ofPred_eq]
  by_cases hj : j < n
  · simp only [hj, true_and]
    constructor
    · intro h i hi
      rw [← extendPrefix_prefix_apply ω hj, ← extendPrefix_prefix_apply ω hi]
      exact h i hi
    · intro h i hi
      rw [extendPrefix_prefix_apply ω hj, extendPrefix_prefix_apply ω hi]
      exact h i hi
  · simp [hj]

private theorem firstMaxJump_eq {n v : ℕ} {u : Increments} (hv : v < n)
    (hmax : ∀ i < n, u i ≤ u v) (hbefore : ∀ i < v, u i < u v) :
    firstMaxJump n u = v := by
  have hmem : v ∈ {j | j < n ∧ ∀ i < n, u i ≤ u j} := ⟨hv, hmax⟩
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_of_not_gt
  intro hlt
  have hs := Nat.sInf_mem ⟨v, hmem⟩
  exact (not_lt_of_ge (hs.2 v hv)) (hbefore _ hlt)

/-- The finite form of ordered first-maximum deletion. -/
private def finiteDeleteMax (n : ℕ) (x : Fin n → ℤ) : Fin (n - 1) → ℤ :=
  deleteMax n (extendPrefix x)

private theorem finiteDeleteMax_comp_prefix (n : ℕ) :
    finiteDeleteMax n ∘ (fun (ω : Increments) (i : Fin n) => ω i) = deleteMax n := by
  funext ω i
  simp only [Function.comp_apply, finiteDeleteMax, deleteMax, firstMaxJump_prefix]
  split_ifs with hi
  · exact extendPrefix_prefix_apply ω (by omega)
  · exact extendPrefix_prefix_apply ω (by omega)

private theorem getD_ofFn_apply {n : ℕ} (ω : Fin n → ℕ) (j : Fin n) :
    (List.ofFn ω).getD j 0 = ω j := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

/-- Convert a count vector to its increment vector. -/
private def countSteps {n : ℕ} (ω : Fin n → ℕ) : Fin n → ℤ :=
  fun i => (ω i : ℤ) - 1

private theorem firstMaxJump_countSteps {m : ℕ} (ω : Fin (m + 1) → ℕ) :
    firstMaxJump (m + 1) (extendPrefix (countSteps ω)) =
      BGW.LocallyFinite.firstMaxIndex (List.ofFn ω) := by
  let ds := List.ofFn ω
  let M := listMaxDegree ds
  have hne : ds ≠ [] := by simp [ds]
  have hMmem : M ∈ ds := listMaxDegree_mem hne
  have hk : ds.idxOf M < m + 1 := by simpa [ds] using List.idxOf_lt_length_of_mem hMmem
  let k : Fin (m + 1) := ⟨ds.idxOf M, hk⟩
  have hkM : ω k = M := by
    have hlen : ds.length = m + 1 := by simp [ds]
    have h := List.getElem_idxOf (xs := ds) (x := M) (hlen ▸ hk)
    simpa only [k, ds, List.getElem_ofFn] using h
  have hmax (j : Fin (m + 1)) : ω j ≤ M := by
    dsimp [M]
    apply Finset.le_sup (f := id)
    exact List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
  have hbefore (j : Fin (m + 1)) (hjk : j < k) : ω j < M := by
    refine lt_of_le_of_ne (hmax j) ?_
    intro heq
    have htake : M ∈ ds.take k := by
      rw [List.mem_take_iff_getElem]
      refine ⟨j.val, ?_, ?_⟩
      · simp only [ds, List.length_ofFn]
        omega
      · simpa only [List.getElem_take, List.getElem_ofFn, ds] using heq
    have hlt := (List.mem_take_iff_idxOf_lt hMmem).mp htake
    exact Nat.lt_irrefl k.val hlt
  change firstMaxJump (m + 1) (extendPrefix (countSteps ω)) = k.val
  apply firstMaxJump_eq hk
  · intro i hi
    rw [extendPrefix_apply _ hi, extendPrefix_apply _ hk]
    have hle : ω ⟨i, hi⟩ ≤ ω k := by
      rw [hkM]
      exact hmax _
    exact Int.sub_le_sub_right (by exact_mod_cast hle) 1
  · intro i hi
    rw [extendPrefix_apply _ (hi.trans hk), extendPrefix_apply _ hk]
    have hlt : ω ⟨i, hi.trans hk⟩ < ω k := by
      rw [hkM]
      exact hbefore ⟨i, hi.trans hk⟩ hi
    exact Int.sub_lt_sub_right (by exact_mod_cast hlt) 1

private theorem getD_delete_split (pre post : List ℕ) (M : ℕ) (i : ℕ) :
    (pre ++ M :: post).getD (if i < pre.length then i else i + 1) 0 =
      (pre ++ post).getD i 0 := by
  by_cases hi : i < pre.length
  · simp only [hi, ite_true]
    rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ hi]
  · simp only [hi, ite_false]
    have hle : pre.length ≤ i := Nat.le_of_not_gt hi
    rw [List.getD_append_right _ _ _ _ (hle.trans (Nat.le_add_right i 1)),
      List.getD_append_right _ _ _ _ hle]
    have hsub : i + 1 - pre.length = i - pre.length + 1 := by omega
    rw [hsub]
    cases i - pre.length <;> simp

/-- Ordered deletion agrees with the count-vector deletion interface. -/
private theorem finiteDeleteMax_countSteps {m : ℕ} (ω : Fin (m + 1) → ℕ) :
    finiteDeleteMax (m + 1) (countSteps ω) = deletedIncrements (m + 1) ω := by
  let ds := List.ofFn ω
  let M := listMaxDegree ds
  have hne : ds ≠ [] := by simp [ds]
  obtain ⟨pre, post, hpre, hds, hdel⟩ := deleteMaxCounts_first hne
  have hk : ds.idxOf M = pre.length := by
    rw [hds, List.idxOf_append_of_notMem hpre]
    simp
  funext i
  change extendPrefix (countSteps ω)
    (if i.val < firstMaxJump (m + 1) (extendPrefix (countSteps ω)) then i.val else i.val + 1) = _
  rw [firstMaxJump_countSteps]
  change extendPrefix (countSteps ω)
    (if i.val < ds.idxOf M then i.val else i.val + 1) = _
  have hi : (if i.val < ds.idxOf M then i.val else i.val + 1) < m + 1 := by
    split_ifs <;> omega
  rw [extendPrefix_apply _ hi]
  change (((ω ⟨if i.val < ds.idxOf M then i.val else i.val + 1, hi⟩ : ℕ) : ℤ) - 1) = _
  have horig : (List.ofFn ω).getD
      (if i.val < ds.idxOf M then i.val else i.val + 1) 0 =
        ω ⟨if i.val < ds.idxOf M then i.val else i.val + 1, hi⟩ :=
    getD_ofFn_apply ω ⟨if i.val < ds.idxOf M then i.val else i.val + 1, hi⟩
  rw [← horig]
  change (((List.ofFn ω).getD _ 0 : ℤ) - 1) =
    (deletedMaximumWord (List.ofFn ω)).getD i 0
  have hiDel : i.val < (deleteMaxCounts (List.ofFn ω)).length := by
    have hlen : (deleteMaxCounts (List.ofFn ω)).length = m := by
      simpa using length_deleteMaxCounts (ds := List.ofFn ω) (by simp)
    rw [hlen]
    exact i.isLt
  have hdelGet : (deletedMaximumWord (List.ofFn ω)).getD i 0 =
      (((deleteMaxCounts (List.ofFn ω)).getD i 0 : ℕ) : ℤ) - 1 := by
    rw [deletedMaximumWord, List.getD_eq_getElem _ _ (by simpa using hiDel),
      List.getElem_map, ← List.getD_eq_getElem _ _ hiDel]
  rw [hdelGet]
  change (((ds.getD _ 0 : ℤ) - 1)) = (((deleteMaxCounts ds).getD i 0 : ℤ) - 1)
  rw [hk, hdel, hds]
  exact congrArg (fun z : ℕ => (z : ℤ) - 1) (getD_delete_split pre post M i)


private theorem walkLaw_map_prefix (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) :
    (walkLaw ν).map (fun (ω : Increments) (i : Fin n) => ω i) =
      Measure.pi (fun _ : Fin n => ν) := by
  exact (Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective).trans
    (Measure.infinitePi_eq_pi _)

omit [IsProbabilityMeasure ν] in
private theorem pi_countSteps (η : PMF ℕ) (hstep : stepLaw η = ν) (n : ℕ) :
    (Measure.pi fun _ : Fin n => η.toMeasure).map countSteps =
      Measure.pi (fun _ : Fin n => ν) := by
  apply (Measure.pi_map_pi (μ := fun _ : Fin n => η.toMeasure)
    (f := fun _ : Fin n => fun k : ℕ => (k : ℤ) - 1)
    (fun _ => (measurable_of_countable _).aemeasurable)).trans
  congr 1
  funext i
  exact hstep

private theorem countSteps_sum {n : ℕ} (ω : Fin n → ℕ) :
    (∑ i, countSteps ω i) = ((∑ i, ω i : ℕ) : ℤ) - n := by
  calc
    (∑ i, countSteps ω i) = (stepWord ω).sum := by
      rw [stepWord, List.sum_ofFn]
      rfl
    _ = ((List.ofFn ω).map (fun d : ℕ => (d : ℤ) - 1)).sum := by
      simp [stepWord, Function.comp_def]
    _ = ((List.ofFn ω).sum : ℤ) - (List.ofFn ω).length := by
      rw [sum_count_increments]
    _ = _ := by simp [List.sum_ofFn]

private theorem countSteps_preimage (n : ℕ) :
    countSteps ⁻¹' {x : Fin n → ℤ | ∑ i, x i = -1} = BGW.countBridges n := by
  ext ω
  change (∑ i, countSteps ω i) = -1 ↔ (∑ i, ω i) + 1 = n
  rw [countSteps_sum]
  omega

private theorem prefix_bridge_preimage (n : ℕ) :
    (fun (ω : Increments) (i : Fin n) => ω i) ⁻¹'
      {x : Fin n → ℤ | ∑ i, x i = -1} = {ω | W ω n = -1} := by
  ext ω
  change (∑ i : Fin n, ω i) = -1 ↔ W ω n = -1
  rw [Fin.sum_univ_eq_sum_range]
  rfl

private theorem cond_map_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) (f : α → β) (hf : Measurable f) (B : Set β) (hB : MeasurableSet B) :
    (P.map f)[|B] = (P[|f ⁻¹' B]).map f := by
  ext A hA
  rw [cond_apply hB, Measure.map_apply hf hA, cond_apply (hB.preimage hf),
    Measure.map_apply hf hB, Measure.map_apply hf (hB.inter hA), Set.preimage_inter]

private theorem bridge_map_prefix (η : PMF ℕ) (hstep : stepLaw η = ν) (n : ℕ) :
    (bridgeLaw ν n).map (fun (ω : Increments) (i : Fin n) => ω i) =
      (bridgeCountsLaw η.toMeasure n).map countSteps := by
  let E : Set (Fin n → ℤ) := {x | ∑ i, x i = -1}
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  rw [bridgeLaw, ← prefix_bridge_preimage n,
    ← cond_map_preimage (walkLaw ν) (fun (ω : Increments) (i : Fin n) => ω i)
      (by fun_prop) E hE,
    walkLaw_map_prefix, ← pi_countSteps η hstep n,
    cond_map_preimage (Measure.pi fun _ : Fin n => η.toMeasure) countSteps
      (measurable_of_countable _) E hE,
    countSteps_preimage]
  rfl

private theorem incrementLaw_stepLaw (η : PMF ℕ) :
    incrementLaw η.toMeasure = stepLaw η := rfl

private theorem deleted_bridge_eq_counts (η : PMF ℕ) (hstep : stepLaw η = ν)
    {n : ℕ} (hn : n ≠ 0) :
    (bridgeLaw ν n).map (deleteMax n) =
      (bridgeCountsLaw η.toMeasure n).map (deletedIncrements n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hsteps : finiteDeleteMax (m + 1) ∘ countSteps = deletedIncrements (m + 1) := by
    funext ω
    exact finiteDeleteMax_countSteps ω
  rw [← finiteDeleteMax_comp_prefix (m + 1),
    ← Measure.map_map (measurable_of_countable _) (by fun_prop),
    bridge_map_prefix η hstep, Measure.map_map (measurable_of_countable _)
      (measurable_of_countable _), hsteps]

private theorem walk_residual_eq_pi (η : PMF ℕ) (hstep : stepLaw η = ν) (n : ℕ) :
    (walkLaw ν).map (fun (ω : Increments) (i : Fin n) => ω i) =
      Measure.pi (fun _ : Fin n => incrementLaw η.toMeasure) := by
  rw [walkLaw_map_prefix, incrementLaw_stepLaw, hstep]

end Proposition20

/-- Proposition 20 (`prop:dTV1`). -/
theorem proposition20_deleted_bridge_proof (hν : HXLoc ν L) :
    Tendsto (fun n : ℕ => tvDist ((bridgeLaw ν n).map (deleteMax n))
      ((walkLaw ν).map (fun ω (i : Fin (n - 1)) => ω i))) atTop (𝓝 0) := by
  let η := Lemma17.offspring17 ν
  have hstep : stepLaw η = ν := Lemma17.offspring17_stepLaw hν.skipFree
  have hinc : BGW.Probability.WordStatistics.incrementLaw η.toMeasure = ν :=
    (Proposition20.incrementLaw_stepLaw η).trans hstep
  have hlocal : Tendsto (fun k : ℕ => ν.real {z : ℤ | z = (k : ℤ)} /
      (L k / (k : ℝ) ^ 2)) atTop (𝓝 1) := by
    simpa only [Asymptotic, Set.ofPred_eq_eq_singleton] using hν.localMass
  have hX : HX ν L := ⟨hν.skipFree, hν.integrable, hν.centered, hν.slow,
    nonstrictTail_div_local_tendsto_one ν hν.slow.pos hν.slow.measurable
      hν.slow.variation hlocal⟩
  have hs : IsIndexOneStepLaw ν := CauchyFunctionalLimit.indexOneStepLaw hX
  have ha : IsNorming ν (canonicalA ν) := tendsto_mul_tail_tailQuantile ν hs
  have hcount := BGW.LocallyFinite.cauchyBridge_deletedMaximum_tv
    (μ := η.toMeasure) (hinc ▸ hs) hν.slow.pos hν.slow.measurable hν.slow.variation
    (hinc.symm ▸ hlocal) (a := canonicalA ν) (hinc.symm ▸ ha) (hinc.symm ▸ hν.centered)
  have hdel : ∀ τ : ℝ, 0 < τ → ∀ᶠ n : ℕ in atTop, n ≠ 0 →
      tvDist ((bridgeLaw ν n).map (deleteMax n))
        ((walkLaw ν).map (fun ω (i : Fin (n - 1)) => ω i)) ≤ τ := by
    intro τ hτ
    have hbase := hcount τ hτ
    filter_upwards [hbase] with n hn hn0
    rw [Proposition20.deleted_bridge_eq_counts η hstep hn0,
      Proposition20.walk_residual_eq_pi η hstep]
    exact hn hn0
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hdel (ε / 2) (half_pos hε), eventually_gt_atTop 0] with n hn hn0
  specialize hn hn0.ne'
  have hdist : dist (tvDist ((bridgeLaw ν n).map (deleteMax n))
      ((walkLaw ν).map (fun ω (i : Fin (n - 1)) => ω i))) 0 ≤ ε / 2 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] using hn
  exact hdist.trans_lt (half_lt_self hε)

end CriticalCauchyCondensation

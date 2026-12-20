module

public import CriticalCauchyCondensation.Proofs.Theorem21
public import CriticalCauchyCondensation.Proofs.Corollary22
public import CriticalCauchyCondensation.Proofs.Measurability
public import BGW.StableTrees.DiscreteBridgeBasic
public import BGW.LocallyFinite.ExcursionLaw
public import BGW.LocallyFinite.NongenericAttachedIndependenceAuxTransfer

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccCorollary25TransferListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccCorollary25TransferGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccCorollary25TransferMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation
namespace Corollary25

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

open BGW.StableTrees.DiscreteBridge (rotateVec)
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

/-- Convert a count vector to its increment vector. -/
private def countSteps {n : ℕ} (ω : Fin n → ℕ) : Fin n → ℤ :=
  fun i => (ω i : ℤ) - 1

/-- The path of a finite word. -/
private def wordPath (n : ℕ) (x : List ℤ) : Fin (n + 1) → ℤ :=
  fun i => (x.take i).sum

private theorem sum_take_ofFn {n : ℕ} (y : Fin n → ℤ) (k : ℕ) :
    ((List.ofFn y).take k).sum =
      ∑ i ∈ Finset.range k, if h : i < n then y ⟨i, h⟩ else 0 := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
      rw [← Fin.cons_self_tail y]
      cases k with
      | zero => simp
      | succ k =>
          simp only [List.ofFn_cons, List.take_succ_cons, List.sum_cons,
            Finset.sum_range_succ']
          rw [ih, add_comm (y 0)]
          apply congrArg₂ (· + ·)
          · apply Finset.sum_congr rfl
            intro i hi
            by_cases hi' : i < n
            · simp only [Nat.add_lt_add_iff_right, dite_eq_left hi']
              have hind : (⟨i + 1, by omega⟩ : Fin (n + 1)) =
                  (⟨i, hi'⟩ : Fin n).succ := by rfl
              simp only [hind, Fin.cons_succ]
            · simp only [Nat.add_lt_add_iff_right, dite_eq_right hi']
          · simp

private theorem wordPath_prefix {n : ℕ} (ω : Increments) (i : Fin (n + 1)) :
    wordPath n (List.ofFn (fun j : Fin n => ω j)) i = W ω i := by
  rw [wordPath, sum_take_ofFn]
  change _ = ∑ j ∈ Finset.range (i : ℕ), ω j
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j < (i : ℕ) := Finset.mem_range.mp hj
  have hjn : j < n := by omega
  simp [hjn]

/-- First maximum increment of the finite differences of a path. -/
private def pathMaxIndex {n : ℕ} (p : Fin (n + 1) → ℤ) : ℕ :=
  firstMaxJump n (extendPrefix (fun i : Fin n => p i.succ - p i.castSucc))

private theorem pathMaxIndex_wordPath {n : ℕ} (x : Fin n → ℤ) :
    pathMaxIndex (wordPath n (List.ofFn x)) = firstMaxJump n (extendPrefix x) := by
  unfold pathMaxIndex
  have h : (fun i : Fin n =>
      (wordPath n (List.ofFn x)) i.succ - (wordPath n (List.ofFn x)) i.castSucc) = x := by
    funext j
    change ((List.ofFn x).take (j + 1)).sum - ((List.ofFn x).take j).sum = x j
    rw [List.sum_take_succ _ _ (by simp)]
    simp
  rw [h]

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

private theorem pathMaxIndex_walk (n : ℕ) (ω : Increments) :
    pathMaxIndex (fun i : Fin (n + 1) => W ω i) = firstMaxJump n ω := by
  calc
    _ = pathMaxIndex (wordPath n (List.ofFn (fun j : Fin n => ω j))) := by
      congr 1
      funext i
      exact (wordPath_prefix ω i).symm
    _ = _ := by rw [pathMaxIndex_wordPath, firstMaxJump_prefix]

private theorem pathMaxIndex_Z (n : ℕ) (ω : Increments) :
    pathMaxIndex (fun i : Fin (n + 1) => Z n ω i) = Vz n ω :=
  pathMaxIndex_walk n (zIncrements n ω)

private theorem firstMaxJump_eq {n v : ℕ} {u : Increments} (hv : v < n)
    (hmax : ∀ i < n, u i ≤ u v) (hbefore : ∀ i < v, u i < u v) :
    firstMaxJump n u = v := by
  have hmem : v ∈ {j | j < n ∧ ∀ i < n, u i ≤ u j} := ⟨hv, hmax⟩
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_of_not_gt
  intro hlt
  have hs := Nat.sInf_mem ⟨v, hmem⟩
  exact (not_lt_of_ge (hs.2 v hv)) (hbefore _ hlt)

/-- Adapted from the finite first-maximum argument in `Proposition20`. -/
private theorem firstMaxJump_countSteps {n : ℕ} (ω : Fin n → ℕ) :
    firstMaxJump n (extendPrefix (countSteps ω)) = firstMaxIndex (List.ofFn ω) := by
  by_cases hn : n = 0
  · subst n
    simp [firstMaxJump, firstMaxIndex]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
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

private theorem pathMaxIndex_countSteps {n : ℕ} (ω : Fin n → ℕ) :
    pathMaxIndex (wordPath n (List.ofFn (countSteps ω))) = firstMaxIndex (List.ofFn ω) := by
  rw [pathMaxIndex_wordPath, firstMaxJump_countSteps]

private theorem walkPath_extendPrefix {n : ℕ} (x : Fin n → ℤ) {k : ℕ} (hk : k ≤ n) :
    W (extendPrefix x) k = ((List.ofFn x).take k).sum := by
  change (∑ j ∈ Finset.range k, extendPrefix x j) = _
  rw [sum_take_ofFn]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j < k := Finset.mem_range.mp hj
  have hjn : j < n := by omega
  simp [extendPrefix, hjn]

private theorem walkHitting_eq_iff {ω : Increments} {n : ℕ} (hn : 1 ≤ n) :
    walkHitting ω = n ↔ ω ∈ prefixEvent n ∧ W ω n < 0 := by
  constructor
  · intro hk
    have htop : walkHitting ω ≠ ⊤ := by rw [hk]; exact ENat.natCast_ne_top n
    have hneg := hittingAfter_mem_set_of_ne_top
      (u := fun k (ω : ℕ → ℤ) => walkPath ω k) (s := Set.Iio 0) (n := 1) htop
    have hp : ω ∈ prefixEvent n := by
      rw [prefixEvent_eq_le_walkHitting]
      change (n : ℕ∞) ≤ walkHitting ω
      rw [hk]
    refine ⟨hp, ?_⟩
    change walkPath ω (walkHitting ω).untopA < 0 at hneg
    simpa [hk] using hneg
  · rintro ⟨hp, hneg⟩
    have hge : (n : ℕ∞) ≤ walkHitting ω := by
      change ω ∈ {ω | (n : ℕ∞) ≤ walkHitting ω}
      exact (congrArg (fun s : Set Increments => ω ∈ s)
        (prefixEvent_eq_le_walkHitting n)).mp hp
    have hle : walkHitting ω ≤ (n : ℕ∞) := by
      apply hittingAfter_le_of_mem (u := fun k (ω : ℕ → ℤ) => walkPath ω k)
        (s := Set.Iio 0) (n := 1)
      · exact_mod_cast hn
      · exact hneg
    exact le_antisymm hle hge

private theorem walkHitting_eq_of_agree {ω ξ : Increments} {n : ℕ}
    (h : ∀ i < n, ω i = ξ i) : walkHitting ω = n ↔ walkHitting ξ = n := by
  have hW (k : ℕ) (hk : k ≤ n) : W ω k = W ξ k := by
    apply Finset.sum_congr rfl
    intro i hi
    exact h i (by have := Finset.mem_range.mp hi; omega)
  by_cases hn0 : n = 0
  · subst n
    constructor <;> intro hk
    · have h1 := le_hittingAfter (u := fun k (ω : ℕ → ℤ) => walkPath ω k)
        (s := Set.Iio 0) (n := 1) ω
      change 1 ≤ walkHitting ω at h1
      rw [hk] at h1
      norm_num at h1
    · have h1 := le_hittingAfter (u := fun k (ω : ℕ → ℤ) => walkPath ω k)
        (s := Set.Iio 0) (n := 1) ξ
      change 1 ≤ walkHitting ξ at h1
      rw [hk] at h1
      norm_num at h1
  · have hn : 1 ≤ n := by omega
    rw [walkHitting_eq_iff hn, walkHitting_eq_iff hn]
    constructor <;> rintro ⟨hp, hneg⟩
    · refine ⟨fun k hk => ?_, ?_⟩
      · change 0 ≤ W ξ k
        rw [← hW k hk.le]
        exact hp k hk
      · rw [← hW n le_rfl]
        exact hneg
    · refine ⟨fun k hk => ?_, ?_⟩
      · change 0 ≤ W ω k
        rw [hW k hk.le]
        exact hp k hk
      · rw [hW n le_rfl]
        exact hneg

private theorem isTreeExcursion_ofFn_iff_walkHitting {n : ℕ} (x : Fin n → ℤ)
    (hlower : ∀ i, -1 ≤ x i) :
    IsTreeExcursion (List.ofFn x) ↔ walkHitting (extendPrefix x) = n := by
  constructor
  · intro hx
    have hn : 1 ≤ n := by
      by_contra! hn
      have hn0 : n = 0 := by omega
      subst n
      simpa using hx.2.1
    rw [walkHitting_eq_iff hn]
    refine ⟨fun k hk => ?_, ?_⟩
    · change 0 ≤ W (extendPrefix x) k
      rw [walkPath_extendPrefix x hk.le]
      exact hx.2.2 k (by simpa using hk)
    · rw [walkPath_extendPrefix x le_rfl, List.take_of_length_le (by simp), hx.2.1]
      decide
  · intro hk
    have hn : 1 ≤ n := by
      have h1 := le_hittingAfter (u := fun k (ω : ℕ → ℤ) => walkPath ω k)
        (s := Set.Iio 0) (n := 1) (extendPrefix x)
      change 1 ≤ walkHitting (extendPrefix x) at h1
      rw [hk] at h1
      exact_mod_cast h1
    have hp : extendPrefix x ∈ prefixEvent n := by
      rw [prefixEvent_eq_le_walkHitting]
      change (n : ℕ∞) ≤ walkHitting (extendPrefix x)
      rw [hk]
    have htop : walkHitting (extendPrefix x) ≠ ⊤ := by
      rw [hk]
      exact ENat.natCast_ne_top n
    have hneg := hittingAfter_mem_set_of_ne_top
      (u := fun k (ω : ℕ → ℤ) => walkPath ω k) (s := Set.Iio 0) (n := 1) htop
    have hlast : W (extendPrefix x) (n - 1) + extendPrefix x (n - 1) = -1 := by
      have hprev : 0 ≤ W (extendPrefix x) (n - 1) := hp (n - 1) (by omega)
      have hnonpos : W (extendPrefix x) n < 0 := by
        change walkPath (extendPrefix x) (walkHitting (extendPrefix x)).untopA < 0 at hneg
        simpa [hk] using hneg
      have hskip := hlower ⟨n - 1, by omega⟩
      have hs := walkPath_succ (extendPrefix x) (n - 1)
      have hna : n - 1 + 1 = n := by omega
      rw [hna] at hs
      change W (extendPrefix x) n = W (extendPrefix x) (n - 1) + extendPrefix x (n - 1) at hs
      rw [← extendPrefix_apply x (show n - 1 < n by omega)] at hskip
      omega
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      rw [List.mem_ofFn] at hz
      obtain ⟨i, rfl⟩ := hz
      exact hlower i
    · have hWalk : W (extendPrefix x) n = (List.ofFn x).sum := by
        rw [walkPath_extendPrefix x le_rfl]
        exact congrArg List.sum (List.take_of_length_le (by simp))
      rw [← hWalk]
      have hs := walkPath_succ (extendPrefix x) (n - 1)
      have hna : n - 1 + 1 = n := by omega
      rw [hna] at hs
      change W (extendPrefix x) n = W (extendPrefix x) (n - 1) + extendPrefix x (n - 1) at hs
      rw [hs]
      exact hlast
    · intro k hk'
      have hkn : k < n := by simpa using hk'
      rw [← walkPath_extendPrefix x hkn.le]
      exact hp k hkn

/-- The finite hitting event used to translate conditional walk laws. -/
private def finiteExcursionEvent (n : ℕ) : Set (Fin n → ℤ) :=
  {x | walkHitting (extendPrefix x) = n}

private theorem prefix_excursion_preimage (n : ℕ) :
    (fun (ω : Increments) (i : Fin n) => ω i) ⁻¹' finiteExcursionEvent n =
      {ω | ζ ω = n} := by
  ext ω
  exact walkHitting_eq_of_agree (fun i hi => extendPrefix_prefix_apply ω hi)

private theorem countSteps_preimage_excursion (n : ℕ) :
    countSteps ⁻¹' finiteExcursionEvent n = countExcursions n := by
  ext ω
  change walkHitting (extendPrefix (countSteps ω)) = n ↔ IsTreeExcursion (stepWord ω)
  rw [← isTreeExcursion_ofFn_iff_walkHitting (countSteps ω)
    (fun i => by dsimp [countSteps]; omega)]
  rfl

private theorem pi_countSteps (μ : PMF ℕ) (n : ℕ) :
    (Measure.pi fun _ : Fin n => μ.toMeasure).map countSteps =
      Measure.pi (fun _ : Fin n => stepLaw μ) := by
  apply (Measure.pi_map_pi (μ := fun _ : Fin n => μ.toMeasure)
    (f := fun _ : Fin n => fun k : ℕ => (k : ℤ) - 1)
    (fun _ => (measurable_of_countable _).aemeasurable)).trans
  congr 1

private theorem cond_map_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) (f : α → β) (hf : Measurable f) (B : Set β) (hB : MeasurableSet B) :
    (P.map f)[|B] = (P[|f ⁻¹' B]).map f := by
  ext A hA
  rw [cond_apply hB, Measure.map_apply hf hA, cond_apply (hB.preimage hf),
    Measure.map_apply hf hB, Measure.map_apply hf (hB.inter hA), Set.preimage_inter]

private theorem walkLaw_map_prefix (n : ℕ) :
    (walkLaw ν).map (fun (ω : Increments) (i : Fin n) => ω i) =
      Measure.pi (fun _ : Fin n => ν) :=
  (Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective).trans
    (Measure.infinitePi_eq_pi _)

/-- The exact-size tree offspring vector has the excursion-conditioned product law. -/
private theorem treeExact_map_counts (μ : PMF ℕ) (n : ℕ) :
    (treeExact μ n).map (fun t => countsOfWord n t.increments) =
      (Measure.pi fun _ : Fin n => μ.toMeasure)[|countExcursions n] := by
  ext A hA
  rw [Measure.map_apply (measurable_of_countable _) hA,
    BGW.cond_pi_countExcursions_apply_eq_tsum]
  change (LocallyFinite.sizeConditionedPlaneTreeLaw μ.toMeasure n)
    ((fun t => countsOfWord n t.increments) ⁻¹' A) = _
  rw [LocallyFinite.sizeConditionedPlaneTreeLaw,
    Measure.sum_apply _ ((measurable_of_countable _) hA)]
  apply tsum_congr
  intro t
  by_cases ht : countsOfWord n t.1.increments ∈ A <;>
    simp [Measure.dirac_apply' _ ((measurable_of_countable _) hA), ht]

private theorem excursion_map_prefix (μ : PMF ℕ) (n : ℕ) :
    (excursionLaw (stepLaw μ) n).map (fun (ω : Increments) (i : Fin n) => ω i) =
      ((Measure.pi fun _ : Fin n => μ.toMeasure)[|countExcursions n]).map countSteps := by
  rw [excursionLaw, ← prefix_excursion_preimage n,
    ← cond_map_preimage (walkLaw (stepLaw μ)) (fun (ω : Increments) (i : Fin n) => ω i)
      (by fun_prop) (finiteExcursionEvent n) MeasurableSet.of_discrete,
    walkLaw_map_prefix, ← pi_countSteps μ n,
    cond_map_preimage (Measure.pi fun _ : Fin n => μ.toMeasure) countSteps
      (measurable_of_countable _) (finiteExcursionEvent n) MeasurableSet.of_discrete,
    countSteps_preimage_excursion]

private theorem map_rotateVec (μ : PMF ℕ) (n : ℕ) :
    (bridgeCountsLaw μ.toMeasure n).map rotateVec =
      (Measure.pi fun _ : Fin n => μ.toMeasure)[|countExcursions n] := by
  by_cases h : Admissible μ n
  · exact DiscreteBridge.map_rotateVec_cond_countBridges h
  · have hzeroE := cond_pi_countExcursions_eq_zero μ.toMeasure (n := n) (not_ne_iff.mp h)
    have hmass : (Measure.pi fun _ : Fin n => μ.toMeasure) (countBridges n) = 0 := by
      by_contra hm
      exact h ((pi_countBridges_ne_zero_iff μ.toMeasure n).mp hm).2
    have hzeroB : bridgeCountsLaw μ.toMeasure n = 0 :=
      cond_eq_zero_of_meas_eq_zero hmass
    rw [hzeroB, hzeroE]
    simp

/-- On bridge counts, the Vervaat path is built from the rotated count vector. -/
private theorem countVervaatPath_eq {n : ℕ} (ω : Fin n → ℕ) (hω : ω ∈ countBridges n) :
    wordPath n ((stepWord ω).rotate (vervaatIndex (stepWord ω))) =
      wordPath n (List.ofFn (countSteps (rotateVec ω))) := by
  have hw := (stepWord_mem_bridgeWords_iff ω).mpr hω
  have hrot : stepWord (rotateVec ω) =
      (stepWord ω).rotate (vervaatIndex (stepWord ω)) :=
    stepWord_countsOfWord (by simp [stepWord])
      (fun j hj => hw.2.1 j (List.mem_rotate.mp hj))
  rw [← hrot]
  rfl

private theorem excursion_map_vervaat (μ : PMF ℕ) (n : ℕ) :
    (excursionLaw (stepLaw μ) n).map (fun ω (i : Fin (n + 1)) => W ω i) =
      (bridgeCountsLaw μ.toMeasure n).map
        (fun ω => wordPath n ((stepWord ω).rotate (vervaatIndex (stepWord ω)))) := by
  let p : (Fin n → ℤ) → (Fin (n + 1) → ℤ) := fun x => wordPath n (List.ofFn x)
  have hcomp : (fun (ω : Increments) (i : Fin (n + 1)) => W ω i) =
      p ∘ (fun ω (i : Fin n) => ω i) := by
    funext ω i
    exact (wordPath_prefix ω i).symm
  rw [hcomp, ← Measure.map_map (measurable_of_countable _) (by fun_prop),
    excursion_map_prefix μ n, Measure.map_map (measurable_of_countable _)
      (measurable_of_countable _)]
  calc
    _ = ((bridgeCountsLaw μ.toMeasure n).map rotateVec).map (p ∘ countSteps) := by
      rw [map_rotateVec]
    _ = (bridgeCountsLaw μ.toMeasure n).map ((p ∘ countSteps) ∘ rotateVec) := by
      rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    _ = _ := by
      apply Measure.map_congr
      exact ae_cond_of_forall_mem (Set.to_countable _).measurableSet
        (fun ω hω => (countVervaatPath_eq ω hω).symm)

private theorem treeExact_map_path (μ : PMF ℕ) (n : ℕ) :
    (treeExact μ n).map (fun t =>
      wordPath n (List.ofFn (countSteps (countsOfWord n t.increments)))) =
      (excursionLaw (stepLaw μ) n).map (fun ω (i : Fin (n + 1)) => W ω i) := by
  let p : (Fin n → ℤ) → (Fin (n + 1) → ℤ) := fun x => wordPath n (List.ofFn x)
  have hcomp : (fun t : PlaneTree =>
      wordPath n (List.ofFn (countSteps (countsOfWord n t.increments)))) =
      (p ∘ countSteps) ∘ (fun t => countsOfWord n t.increments) := rfl
  rw [excursion_map_vervaat, hcomp, ← Measure.map_map (measurable_of_countable _)
    (measurable_of_countable _), treeExact_map_counts]
  calc
    _ = ((bridgeCountsLaw μ.toMeasure n).map rotateVec).map (p ∘ countSteps) := by
      rw [map_rotateVec]
    _ = (bridgeCountsLaw μ.toMeasure n).map ((p ∘ countSteps) ∘ rotateVec) := by
      rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    _ = _ := by
      apply Measure.map_congr
      exact ae_cond_of_forall_mem (Set.to_countable _).measurableSet
        (fun ω hω => (countVervaatPath_eq ω hω).symm)

private theorem ustar_eq_firstMaxIndex (t : PlaneTree) :
    Ustar t = firstMaxIndex t.degrees := by
  let k := firstMaxIndex t.degrees
  have hne : t.degrees ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    have hpos := t.size_pos
    simp only [PlaneTree.length_degrees, List.length_nil] at hlen
    omega
  have hmem : t.maxDegree ∈ t.degrees := listMaxDegree_mem hne
  have hk : k < t.vertices.length := by
    rw [PlaneTree.length_vertices, ← PlaneTree.length_degrees]
    exact List.idxOf_lt_length_of_mem hmem
  have hv : t.vertices[k]'hk = t.maxDegreeVertex := by
    apply Option.some.inj
    exact (List.getElem?_eq_getElem hk).symm.trans
      (by simpa only [k] using t.maxDegreeVertex_eq_getElem?_firstMaxIndex)
  rw [Ustar, ← hv]
  exact (PlaneTree.nodup_vertices t).idxOf_getElem k hk

private theorem treeCounts_ofFn {n : ℕ} (t : PlaneTree) (ht : t.size = n) :
    List.ofFn (countsOfWord n t.increments) = t.degrees := by
  apply List.ext_getElem
  · simp [PlaneTree.length_degrees, ht]
  · intro i hi hi'
    have hin : i < t.increments.length := by simpa [PlaneTree.length_increments, ht] using hi'
    rw [List.getElem_ofFn]
    change ((t.increments[i]?.getD 0 + 1).toNat) = t.degrees[i]
    rw [List.getElem?_eq_getElem hin]
    simp only [Option.getD_some, PlaneTree.increments, List.getElem_map]
    omega

private theorem pathMaxIndex_treeCounts {n : ℕ} (t : PlaneTree) (ht : t.size = n) :
    pathMaxIndex (wordPath n (List.ofFn (countSteps (countsOfWord n t.increments)))) = Ustar t := by
  rw [pathMaxIndex_countSteps, treeCounts_ofFn t ht, ustar_eq_firstMaxIndex]

private theorem abs_measureReal_map_pathMax_le {n : ℕ} (P Q : Measure (Fin (n + 1) → ℤ))
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (A : Set ℕ) :
    |(P.map pathMaxIndex).real A - (Q.map pathMaxIndex).real A| ≤ tvDist P Q := by
  let B : Set (Fin (n + 1) → ℤ) := (pathMaxIndex (n := n)) ⁻¹' A
  have hB : MeasurableSet B := MeasurableSet.of_discrete
  let V := P.toSignedMeasure - Q.toSignedMeasure
  have hv : ENNReal.ofReal |P.real B - Q.real B| ≤ etvDist P Q := by
    rw [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist]
    change _ ≤ V.variation Set.univ
    rw [← Measure.toSignedMeasure_sub_apply hB, ← Real.enorm_eq_ofReal_abs]
    exact (V.enorm_measure_le_variation B).trans (measure_mono (Set.subset_univ B))
  have hv' := ENNReal.toReal_mono (etvDist_ne_top P Q) hv
  rw [ENNReal.toReal_ofReal (abs_nonneg _), ← tvDist] at hv'
  rw [Measure.real, Measure.real,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  exact hv' 

open BGW.LocallyFinite in
private theorem treeExact_ae_size (μ : PMF ℕ) (n : ℕ) :
    ∀ᵐ t ∂treeExact μ n, t.size = n := by
  change ∀ᵐ t ∂sizeConditionedPlaneTreeLaw μ.toMeasure n, t.size = n
  rw [sizeConditionedPlaneTreeLaw_eq_map, ae_map_iff measurable_finiteTreeOrLeaf.aemeasurable
    (Set.to_countable _).measurableSet]
  have h : ∀ᵐ t ∂(bienaymeLaw μ.toMeasure)[|sizeEvent n], t ∈ sizeEvent n := by
    rw [ae_iff, cond_apply (measurableSet_sizeEvent n)]
    change (bienaymeLaw μ.toMeasure (sizeEvent n))⁻¹ *
      bienaymeLaw μ.toMeasure (sizeEvent n ∩ (sizeEvent n)ᶜ) = 0
    simp
  filter_upwards [h] with t ht
  obtain ⟨s, rfl⟩ := (exists_toLocallyFinite_iff t).mpr ht.1
  simpa [finiteTreeOrLeaf_toLocallyFinite] using (toLocallyFinite_mem_sizeEvent_iff s n).mp ht

/-- The exact-tree index and `Vz` differ only by the Theorem 21 path distance. -/
theorem tree_vz_dist_le (μ : PMF ℕ) (n : ℕ) (A : Set ℕ) :
    dist ((treeExact μ n).real {t | Ustar t ∈ A})
      ((walkLaw (stepLaw μ)).real {ω | Vz n ω ∈ A}) ≤
    tvDist ((excursionLaw (stepLaw μ) n).map (fun ω (i : Fin (n + 1)) => W ω i))
      ((walkLaw (stepLaw μ)).map (fun ω (i : Fin (n + 1)) => Z n ω i)) := by
  let P := (excursionLaw (stepLaw μ) n).map (fun ω (i : Fin (n + 1)) => W ω i)
  let Q := (walkLaw (stepLaw μ)).map (fun ω (i : Fin (n + 1)) => Z n ω i)
  let _ : IsProbabilityMeasure (stepLaw μ) := inferInstance
  let _ : IsProbabilityMeasure (walkLaw (stepLaw μ)) := isProbabilityMeasure_walkLaw_proof
  let _ : IsZeroOrProbabilityMeasure (excursionLaw (stepLaw μ) n) := by
    unfold excursionLaw
    infer_instance
  let _ : IsFiniteMeasure P := by dsimp [P]; infer_instance
  let _ : IsFiniteMeasure Q := by dsimp [Q]; infer_instance
  have hleft : (treeExact μ n).real {t | Ustar t ∈ A} = (P.map pathMaxIndex).real A := by
    dsimp [P]
    rw [← treeExact_map_path, Measure.map_map (measurable_of_countable _)
      (measurable_of_countable _), Measure.real, Measure.real,
      Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
    congr 1
    apply measure_congr
    filter_upwards [treeExact_ae_size μ n] with t ht
    change (Ustar t ∈ A) = (pathMaxIndex
      (wordPath n (List.ofFn (countSteps (countsOfWord n t.increments)))) ∈ A)
    rw [pathMaxIndex_treeCounts t ht]
  have hright : (walkLaw (stepLaw μ)).real {ω | Vz n ω ∈ A} =
      (Q.map pathMaxIndex).real A := by
    dsimp [Q]
    rw [Measure.real, Measure.real,
      Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
      Measure.map_apply (measurable_Z_proof n) MeasurableSet.of_discrete]
    congr 1
    apply measure_congr
    exact Eventually.of_forall fun ω => by
      change (Vz n ω ∈ A) = (pathMaxIndex (fun i : Fin (n + 1) => Z n ω i) ∈ A)
      rw [pathMaxIndex_Z]
  rw [Real.dist_eq, hleft, hright]
  exact abs_measureReal_map_pathMax_le P Q A

end Corollary25
end CriticalCauchyCondensation

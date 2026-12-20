module

public import CriticalCauchyCondensation.Proofs.Proposition20
public import CriticalCauchyCondensation.Proofs.Corollary22
public import CriticalCauchyCondensation.Proofs.Measurability
public import BGW.StableTrees.DiscreteBridgeBasic
public import BGW.LocallyFinite.NongenericAttachedIndependenceAuxCyclic
public import BGW.Probability.TotalVariation.Bounds

/-!
# Proof of Theorem 21

The finite cycle-lemma identity and the exchangeability of cyclic and ordered deletion are
combined with Proposition 20.  The non-unique maximum event is controlled by transferring
`uniqueForcedJump` through the same residual approximation.
-/

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccTheorem21ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTheorem21GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTheorem21MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Theorem21

open BGW.LocallyFinite BGW.Probability.WordStatistics
open BGW.LocallyFinite.NongenericAttachedIndependence
open BGW.Probability.TotalVariation (tvDist_map_le)

/-- The excursion word obtained by the discrete Vervaat rotation. -/
private noncomputable def vervaatWord (x : List ℤ) : List ℤ :=
  x.rotate (vervaatIndex x)

/-- The path of a word known to have length `n`. -/
private def wordPath (n : ℕ) (x : List ℤ) : Fin (n + 1) → ℤ :=
  fun i => (x.take i).sum

/-- The bridge reconstructed from an ordered residual by appending its forced largest jump. -/
private def residualWord {n : ℕ} (y : Fin (n - 1) → ℤ) : List ℤ :=
  List.ofFn y ++ [-1 - ∑ i, y i]

/-- The single reconstruction used for both ordered bridge residuals and free walk prefixes. -/
private noncomputable def residualPath {n : ℕ} (y : Fin (n - 1) → ℤ) : Fin (n + 1) → ℤ :=
  wordPath n (vervaatWord (residualWord y))

/-- The Vervaat path of a finite count vector. -/
private noncomputable def countVervaatPath {n : ℕ} (ω : Fin n → ℕ) : Fin (n + 1) → ℤ :=
  wordPath n (vervaatWord (stepWord ω))

/-- Increments read after the first maximum, wrapping at the end. -/
private def alignedIncrements {n : ℕ} (ω : Fin n → ℕ) : Fin (n - 1) → ℤ :=
  fun i => ((alignedCounts (List.ofFn ω)).map (fun d : ℕ => (d : ℤ) - 1)).getD i 0

/-- Strictness of the jump forced by a residual word. -/
private def residualUnique {n : ℕ} (y : Fin (n - 1) → ℤ) : Prop :=
  ∀ i, y i < -1 - ∑ j, y j

theorem sum_take_ofFn {n : ℕ} (y : Fin n → ℤ) (k : ℕ) :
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
          rw [ih]
          simp [add_comm, Fin.tail]

private theorem sum_take_eq_sum_range_getD (x : List ℤ) (k : ℕ) :
    (x.take k).sum = ∑ i ∈ Finset.range k, x[i]?.getD 0 := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
      cases x with
      | nil => simp
      | cons a x =>
          simp only [List.take_succ_cons, List.sum_cons, Finset.sum_range_succ']
          rw [ih]
          simp [add_comm]

theorem walkPath_word (x : List ℤ) (k : ℕ) :
    W (fun i => x[i]?.getD 0) k = (x.take k).sum := by
  change (∑ i ∈ Finset.range k, x[i]?.getD 0) = _
  rw [← sum_take_eq_sum_range_getD]

private theorem wordPath_prefix {n : ℕ} (ω : Increments) (i : Fin (n + 1)) :
    wordPath n (List.ofFn (fun j : Fin n => ω j)) i = W ω i := by
  rw [wordPath, sum_take_ofFn]
  change _ = ∑ j ∈ Finset.range (i : ℕ), ω j
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j < (i : ℕ) := Finset.mem_range.mp hj
  have hjn : j < n := by omega
  simp [hjn]

private theorem residualWord_forcedBridge {n : ℕ} (hn : n ≠ 0) (ω : Increments) :
    residualWord (fun i : Fin (n - 1) => ω i) = forcedBridge n ω := by
  simp only [residualWord, forcedBridge, hn, ↓reduceIte]
  rw [Fin.sum_univ_eq_sum_range]
  rfl

private theorem Z_eq_residualPath {n : ℕ} (hn : n ≠ 0) (ω : Increments) :
    (fun i : Fin (n + 1) => Z n ω i) = residualPath (fun i : Fin (n - 1) => ω i) := by
  funext i
  change W (zIncrements n ω) i = _
  rw [residualPath, wordPath, ← walkPath_word]
  congr 2
  funext j
  simp only [zIncrements, residualWord_forcedBridge hn, vervaatWord]

private theorem bridgeWord_pos {n : ℕ} {x : List ℤ} (hx : x ∈ bridgeWords n) : 0 < n := by
  by_contra! hn
  have hxnil : x = [] := List.length_eq_zero_iff.mp (by rw [hx.1]; omega)
  have hsum := hx.2.2
  simp [hxnil] at hsum

/-- The Vervaat word is invariant under every cyclic rotation of a bridge. -/
private theorem vervaatWord_rotate {n : ℕ} {x : List ℤ} (hx : x ∈ bridgeWords n) (i : ℕ) :
    vervaatWord (x.rotate i) = vervaatWord x := by
  classical
  have hn : 0 < n := bridgeWord_pos hx
  have hi : x.rotate i ∈ bridgeWords n := by
    refine ⟨by simp [hx.1], fun a ha => hx.2.1 a (List.mem_rotate.mp ha), ?_⟩
    exact (List.rotate_perm _ _).sum_eq.trans hx.2.2
  have hleft : IsTreeExcursion (x.rotate (i + vervaatIndex (x.rotate i))) := by
    rw [← List.rotate_rotate]
    exact isTreeExcursion_rotate_vervaatIndex hi
  have hright := isTreeExcursion_rotate_vervaatIndex hx
  have hmod : (i + vervaatIndex (x.rotate i)) % n = vervaatIndex x % n := by
    apply (exists_unique_rotate_isTreeExcursion hx).unique
    · refine ⟨Nat.mod_lt _ hn, ?_⟩
      simpa only [← hx.1, List.rotate_mod] using hleft
    · refine ⟨Nat.mod_lt _ hn, ?_⟩
      simpa only [← hx.1, List.rotate_mod] using hright
  unfold vervaatWord
  rw [List.rotate_rotate]
  calc
    x.rotate (i + vervaatIndex (x.rotate i)) =
        x.rotate ((i + vervaatIndex (x.rotate i)) % n) := by
      rw [← List.rotate_mod, hx.1]
    _ = x.rotate (vervaatIndex x % n) := by rw [hmod]
    _ = x.rotate (vervaatIndex x) := by rw [← hx.1, List.rotate_mod]

private theorem alignedCounts_length {ds : List ℕ} (_hne : ds ≠ []) :
    (alignedCounts ds).length = ds.length - 1 := by
  simp [alignedCounts]

private theorem ofFn_alignedIncrements {n : ℕ} (ω : Fin n → ℕ) :
    List.ofFn (alignedIncrements ω) =
      (alignedCounts (List.ofFn ω)).map (fun d : ℕ => (d : ℤ) - 1) := by
  cases n with
  | zero => simp [alignedCounts]
  | succ m =>
      have hlen : ((alignedCounts (List.ofFn ω)).map
          (fun d : ℕ => (d : ℤ) - 1)).length = m := by
        rw [List.length_map, alignedCounts_length (by simp), List.length_ofFn]
        simp
      apply List.ext_getElem (by simp only [List.length_ofFn, hlen, Nat.add_sub_cancel])
      intro j hj hj'
      rw [List.getElem_ofFn]
      exact List.getD_eq_getElem _ _ hj'

private theorem uniqueDegree_iff_residual {ds : List ℕ} (hne : ds ≠ []) :
    uniqueDegree ds ↔ ∀ d ∈ deleteMaxCounts ds, d < listMaxDegree ds := by
  have hmem := listMaxDegree_mem hne
  have hcount : (deleteMaxCounts ds).countP (fun d => d = listMaxDegree ds) =
      ds.countP (fun d => d = listMaxDegree ds) - 1 := by
    rw [deleteMaxCounts, List.countP_erase]
    simp [hmem]
  have hpos : 0 < ds.countP (fun d => d = listMaxDegree ds) :=
    List.countP_pos_iff.mpr ⟨listMaxDegree ds, hmem, by simp⟩
  constructor
  · intro hu d hd
    have hdle : d ≤ listMaxDegree ds :=
      le_listMaxDegree_of_mem (List.mem_of_mem_erase hd)
    have hnot : listMaxDegree ds ∉ deleteMaxCounts ds := by
      intro hm
      have hp : 0 < (deleteMaxCounts ds).countP (fun d => d = listMaxDegree ds) :=
        List.countP_pos_iff.mpr ⟨listMaxDegree ds, hm, by simp⟩
      change ds.countP (fun d => d = listMaxDegree ds) = 1 at hu
      omega
    have hne' : d ≠ listMaxDegree ds := by
      intro heq
      subst d
      exact hnot hd
    omega
  · intro h
    have hnot : listMaxDegree ds ∉ deleteMaxCounts ds := by
      intro hm
      exact (lt_irrefl _ (h _ hm))
    have hz : (deleteMaxCounts ds).countP (fun d => d = listMaxDegree ds) = 0 := by
      apply List.countP_eq_zero.mpr
      intro d hd hdm
      simp only [decide_eq_true_eq] at hdm
      subst d
      exact hnot hd
    change ds.countP (fun d => d = listMaxDegree ds) = 1
    omega

private theorem uniqueDegree_iff_residualUnique {n : ℕ} (ω : Fin n → ℕ)
    (hω : ω ∈ countBridges n) :
    uniqueDegree (List.ofFn ω) ↔ residualUnique (deletedIncrements n ω) := by
  let ds := List.ofFn ω
  have hne : ds ≠ [] := by
    intro hnil
    have hn : n = 0 := by simpa [ds] using congrArg List.length hnil
    subst n
    simp [countBridges] at hω
  rw [uniqueDegree_iff_residual hne]
  have hbridge : ds.sum + 1 = ds.length := by
    change (∑ i, ω i) + 1 = n at hω
    dsimp [ds]
    rw [List.sum_ofFn]
    simpa only [List.length_ofFn] using hω
  have hmax := maxDegree_eq_neg_deleted_sum hbridge
  have hdel := ofFn_deletedIncrements ω
  have hsum : ∑ j, deletedIncrements n ω j = (deletedMaximumWord ds).sum := by
    rw [← hdel, List.sum_ofFn]
  constructor
  · intro h i
    have hmem : deletedIncrements n ω i ∈ deletedMaximumWord ds := by
      rw [← hdel]
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
    obtain ⟨d, hd, heq⟩ := List.mem_map.mp hmem
    have hlt := h d hd
    change deletedIncrements n ω i < -1 - ∑ j, deletedIncrements n ω j
    rw [hsum]
    omega
  · intro h d hd
    have hmem : ((d : ℤ) - 1) ∈ deletedMaximumWord ds :=
      List.mem_map.mpr ⟨d, hd, rfl⟩
    rw [← hdel] at hmem
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hmem
    have hlt := h i
    change d < listMaxDegree ds
    change deletedIncrements n ω i < -1 - ∑ j, deletedIncrements n ω j at hlt
    rw [hsum] at hlt
    change deletedIncrements n ω i = (d : ℤ) - 1 at hi
    omega

/-- Extend a finite integer prefix by zero. -/
private def extendPrefix {n : ℕ} (x : Fin n → ℤ) : Increments :=
  fun j => if h : j < n then x ⟨j, h⟩ else 0

private theorem extendPrefix_apply {n : ℕ} (x : Fin n → ℤ) {j : ℕ} (hj : j < n) :
    extendPrefix x j = x ⟨j, hj⟩ := by
  simp [extendPrefix, hj]

private theorem extendPrefix_prefix_apply {n : ℕ} (ω : Increments) {j : ℕ} (hj : j < n) :
    extendPrefix (fun i : Fin n => ω i) j = ω j := by
  simp [extendPrefix, hj]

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
    · rw [walkPath_extendPrefix x le_rfl, List.take_of_length_le (by simp)]
      rw [hx.2.1]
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
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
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

/-- Convert a count vector to its increment vector. -/
private def countSteps {n : ℕ} (ω : Fin n → ℕ) : Fin n → ℤ :=
  fun i => (ω i : ℤ) - 1

/-- The finite hitting event used to translate conditional walk laws without a skip-free
assumption on arbitrary paths. -/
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
  rw [← isTreeExcursion_ofFn_iff_walkHitting (countSteps ω) (fun i => by dsimp [countSteps]; omega)]
  rfl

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
    (∑ i, countSteps ω i) = (∑ i, ω i : ℕ) - n := by
  simp [countSteps, Finset.sum_sub_distrib]

private theorem countSteps_preimage (n : ℕ) :
    countSteps ⁻¹' {x : Fin n → ℤ | ∑ i, x i = -1} = countBridges n := by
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

private theorem walkLaw_map_prefix (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) :
    (walkLaw ν).map (fun (ω : Increments) (i : Fin n) => ω i) =
      Measure.pi (fun _ : Fin n => ν) :=
  (Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective).trans (Measure.infinitePi_eq_pi _)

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

private theorem excursion_map_prefix (η : PMF ℕ) (hstep : stepLaw η = ν) (n : ℕ) :
    (excursionLaw ν n).map (fun (ω : Increments) (i : Fin n) => ω i) =
      ((Measure.pi fun _ : Fin n => η.toMeasure)[|countExcursions n]).map countSteps := by
  rw [excursionLaw, ← prefix_excursion_preimage n,
    ← cond_map_preimage (walkLaw ν) (fun (ω : Increments) (i : Fin n) => ω i)
      (by fun_prop) (finiteExcursionEvent n) MeasurableSet.of_discrete,
    walkLaw_map_prefix, ← pi_countSteps η hstep n,
    cond_map_preimage (Measure.pi fun _ : Fin n => η.toMeasure) countSteps
      (measurable_of_countable _) (finiteExcursionEvent n) MeasurableSet.of_discrete,
    countSteps_preimage_excursion]

private theorem map_rotateVec (η : PMF ℕ) (n : ℕ) :
    (bridgeCountsLaw η.toMeasure n).map DiscreteBridge.rotateVec =
      (Measure.pi fun _ : Fin n => η.toMeasure)[|countExcursions n] := by
  by_cases h : Admissible η n
  · exact DiscreteBridge.map_rotateVec_cond_countBridges h
  · have hzeroE := cond_pi_countExcursions_eq_zero η.toMeasure (n := n) (not_ne_iff.mp h)
    have hmass : (Measure.pi fun _ : Fin n => η.toMeasure) (countBridges n) = 0 := by
      by_contra hm
      exact h ((pi_countBridges_ne_zero_iff η.toMeasure n).mp hm).2
    have hzeroB : bridgeCountsLaw η.toMeasure n = 0 :=
      cond_eq_zero_of_meas_eq_zero hmass
    rw [hzeroB, hzeroE]
    simp

private theorem countVervaatPath_eq {n : ℕ} (ω : Fin n → ℕ) (hω : ω ∈ countBridges n) :
    countVervaatPath ω = wordPath n (List.ofFn (countSteps (DiscreteBridge.rotateVec ω))) := by
  have hw := (stepWord_mem_bridgeWords_iff ω).mpr hω
  have hrot : stepWord (DiscreteBridge.rotateVec ω) = vervaatWord (stepWord ω) :=
    stepWord_countsOfWord (by simp [stepWord])
      (fun j hj => hw.2.1 j (List.mem_rotate.mp hj))
  change wordPath n (vervaatWord (stepWord ω)) = wordPath n (stepWord (DiscreteBridge.rotateVec ω))
  rw [hrot]

private theorem excursion_eq_countVervaat (η : PMF ℕ) (hstep : stepLaw η = ν) (n : ℕ) :
    (excursionLaw ν n).map (fun ω (i : Fin (n + 1)) => W ω i) =
      (bridgeCountsLaw η.toMeasure n).map countVervaatPath := by
  let p : (Fin n → ℤ) → (Fin (n + 1) → ℤ) := fun x => wordPath n (List.ofFn x)
  have hcomp : (fun (ω : Increments) (i : Fin (n + 1)) => W ω i) =
      p ∘ (fun ω (i : Fin n) => ω i) := by
    funext ω i
    exact (wordPath_prefix ω i).symm
  rw [hcomp, ← Measure.map_map (measurable_of_countable _) (by fun_prop), excursion_map_prefix η hstep,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  calc
    _ = ((bridgeCountsLaw η.toMeasure n).map DiscreteBridge.rotateVec).map
        (p ∘ countSteps) := by rw [map_rotateVec]
    _ = (bridgeCountsLaw η.toMeasure n).map ((p ∘ countSteps) ∘ DiscreteBridge.rotateVec) := by
      rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    _ = _ := by
      apply Measure.map_congr
      exact ae_cond_of_forall_mem (Set.to_countable _).measurableSet
        (fun ω hω => (countVervaatPath_eq ω hω).symm)

/-- Ordered residual increments sent through the common Vervaat reconstruction. -/
private noncomputable def orderedCountPath {n : ℕ} (ω : Fin n → ℕ) : Fin (n + 1) → ℤ :=
  residualPath (deletedIncrements n ω)

/-- Cyclic residual increments sent through the common Vervaat reconstruction. -/
private noncomputable def alignedCountPath {n : ℕ} (ω : Fin n → ℕ) : Fin (n + 1) → ℤ :=
  residualPath (alignedIncrements ω)

private def uniqueCounts (n : ℕ) : Set (Fin n → ℕ) :=
  {ω | uniqueDegree (List.ofFn ω)}

private theorem residualWord_aligned {n : ℕ} (ω : Fin n → ℕ) (hω : ω ∈ countBridges n) :
    residualWord (alignedIncrements ω) = (stepWord ω).rotate (firstMaxIndex (List.ofFn ω) + 1) := by
  let ds := List.ofFn ω
  have hne : ds ≠ [] := by
    intro hnil
    have hn : n = 0 := by simpa [ds] using congrArg List.length hnil
    subst n
    simp [countBridges] at hω
  obtain ⟨pre, post, hpre, hw, hdel⟩ := deleteMaxCounts_first hne
  have hi : firstMaxIndex ds = pre.length := by
    have he := congrArg (List.idxOf (listMaxDegree ds)) hw
    simpa [firstMaxIndex, List.idxOf_append_of_notMem hpre] using he
  have ha : alignedCounts ds = post ++ pre := alignedCounts_append_max hw hpre
  have hp : (alignedCounts ds).Perm (deleteMaxCounts ds) := by
    rw [ha, hdel]
    exact List.perm_append_comm
  have hbridge : ds.sum + 1 = ds.length := by
    change (∑ i, ω i) + 1 = n at hω
    dsimp [ds]
    rw [List.sum_ofFn]
    simpa only [List.length_ofFn] using hω
  have hmax := maxDegree_eq_neg_deleted_sum hbridge
  have hsum : ∑ i, alignedIncrements ω i =
      ((alignedCounts ds).map (fun d : ℕ => (d : ℤ) - 1)).sum := by
    rw [← List.sum_ofFn, ofFn_alignedIncrements]
  have hmaxA : (listMaxDegree ds : ℤ) =
      -((alignedCounts ds).map (fun d : ℕ => (d : ℤ) - 1)).sum := by
    rw [(hp.map (fun d : ℕ => (d : ℤ) - 1)).sum_eq, ← deletedMaximumWord]
    exact hmax
  rw [ha] at hmaxA
  rw [residualWord, ofFn_alignedIncrements]
  change (alignedCounts ds).map (fun d : ℕ => (d : ℤ) - 1) ++
      [-1 - ∑ i, alignedIncrements ω i] = _
  rw [hsum, ha]
  have hforced : -1 - ((post ++ pre).map (fun d : ℕ => (d : ℤ) - 1)).sum =
      (listMaxDegree ds : ℤ) - 1 := by omega
  rw [hforced]
  change (post ++ pre).map (fun d : ℕ => (d : ℤ) - 1) ++ [(listMaxDegree ds : ℤ) - 1] =
    (stepWord ω).rotate (firstMaxIndex ds + 1)
  have henc : stepWord ω = ds.map (fun d : ℕ => (d : ℤ) - 1) := by
    simp [stepWord, ds, List.map_ofFn, Function.comp_def]
  rw [hi, henc]
  conv_rhs => rw [hw]
  simp only [List.map_append, List.map_cons]
  rw [List.rotate_eq_drop_append_take (by simp)]
  have hd : List.drop (pre.length + 1)
      (pre.map (fun d : ℕ => (d : ℤ) - 1) ++
        ((listMaxDegree ds : ℤ) - 1) :: post.map (fun d : ℕ => (d : ℤ) - 1)) =
      post.map (fun d : ℕ => (d : ℤ) - 1) := by
    rw [show pre.map (fun d : ℕ => (d : ℤ) - 1) ++
        ((listMaxDegree ds : ℤ) - 1) :: post.map (fun d : ℕ => (d : ℤ) - 1) =
      (pre.map (fun d : ℕ => (d : ℤ) - 1) ++ [(listMaxDegree ds : ℤ) - 1]) ++
        post.map (fun d : ℕ => (d : ℤ) - 1) by simp]
    simpa using (List.drop_append_length
      (l₁ := pre.map (fun d : ℕ => (d : ℤ) - 1) ++ [(listMaxDegree ds : ℤ) - 1])
      (l₂ := post.map (fun d : ℕ => (d : ℤ) - 1)))
  have ht : List.take (pre.length + 1)
      (pre.map (fun d : ℕ => (d : ℤ) - 1) ++
        ((listMaxDegree ds : ℤ) - 1) :: post.map (fun d : ℕ => (d : ℤ) - 1)) =
      pre.map (fun d : ℕ => (d : ℤ) - 1) ++ [(listMaxDegree ds : ℤ) - 1] := by
    rw [show pre.map (fun d : ℕ => (d : ℤ) - 1) ++
        ((listMaxDegree ds : ℤ) - 1) :: post.map (fun d : ℕ => (d : ℤ) - 1) =
      (pre.map (fun d : ℕ => (d : ℤ) - 1) ++ [(listMaxDegree ds : ℤ) - 1]) ++
        post.map (fun d : ℕ => (d : ℤ) - 1) by simp]
    simpa using (List.take_append_length
      (l₁ := pre.map (fun d : ℕ => (d : ℤ) - 1) ++ [(listMaxDegree ds : ℤ) - 1])
      (l₂ := post.map (fun d : ℕ => (d : ℤ) - 1)))
  rw [hd, ht]
  simp [List.append_assoc]

private theorem countVervaatPath_eq_aligned {n : ℕ} (ω : Fin n → ℕ)
    (hω : ω ∈ countBridges n) : countVervaatPath ω = alignedCountPath ω := by
  have hw := (stepWord_mem_bridgeWords_iff ω).mpr hω
  change wordPath n (vervaatWord (stepWord ω)) =
    wordPath n (vervaatWord (residualWord (alignedIncrements ω)))
  rw [residualWord_aligned ω hω, vervaatWord_rotate hw]

private theorem good_aligned_eq_ordered (η : PMF ℕ) (n : ℕ) :
    ((bridgeCountsLaw η.toMeasure n).restrict (uniqueCounts n)).map alignedCountPath =
      ((bridgeCountsLaw η.toMeasure n).restrict (uniqueCounts n)).map orderedCountPath := by
  let B := bridgeCountsLaw η.toMeasure n
  have hU : MeasurableSet (uniqueCounts n) := MeasurableSet.of_discrete
  ext A hA
  rw [Measure.map_apply (measurable_of_countable _) hA,
    Measure.map_apply (measurable_of_countable _) hA]
  simp only [Measure.restrict_apply MeasurableSet.of_discrete, Set.inter_comm]
  let Q : List ℕ → Prop := fun ds => residualPath
    (fun i : Fin (n - 1) => (ds.map (fun d : ℕ => (d : ℤ) - 1)).getD i 0) ∈ A
  change B (uniqueCounts n ∩ alignedCountPath ⁻¹' A) = B (uniqueCounts n ∩ orderedCountPath ⁻¹' A)
  have h := bridge_alignedCounts_event η.toMeasure (m := n - 1) Q
  cases n with
  | zero => simp [uniqueCounts, uniqueDegree]
  | succ m =>
      dsimp [B]
      change (bridgeCountsLaw η.toMeasure (m + 1))
        {ω | uniqueDegree (List.ofFn ω) ∧ Q (alignedCounts (List.ofFn ω))} =
        (bridgeCountsLaw η.toMeasure (m + 1))
          {ω | uniqueDegree (List.ofFn ω) ∧ Q (deleteMaxCounts (List.ofFn ω))}
      exact h

private theorem good_countVervaat_eq_ordered (η : PMF ℕ) (n : ℕ) :
    ((bridgeCountsLaw η.toMeasure n).restrict (uniqueCounts n)).map countVervaatPath =
      ((bridgeCountsLaw η.toMeasure n).restrict (uniqueCounts n)).map orderedCountPath := by
  let B := bridgeCountsLaw η.toMeasure n
  have hU : MeasurableSet (uniqueCounts n) := MeasurableSet.of_discrete
  calc
    _ = (B.restrict (uniqueCounts n)).map alignedCountPath := by
      apply Measure.map_congr
      change ∀ᵐ ω ∂B.restrict (uniqueCounts n), countVervaatPath ω = alignedCountPath ω
      rw [ae_restrict_iff' hU]
      exact ae_cond_of_forall_mem (Set.to_countable _).measurableSet
        (fun ω hω _ => countVervaatPath_eq_aligned ω hω)
    _ = _ := good_aligned_eq_ordered η n

/-- A measurable event changes mass by at most the total-variation distance. -/
theorem measureReal_le_add_tvDist {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (A : Set Ω) (hA : MeasurableSet A) : P.real A ≤ Q.real A + tvDist P Q := by
  let V := P.toSignedMeasure - Q.toSignedMeasure
  have hv : ENNReal.ofReal |P.real A - Q.real A| ≤ etvDist P Q := by
    rw [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist]
    change _ ≤ V.variation Set.univ
    rw [← Measure.toSignedMeasure_sub_apply hA, ← Real.enorm_eq_ofReal_abs]
    exact (V.enorm_measure_le_variation A).trans (measure_mono (Set.subset_univ A))
  have hv' := ENNReal.toReal_mono (etvDist_ne_top P Q) hv
  rw [ENNReal.toReal_ofReal (abs_nonneg _), ← tvDist] at hv'
  linarith [le_abs_self (P.real A - Q.real A)]

private theorem tvDist_countVervaat_ordered_le (η : PMF ℕ) (n : ℕ) :
    tvDist ((bridgeCountsLaw η.toMeasure n).map countVervaatPath)
      ((bridgeCountsLaw η.toMeasure n).map orderedCountPath) ≤
        2 * (bridgeCountsLaw η.toMeasure n).real (uniqueCounts n)ᶜ := by
  let B := bridgeCountsLaw η.toMeasure n
  let _ : IsZeroOrProbabilityMeasure B := by
    dsimp [B, bridgeCountsLaw]
    infer_instance
  have hU : MeasurableSet (uniqueCounts n) := MeasurableSet.of_discrete
  apply BGW.Probability.TotalVariation.tvDist_le_of_forall_set
  intro A hA
  have hsplit (f : (Fin n → ℕ) → (Fin (n + 1) → ℤ)) (hf : Measurable f) :
      (B.map f).real A = ((B.restrict (uniqueCounts n)).map f).real A +
        ((B.restrict (uniqueCounts n)ᶜ).map f).real A := by
    rw [← measureReal_add_apply]
    congr 1
    rw [← Measure.map_add _ _ hf, B.restrict_add_restrict_compl hU]
  have hmass (f : (Fin n → ℕ) → (Fin (n + 1) → ℤ)) (hf : Measurable f) :
      ((B.restrict (uniqueCounts n)ᶜ).map f).real A ≤ B.real (uniqueCounts n)ᶜ := by
    calc
      _ ≤ ((B.restrict (uniqueCounts n)ᶜ).map f).real Set.univ :=
        measureReal_mono (Set.subset_univ _)
      _ = B.real (uniqueCounts n)ᶜ := by
        rw [measureReal_def, measureReal_def, Measure.map_apply hf MeasurableSet.univ]
        simp
  rw [hsplit countVervaatPath (measurable_of_countable _),
    hsplit orderedCountPath (measurable_of_countable _), good_countVervaat_eq_ordered]
  have h1 := hmass countVervaatPath (measurable_of_countable _)
  have h2 := hmass orderedCountPath (measurable_of_countable _)
  have h1nonneg : 0 ≤ ((B.restrict (uniqueCounts n)ᶜ).map countVervaatPath).real A :=
    measureReal_nonneg
  have h2nonneg : 0 ≤ ((B.restrict (uniqueCounts n)ᶜ).map orderedCountPath).real A :=
    measureReal_nonneg
  rw [abs_le]
  constructor <;> linarith

private theorem incrementLaw_stepLaw (η : PMF ℕ) :
    incrementLaw η.toMeasure = stepLaw η := rfl

/-- Proposition 20 in the count-vector coordinates used by the cycle lemma. -/
private theorem count_deleted_tv (hν : HXLoc ν L) :
    Tendsto (fun n : ℕ => tvDist ((bridgeCountsLaw (Lemma17.offspring17 ν).toMeasure n).map
      (deletedIncrements n)) ((walkLaw ν).map (fun ω (i : Fin (n - 1)) => ω i))) atTop (𝓝 0) := by
  let η := Lemma17.offspring17 ν
  have hstep : stepLaw η = ν := Lemma17.offspring17_stepLaw hν.skipFree
  have hinc : incrementLaw η.toMeasure = ν := (incrementLaw_stepLaw η).trans hstep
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
  have hwalk (n : ℕ) : (walkLaw ν).map (fun ω (i : Fin n) => ω i) =
      Measure.pi (fun _ : Fin n => incrementLaw η.toMeasure) := by
    rw [walkLaw_map_prefix, incrementLaw_stepLaw, hstep]
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hcount (ε / 2) (half_pos hε), eventually_gt_atTop 0] with n hn hn0
  have hn' := hn hn0.ne'
  rw [← hwalk (n - 1)] at hn'
  have hdist : dist (tvDist ((bridgeCountsLaw η.toMeasure n).map (deletedIncrements n))
      ((walkLaw ν).map (fun ω (i : Fin (n - 1)) => ω i))) 0 ≤ ε / 2 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] using hn'
  exact hdist.trans_lt (half_lt_self hε)

omit [IsProbabilityMeasure ν] in
private theorem free_unique_real_eq (n : ℕ) :
    ((walkLaw ν).map (fun ω (i : Fin (n - 1)) => ω i)).real
      {y | residualUnique y} = (walkLaw ν).real (uniqueForcedJump n) := by
  rw [measureReal_def, Measure.map_apply (by fun_prop) MeasurableSet.of_discrete]
  have hset : (fun (ω : Increments) (i : Fin (n - 1)) => ω i) ⁻¹'
      {y | residualUnique y} = uniqueForcedJump n := by
    ext ω
    change (∀ i : Fin (n - 1), ω i < -1 - ∑ j : Fin (n - 1), ω j) ↔
      ∀ i < n - 1, ω i < -1 - W ω (n - 1)
    rw [Fin.sum_univ_eq_sum_range]
    exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.isLt⟩
  rw [hset, measureReal_def]

private theorem bridge_unique_real_eq (η : PMF ℕ) (n : ℕ) :
    (bridgeCountsLaw η.toMeasure n).real (uniqueCounts n) =
      ((bridgeCountsLaw η.toMeasure n).map (deletedIncrements n)).real
        {y | residualUnique y} := by
  rw [measureReal_def, measureReal_def, Measure.map_apply (measurable_of_countable _)
    MeasurableSet.of_discrete]
  congr 1
  apply measure_congr
  filter_upwards [ae_cond_of_forall_mem (Set.to_countable _).measurableSet
    (fun ω hω => uniqueDegree_iff_residualUnique ω hω)] with ω hω
  exact propext hω

private theorem unique_count_tendsto (hν : HXLoc ν L)
    (hd : Tendsto (fun n : ℕ => tvDist
      ((bridgeCountsLaw (Lemma17.offspring17 ν).toMeasure n).map (deletedIncrements n))
      ((walkLaw ν).map (fun ω (i : Fin (n - 1)) => ω i))) atTop (𝓝 0)) :
    Tendsto (fun n => (bridgeCountsLaw (Lemma17.offspring17 ν).toMeasure n).real
      (uniqueCounts n)) atTop (𝓝 1) := by
  let η := Lemma17.offspring17 ν
  let d : ℕ → ℝ := fun n => tvDist ((bridgeCountsLaw η.toMeasure n).map (deletedIncrements n))
    ((walkLaw ν).map (fun ω (i : Fin (n - 1)) => ω i))
  have hlower : Tendsto (fun n => (walkLaw ν).real (uniqueForcedJump n) - d n) atTop (𝓝 1) := by
    simpa using (corollary22_forced_jump_proof hν).sub hd
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
  · have hpos : ∀ n, (walkLaw ν).real (uniqueForcedJump n) - d n ≤
        (bridgeCountsLaw η.toMeasure n).real (uniqueCounts n) := by
      intro n
      let _ : IsProbabilityMeasure (walkLaw ν) := by
        unfold walkLaw
        infer_instance
      let _ : IsZeroOrProbabilityMeasure (bridgeCountsLaw η.toMeasure n) := by
        unfold bridgeCountsLaw
        infer_instance
      let R := (walkLaw ν).map (fun ω (i : Fin (n - 1)) => ω i)
      let Q := (bridgeCountsLaw η.toMeasure n).map (deletedIncrements n)
      let _ : IsFiniteMeasure R := Measure.isFiniteMeasure_map _ _
      let _ : IsFiniteMeasure Q := Measure.isFiniteMeasure_map _ _
      have h := measureReal_le_add_tvDist R Q {y | residualUnique y} MeasurableSet.of_discrete
      dsimp [R, Q] at h
      rw [free_unique_real_eq, ← bridge_unique_real_eq,
        tvDist_comm ((walkLaw ν).map (fun ω (i : Fin (n - 1)) => ω i))
          ((bridgeCountsLaw η.toMeasure n).map (deletedIncrements n))] at h
      simpa only [d, η] using (sub_le_iff_le_add.mpr h)
    exact Eventually.of_forall hpos
  · exact Eventually.of_forall fun n => by
      let _ : IsZeroOrProbabilityMeasure (bridgeCountsLaw η.toMeasure n) := by
        unfold bridgeCountsLaw
        infer_instance
      exact measureReal_le_one

private theorem nonunique_count_tendsto {η : PMF ℕ}
    (hg : Tendsto (fun n => (bridgeCountsLaw η.toMeasure n).real (uniqueCounts n))
      atTop (𝓝 1)) :
    Tendsto (fun n => (bridgeCountsLaw η.toMeasure n).real (uniqueCounts n)ᶜ)
      atTop (𝓝 0) := by
  have hupper : Tendsto (fun n => 1 - (bridgeCountsLaw η.toMeasure n).real (uniqueCounts n))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · exact Eventually.of_forall fun n => measureReal_nonneg
  · exact Eventually.of_forall fun n => by
      let B := bridgeCountsLaw η.toMeasure n
      let _ : IsZeroOrProbabilityMeasure B := by
        dsimp [B, bridgeCountsLaw]
        infer_instance
      have hU : MeasurableSet (uniqueCounts n) := MeasurableSet.of_discrete
      have hcomp := measureReal_add_measureReal_compl (μ := B) hU
      have huniv : B.real Set.univ ≤ 1 := measureReal_le_one
      change B.real (uniqueCounts n) + B.real (uniqueCounts n)ᶜ = B.real Set.univ at hcomp
      linarith

omit [IsProbabilityMeasure ν] in
private theorem map_Z_residual {n : ℕ} (hn : n ≠ 0) :
    (walkLaw ν).map (fun ω (i : Fin (n + 1)) => Z n ω i) =
      ((walkLaw ν).map (fun ω (i : Fin (n - 1)) => ω i)).map residualPath := by
  have hfun : (fun (ω : Increments) (i : Fin (n + 1)) => Z n ω i) =
      residualPath ∘ (fun ω (i : Fin (n - 1)) => ω i) := by
    funext ω
    exact Z_eq_residualPath hn ω
  rw [hfun, Measure.map_map (measurable_of_countable _) (by fun_prop)]

private theorem main_tv_bound (η : PMF ℕ) (hstep : stepLaw η = ν) {n : ℕ} (hn : n ≠ 0) :
    tvDist ((excursionLaw ν n).map (fun ω (i : Fin (n + 1)) => W ω i))
      ((walkLaw ν).map (fun ω (i : Fin (n + 1)) => Z n ω i)) ≤
        2 * (bridgeCountsLaw η.toMeasure n).real (uniqueCounts n)ᶜ +
          tvDist ((bridgeCountsLaw η.toMeasure n).map (deletedIncrements n))
            ((walkLaw ν).map (fun ω (i : Fin (n - 1)) => ω i)) := by
  let _ : IsProbabilityMeasure (walkLaw ν) := by
    unfold walkLaw
    infer_instance
  let B := bridgeCountsLaw η.toMeasure n
  let R := (walkLaw ν).map (fun ω (i : Fin (n - 1)) => ω i)
  let _ : IsZeroOrProbabilityMeasure B := by
    dsimp [B, bridgeCountsLaw]
    infer_instance
  let _ : IsFiniteMeasure R := Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure (B.map orderedCountPath) := Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure (R.map residualPath) := Measure.isFiniteMeasure_map _ _
  rw [excursion_eq_countVervaat η hstep, map_Z_residual hn]
  have hcontract : tvDist (B.map orderedCountPath) (R.map residualPath) ≤
      tvDist (B.map (deletedIncrements n)) R := by
    have hmap : B.map orderedCountPath = (B.map (deletedIncrements n)).map residualPath := by
      exact (Measure.map_map (f := deletedIncrements n) (g := residualPath)
        (measurable_of_countable _) (measurable_of_countable _)).symm
    rw [hmap]
    exact tvDist_map_le _ _ _ (measurable_of_countable _)
  calc
    _ ≤ tvDist (B.map countVervaatPath) (B.map orderedCountPath) +
        tvDist (B.map orderedCountPath) (R.map residualPath) := tvDist_triangle _ _ _
    _ ≤ 2 * B.real (uniqueCounts n)ᶜ + tvDist (B.map (deletedIncrements n)) R :=
      add_le_add (tvDist_countVervaat_ordered_le η n) hcontract

private theorem theorem21_aux (hν : HXLoc ν L) :
    Tendsto (fun n : ℕ => tvDist
      ((excursionLaw ν n).map (fun ω (i : Fin (n + 1)) => W ω i))
      ((walkLaw ν).map (fun ω (i : Fin (n + 1)) => Z n ω i))) atTop (𝓝 0) := by
  let η := Lemma17.offspring17 ν
  have hstep : stepLaw η = ν := Lemma17.offspring17_stepLaw hν.skipFree
  have hd := count_deleted_tv hν
  have hg := unique_count_tendsto hν hd
  have hb := nonunique_count_tendsto hg
  have hsum : Tendsto (fun n => 2 * (bridgeCountsLaw η.toMeasure n).real (uniqueCounts n)ᶜ +
      tvDist ((bridgeCountsLaw η.toMeasure n).map (deletedIncrements n))
        ((walkLaw ν).map (fun ω (i : Fin (n - 1)) => ω i))) atTop (𝓝 0) := by
    simpa using (hb.const_mul 2).add hd
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
  · exact Eventually.of_forall fun n => tvDist_nonneg
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact main_tv_bound η hstep hn.ne'

end Theorem21

/-- Theorem 21 (`thm:dTVLoc`). -/
theorem theorem21_excursion_tv_proof (hν : HXLoc ν L) :
    Tendsto (fun n : ℕ => tvDist
      ((excursionLaw ν n).map (fun ω (i : Fin (n + 1)) => W ω i))
      ((walkLaw ν).map (fun ω (i : Fin (n + 1)) => Z n ω i))) atTop (𝓝 0) :=
  Theorem21.theorem21_aux hν

end CriticalCauchyCondensation

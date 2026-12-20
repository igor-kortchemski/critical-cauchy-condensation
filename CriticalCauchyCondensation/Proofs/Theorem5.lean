module

public import CriticalCauchyCondensation.Proofs.Theorem6.Transfer
public import CriticalCauchyCondensation.Proofs.Proposition16
import CriticalCauchyCondensation.Proofs.Theorem5.Probability
import CriticalCauchyCondensation.Proofs.Theorem30
import CriticalCauchyCondensation.Proofs.Theorem2
import BGW.StableTrees.IndexOne.LadderTimesAuxCenter
public import BGW.MetricMeasure.WeakPerturbation
public import BGW.Looptrees.TailTreeMaximum
import all BGW.Looptrees.TailTreeMaximum

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccTheorem5ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTheorem5GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTheorem5MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

open Theorem30

open BGW.LocallyFinite.NongenericHeight (recordCount weakRecord)

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

local instance theorem5WalkProbability (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (walkLaw ν) := isProbabilityMeasure_walkLaw_proof

/-- The tree depth at an inserted first maximum is the record count of the original prefix.
Adapted from the reversal argument in Theorem 2. -/
private theorem pathHeight_splice_eq_recordCount {n k : ℕ} (α β : Increments)
    (x : ℤ) (hmax : Theorem2.firstMaxJump_aux n
      (spliceIncrements k (reverseWalkPrefix k α) x β) = k) :
    Theorem2.pathHeight n (Theorem2.walkPathFin n
      (spliceIncrements k (reverseWalkPrefix k α) x β)) = recordCount α k := by
  classical
  let z := spliceIncrements k (reverseWalkPrefix k α) x β
  let rev := reverseWalkPrefix k α
  have hrev (i : ℕ) (hi : i ≤ k) : W z i = W α k - W α (k - i) := by
    calc
      W z i = W rev i := walkPath_splice_before k i rev β x hi
      _ = W α k - W α (k - i) := walkPath_reverseWalkPrefix α hi
  rw [Theorem2.pathHeight_walk, hmax]
  change ((Finset.range k).filter fun j => ∀ l, j ≤ l → l ≤ k →
    W (spliceIncrements k (reverseWalkPrefix k α) x β) j ≤
      W (spliceIncrements k (reverseWalkPrefix k α) x β) l).card = _
  let S := (Finset.range k).filter fun j => ∀ l, j ≤ l → l ≤ k → W z j ≤ W z l
  let R := (Finset.range k).filter fun i => weakRecord α (i + 1)
  have hR : R.card = recordCount α k := by rfl
  change S.card = recordCount α k
  rw [← hR]
  apply Finset.card_bij (fun j _ => k - j - 1)
  · intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨hjk, hmin⟩ := hj
    simp only [R, Finset.mem_filter, Finset.mem_range]
    have hfj : k - (k - j - 1 + 1) = j := by omega
    refine ⟨by omega, ?_⟩
    intro l hl
    have hh := hmin (k - l) (by omega) (by omega)
    rw [hrev j (by omega), hrev (k - l) (by omega),
      Nat.sub_sub_self (by omega : l ≤ k)] at hh
    rw [show k - j - 1 + 1 = k - j by omega]
    change W α l ≤ W α (k - j)
    omega
  · intro i hi j hj heq
    simp only [S, Finset.mem_filter, Finset.mem_range] at hi hj
    omega
  · intro i hi
    simp only [R, Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hik, hrecord⟩ := hi
    let j := k - i - 1
    have hjk : j < k := by dsimp [j]; omega
    have hji : k - j = i + 1 := by dsimp [j]; omega
    refine ⟨j, ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨hjk, ?_⟩
      intro l hjl hlk
      have hq : k - l ≤ i + 1 := by omega
      have hh := hrecord (k - l) hq
      rw [← hji] at hh
      change W α (k - l) ≤ W α (k - j) at hh
      change W z j ≤ W z l
      rw [hrev j (by omega), hrev l (by omega)]
      omega
    · dsimp [j]
      omega

private theorem hstar_splice_eq_recordCount {k N : ℕ} (α β : Increments) (x : ℤ)
    (hhit : ζ (spliceIncrements k (reverseWalkPrefix k α) x β) = (N : ℕ∞))
    (hskip : ∀ i < N, -1 ≤ spliceIncrements k (reverseWalkPrefix k α) x β i)
    (hmax : Theorem2.firstMaxJump_aux N
      (spliceIncrements k (reverseWalkPrefix k α) x β) = k) :
    Hstar (firstPassagePlaneTree (spliceIncrements k (reverseWalkPrefix k α) x β)) =
      recordCount α k := by
  let z := spliceIncrements k (reverseWalkPrefix k α) x β
  let t := firstPassagePlaneTree z
  have hsize : t.size = N := size_firstPassagePlaneTree hhit hskip
  have hinc : t.increments = (List.range N).map z := increments_firstPassagePlaneTree hhit hskip
  have hpath : Theorem2.treePath N t = Theorem2.walkPathFin N z := by
    funext i
    change t.lukasiewicz i = W z i
    rw [PlaneTree.lukasiewicz, hinc, ← List.map_take, List.take_range,
      TailTreeMaximumGeometry.sum_map_range_tailTreeMaximum,
      Nat.min_eq_left (Nat.le_of_lt_succ i.isLt)]
    rfl
  calc
    Hstar t = Theorem2.pathHeight t.size (Theorem2.treePath t.size t) :=
      (Theorem2.pathHeight_tree t).symm
    _ = Theorem2.pathHeight N (Theorem2.walkPathFin N z) := by rw [hsize, hpath]
    _ = recordCount α k := pathHeight_splice_eq_recordCount α β x hmax

private theorem recordCount_lastWeakLadder {n k : ℕ} {ω : Increments} (hk : I n ω = k) :
    recordCount ω k = recordCount ω n := by
  classical
  have hlast := lastWeakLadder_eq_iff.mp hk
  unfold recordCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun hi => ⟨hi.1.trans_le hlast.1, hi.2⟩
  · rintro ⟨hin, hrec⟩
    refine ⟨lt_of_not_ge fun hki => ?_, hrec⟩
    have hlt := hlast.2.2 (i + 1) (by omega) (by omega)
    have hle := hrec k (by omega)
    change W ω k ≤ W ω (i + 1) at hle
    change W ω (i + 1) < W ω k at hlt
    omega


private theorem weakly_records_scaled (hν : HX ν L) {Λ : ℝ → ℝ} (hΛ : Slow Λ)
    (hscale : Asymptotic atTop (weakLadderTail ν) (fun n => 1 / Λ n)) :
    Weakly (fun n => (walkLaw ν).map (fun ω => (H n ω : ℝ) / Λ n)) expOne := by
  let P : ℕ → ProbabilityMeasure Increments := fun _ => Theorem2.walkPMF ν
  let Q : ProbabilityMeasure ℝ := ⟨expOne, isProbabilityMeasure_expMeasure one_pos⟩
  let X (n : ℕ) (ω : Increments) := weakLadderTail ν n * (H n ω : ℝ)
  let c (n : ℕ) := (weakLadderTail ν n * Λ n)⁻¹
  have hX (n : ℕ) : Measurable (X n) := measurable_const.mul
    ((measurable_of_countable fun k : ℕ => (k : ℝ)).comp (Theorem2.measurable_H n))
  have hbase : Weakly (fun n => (P n : Measure Increments).map (X n)) Q.toMeasure := by
    intro f
    exact proposition16_ladder_count_proof hν f
  have ht : Tendsto (fun n : ℕ => weakLadderTail ν n * Λ n) atTop (𝓝 1) := by
    simpa only [Asymptotic, one_div, div_inv_eq_mul] using hscale
  have hc : Tendsto c atTop (𝓝 1) := by
    simpa only [c, inv_one] using ht.inv₀ one_ne_zero
  have hout := Theorem2.weakly_mul_one P X c Q hX hbase hc
  change Weakly (fun n => (walkLaw ν).map (fun ω => X n ω * c n)) Q.toMeasure at hout
  intro f
  apply (hout f).congr'
  have hp : ∀ᶠ n : ℕ in atTop, 0 < weakLadderTail ν n := by
    filter_upwards [ht.eventually_const_lt (show (0 : ℝ) < 1 by norm_num),
      eventually_gt_atTop (0 : ℕ)] with n hn hn0
    exact pos_of_mul_pos_left hn (hΛ.pos n (by exact_mod_cast hn0)).le
  filter_upwards [hp, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  congr 1
  apply Measure.map_congr
  filter_upwards with ω
  dsimp [X, c]
  field_simp [hn.ne', (hΛ.pos n (by exact_mod_cast hn0)).ne']

private theorem weakly_records_scaled_coupling (hν : HX ν L) {Λ : ℝ → ℝ} (hΛ : Slow Λ)
    (hscale : Asymptotic atTop (weakLadderTail ν) (fun n => 1 / Λ n)) : Weakly (fun n =>
      (couplingMeasure ν).map (fun q : CouplingSpace => (H n q.1 : ℝ) / Λ n)) expOne := by
  have h := weakly_records_scaled hν hΛ hscale
  intro f
  apply (h f).congr'
  filter_upwards [] with n
  have hmap : (couplingMeasure ν).map (fun q : CouplingSpace => (H n q.1 : ℝ) / Λ n) =
      ((couplingMeasure ν).map Prod.fst : Measure Increments).map
        (fun ω => (H n ω : ℝ) / Λ n) :=
    (Measure.map_map (((measurable_of_countable fun k : ℕ => (k : ℝ)).comp
      (Theorem2.measurable_H n)).div_const _) measurable_fst).symm
  have hfst : MeasurePreserving (Prod.fst : CouplingSpace → Increments)
      (couplingMeasure ν) (walkLaw ν) := by
    unfold couplingMeasure
    exact measurePreserving_fst
  rw [hmap, hfst.map_eq]

/-- The drift estimates bound the first-passage time and every jump before it. -/
private theorem splice_height_of_drift {n K : ℕ} (hn : 0 < n)
    {B : ℝ} (hB : 0 < B) (α β : Increments) (x : ℤ)
    (hα : ∀ j ≤ n, |(W α j : ℝ) / B + (j : ℝ) / n| ≤ 1 / 8)
    (hβ : ∀ j ≤ K * n, |(W β j : ℝ) / B + (j : ℝ) / n| ≤ 1 / 8)
    (hx : 1 / 2 < (x : ℝ) / B) (hxK : (x : ℝ) / B < K - 1 / 2)
    (hαskip : ∀ i, -1 ≤ α i) (hβskip : ∀ i, -1 ≤ β i) :
    Hstar (firstPassagePlaneTree
      (spliceIncrements (I n α) (reverseWalkPrefix (I n α) α) x β)) = recordCount α n := by
  let m := I n α
  let z := spliceIncrements m (reverseWalkPrefix m α) x β
  have hm : m ≤ n := (lastWeakLadder_mem n α).1
  have hsmall (ω : Increments) (j : ℕ)
      (hj : |(W ω j : ℝ) / B + (j : ℝ) / n| ≤ 1 / 8)
      (hj₁ : |(W ω (j + 1) : ℝ) / B + ((j + 1 : ℕ) : ℝ) / n| ≤ 1 / 8) :
      ω j < x := by
    have h₀ := (abs_le.mp hj).1
    have h₁ := (abs_le.mp hj₁).2
    rw [show W ω (j + 1) = W ω j + ω j from walkPath_succ _ _, Int.cast_add, add_div, Nat.cast_add, Nat.cast_one, add_div] at h₁
    have hy : (ω j : ℝ) / B ≤ 1 / 4 := by linarith [show 0 ≤ (1 : ℝ) / n by positivity]
    have hlt : (ω j : ℝ) / B < (x : ℝ) / B := hy.trans_lt (by linarith)
    exact_mod_cast (div_lt_div_iff_of_pos_right hB).mp hlt
  have hpre (i : ℕ) (hi : i ≤ m) : 0 ≤ W z i := by
    change 0 ≤ walkPath (spliceIncrements m (reverseWalkPrefix m α) x β) i
    rw [walkPath_splice_before _ _ _ _ _ hi, walkPath_reverseWalkPrefix _ hi]
    exact sub_nonneg.mpr ((lastWeakLadder_mem n α).2.2.1 _ (Nat.sub_le _ _))
  have hneg : W z (m + 1 + K * n) < 0 := by
    have h₁ := (abs_le.mp (hα m hm)).2
    have h₂ := (abs_le.mp (hβ (K * n) le_rfl)).2
    rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn.ne')] at h₂
    have hsum : ((W α m : ℝ) + x + W β (K * n)) / B < 0 := by
      rw [add_div, add_div]
      linarith [show 0 ≤ (m : ℝ) / n by positivity]
    change walkPath (spliceIncrements m (reverseWalkPrefix m α) x β) (m + 1 + K * n) < 0
    rw [walkPath_splice_after, walkPath_reverseWalkPrefix _ (le_rfl : m ≤ m),
      Nat.sub_self, walkPath_zero, sub_zero]
    rw [div_lt_iff₀ hB, zero_mul] at hsum
    exact_mod_cast hsum
  have hle : ζ z ≤ (↑(m + 1 + K * n) : ℕ∞) :=
    hittingAfter_le_of_mem (by omega) hneg
  have hfin : ζ z ≠ ⊤ := (hle.trans_lt (ENat.natCast_lt_top _)).ne
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp hfin
  have hNK : N ≤ m + 1 + K * n := ENat.natCast_le_natCast.mp (hN.trans_le hle)
  have hmN : m < N := by
    have hhit := hittingAfter_mem_set_of_ne_top
      (u := fun i (ω : Increments) => W ω i) (s := Iio (0 : ℤ)) (n := 1) hfin
    change W z (ζ z).untopA < 0 at hhit
    rw [← hN] at hhit
    exact lt_of_not_ge fun h => (not_lt_of_ge (hpre N h)) hhit
  have hbefore (i : ℕ) (hi : i < m) : z i < x := by
    dsimp [z]
    rw [spliceIncrements_apply_of_lt hi, reverseWalkPrefix, ite_eq_left hi]
    have hj : m - 1 - i < n := by omega
    exact hsmall α _ (hα _ hj.le) (hα _ (Nat.succ_le_of_lt hj))
  have hafter (i : ℕ) (hi : m < i) (hiN : i < N) : z i < x := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hi)
    have hj : j < K * n := by omega
    change spliceIncrements m (reverseWalkPrefix m α) x β (m + 1 + j) < x
    rw [show m + 1 + j = m + j + 1 by omega, spliceIncrements_apply_add]
    exact hsmall β _ (hβ _ hj.le) (hβ _ (Nat.succ_le_of_lt hj))
  have hmax : Theorem2.firstMaxJump_aux N z = m := by
    apply Theorem2.firstMaxJump_aux_eq hmN
    · intro i hi
      have hz : z m = x := spliceIncrements_apply_self _ _ _ _
      rw [hz]
      rcases lt_trichotomy i m with him | rfl | hmi
      · exact (hbefore _ him).le
      · rw [hz]
      · exact (hafter _ hmi hi).le
    · intro i hi
      simpa only [z, spliceIncrements_apply_self] using hbefore i hi
  have hskip (i : ℕ) (_ : i < N) : -1 ≤ z i := by
    rcases lt_trichotomy i m with hi | rfl | hi
    · dsimp [z]
      rw [spliceIncrements_apply_of_lt hi, reverseWalkPrefix, ite_eq_left hi]
      exact hαskip _
    · change -1 ≤ spliceIncrements m (reverseWalkPrefix m α) x β m
      rw [spliceIncrements_apply_self]
      have hxp : (0 : ℝ) < x := (div_pos_iff_of_pos_right hB).mp (by linarith)
      have : (0 : ℤ) ≤ x := by exact_mod_cast hxp.le
      omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hi)
      change -1 ≤ spliceIncrements m (reverseWalkPrefix m α) x β (m + 1 + j)
      rw [show m + 1 + j = m + j + 1 by omega, spliceIncrements_apply_add]
      exact hβskip _
  have := hstar_splice_eq_recordCount α β x hN.symm hskip hmax
  exact this.trans (recordCount_lastWeakLadder (n := n) (ω := α) (k := m) rfl)

private theorem inv_scale_tendsto_zero (hν : HX ν L) {Λ : ℝ → ℝ}
    (hscale : Asymptotic atTop (weakLadderTail ν) (fun n => 1 / Λ n)) :
    Tendsto (fun n : ℕ => 1 / Λ n) atTop (𝓝 0) := by
  have hΛ : Tendsto (fun n : ℕ => cauchyLambda ν n) atTop atTop :=
    (Theorem2.cauchyLambda_top hν).comp tendsto_natCast_atTop_atTop
  have hp := (Theorem2.cauchyLambda_tail hν).div_atTop hΛ
  have htail : Tendsto (weakLadderTail ν) atTop (𝓝 0) := by
    apply hp.congr
    intro n
    exact mul_div_cancel_right₀ _ (cauchyLambda_pos ν _).ne'
  have h := htail.div hscale one_ne_zero
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [hscale.eventually_const_lt (show (0 : ℝ) < 1 by norm_num)] with n hn
  change 0 < weakLadderTail ν n / (1 / Λ n) at hn
  exact div_div_cancel₀ (fun h => by simp [h] at hn)

private theorem weakly_transfer_tree (hμ : Hμ μ L) (ha : IsNorming (stepLaw μ) a)
    {F : ℕ → PlaneTree → ℝ} (h : Weakly (fun n =>
      (threeBlockLaw (stepLaw μ) a n).map (F n ∘ firstPassagePlaneTree)) expOne) :
    Weakly (fun n => (treeAtLeast μ n).map (F n)) expOne := by
  let ν := stepLaw μ
  let P (n : ℕ) := (conditionedPathLaw ν n).map W
  let Q (n : ℕ) := (cauchyThreeBlockLaw ν a n).map W
  let G (n : ℕ) := F n ∘ firstPassagePlaneTree ∘ Theorem6.positionsToIncrements
  have hG (n : ℕ) : Measurable (G n) :=
    (measurable_of_countable _).comp
      (measurable_firstPassagePlaneTree.comp Theorem6.measurable_positionsToIncrements)
  have heq (n : ℕ) (M : Measure Increments) : (M.map W).map (G n) =
      M.map (F n ∘ firstPassagePlaneTree) := by
    rw [Measure.map_map (hG n) measurable_walkPath_fun]
    congr 1
    funext ω
    simp [G, Theorem6.positionsToIncrements_walk]
  have hQ : Weakly (fun n => (Q n).toMeasure.map (G n)) expOne := by
    intro f
    simpa only [Q, ProbabilityMeasure.toMeasure_map, heq] using h f
  have hP := Theorem6.weakly_transfer_tv P Q G hG Theorem2.expOnePMF
    (theorem27_meander_tv_proof (Theorem6.hμ_to_HX hμ) ha) hQ
  have hm : LocallyFinite.offspringMean μ.toMeasure ≤ 1 := by
    rw [LocallyFinite.offspringMean_toMeasure, hμ.critical]
  have hTree (n : ℕ) : (P n).toMeasure.map (G n) = (treeAtLeast μ n).map (F n) := by
    dsimp only [P]
    rw [ProbabilityMeasure.toMeasure_map, heq,
      ← Measure.map_map (measurable_of_countable _) measurable_firstPassagePlaneTree]
    congr 1
    exact congrArg ProbabilityMeasure.toMeasure
      (map_firstPassagePlaneTree_conditionedPathLaw μ hm (Theorem6.hμ_pmf_one_ne_one hμ) n)
  change Weakly _ Theorem2.expOnePMF.toMeasure
  intro f
  simpa only [hTree] using hP f

private theorem coupled_height_error (hμ : Hμ μ L) (ha : IsNorming (stepLaw μ) a)
    {X : ℕ → ℝ → ℤ} {J : ℝ → ℝ} (hX : ∀ n, Measurable (X n)) (hJ : Measurable J)
    (hJlaw : BGW.Probability.RealCoupling.unitProbability.map J = JLaw)
    (hXJ : ∀ᵐ u ∂BGW.Probability.RealCoupling.unitProbability, 1 ≤ J u ∧
      Tendsto (fun n => (X n u : ℝ) / |b (stepLaw μ) a n|) atTop (𝓝 (J u))) :
    Tendsto (fun n => (couplingMeasure (stepLaw μ)).real {q : CouplingSpace |
      Hstar (firstPassagePlaneTree (spliceIncrements (I n q.1)
        (reverseWalkPrefix (I n q.1) q.1) (X n q.2.1) q.2.2)) ≠ recordCount q.1 n})
      atTop (𝓝 0) := by
  let ν := stepLaw μ
  have hν := Theorem6.hμ_to_HX hμ
  let P := walkLaw ν
  let U := BGW.Probability.RealCoupling.unitProbability
  let M := couplingMeasure ν
  let B n := |b ν a n|
  let : IsProbabilityMeasure M := by unfold M couplingMeasure walkLaw; infer_instance
  have hfst : MeasurePreserving Prod.fst M P := measurePreserving_fst
  have hmid : MeasurePreserving (fun q : CouplingSpace => q.2.1) M U :=
    (measurePreserving_fst (μ := U) (ν := P)).comp (measurePreserving_snd (μ := P))
  have hsnd : MeasurePreserving (fun q : CouplingSpace => q.2.2) M P :=
    (measurePreserving_snd (μ := U) (ν := P)).comp (measurePreserving_snd (μ := P))
  have hskip := BGW.Looptrees.ae_all_neg_one_le_iid_stepLaw μ
  have hnull : M {q : CouplingSpace | ¬ ((∀ i, -1 ≤ q.1 i) ∧
      (∀ i, -1 ≤ q.2.2 i) ∧ 1 ≤ J q.2.1)} = 0 := by
    apply ae_iff.mp
    filter_upwards [hfst.quasiMeasurePreserving.ae hskip, hsnd.quasiMeasurePreserving.ae hskip,
      hmid.quasiMeasurePreserving.ae (hXJ.mono fun _ h => h.1)] with q hα hβ hj
    exact ⟨hα, hβ, hj⟩
  have hB := Theorem30.absCenter_atTop hν ha
  have hmX (n : ℕ) : Measurable (fun u => (X n u : ℝ) / B n) :=
    ((measurable_of_countable fun x : ℤ => (x : ℝ)).comp (hX n)).div_const _
  have hxConv := tendstoInMeasure_of_tendsto_ae (fun n => (hmX n).aestronglyMeasurable)
    (hXJ.mono fun _ h => h.2)
  change Tendsto (fun n => M.real _) atTop (𝓝 0)
  rw [tendsto_order]
  refine ⟨fun l hl => Eventually.of_forall fun _ => hl.trans_le measureReal_nonneg, ?_⟩
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (4 / ε))
  let K := k + 1
  have hk1 : 1 ≤ (k : ℝ) := (le_max_left _ _).trans hk.le
  have htail : M.real {q : CouplingSpace | (k : ℝ) < J q.2.1} < ε / 4 := by
    have hmap : M.map (J ∘ fun q : CouplingSpace => q.2.1) = JLaw := by
      rw [← Measure.map_map hJ hmid.measurable, hmid.map_eq, hJlaw]
    calc
      _ = JLaw.real (Ioi (k : ℝ)) := by
        rw [← hmap, map_measureReal_apply (hJ.comp hmid.measurable) measurableSet_Ioi]
        rfl
      _ ≤ JLaw.real (Ici (k : ℝ)) := measureReal_mono Ioi_subset_Ici_self
        (by let : IsProbabilityMeasure JLaw := isProbabilityMeasure_paretoMeasure one_pos one_pos
            exact measure_ne_top _ _)
      _ = 1 / (k : ℝ) := by simpa using paretoJumpLaw_real_Ici one_pos one_pos hk1
      _ < ε / 4 := by
        rw [div_lt_iff₀ (zero_lt_one.trans_le hk1)]
        have hh := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hk)
        linarith
  let d (K n : ℕ) (ω : Increments) :=
    a n / B n * centeredRadius (ν := ν) (a := a) K n ω
  have hd (K n : ℕ) : Measurable (d K n) := (measurable_centeredRadius K n).const_mul _
  have hα := measure_error_comp hfst (hd 1) measurable_const
    (centeredRadius_scaled_inProbability hν ha 1) (1 / 8) (by norm_num)
  have hβ := measure_error_comp hsnd (hd K) measurable_const
    (centeredRadius_scaled_inProbability hν ha K) (1 / 8) (by norm_num)
  have hj := measure_error_comp hmid hmX hJ hxConv (1 / 8) (by norm_num)
  have small {E : ℕ → Set CouplingSpace} (ht : Tendsto (fun n => M (E n)) atTop (𝓝 0)) :
      ∀ᶠ n in atTop, M.real (E n) < ε / 4 := by
    apply ((ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mpr ht).eventually_lt_const
    positivity
  filter_upwards [small hα, small hβ, small hj, hB.eventually_gt_atTop 0,
    eventually_gt_atTop (0 : ℕ), uniform_drift_bound hν ha 1, uniform_drift_bound hν ha K]
    with n hαn hβn hjn hBn hn hdα hdβ
  let A := {q : CouplingSpace | 1 / 8 ≤ dist (d 1 n q.1) 0}
  let C := {q : CouplingSpace | 1 / 8 ≤ dist (d K n q.2.2) 0}
  let E := {q : CouplingSpace | 1 / 8 ≤ dist ((X n q.2.1 : ℝ) / B n) (J q.2.1)}
  let F := {q : CouplingSpace | (k : ℝ) < J q.2.1}
  let Z := {q : CouplingSpace | ¬ ((∀ i, -1 ≤ q.1 i) ∧ (∀ i, -1 ≤ q.2.2 i) ∧ 1 ≤ J q.2.1)}
  have hsub : {q : CouplingSpace |
      Hstar (firstPassagePlaneTree (spliceIncrements (I n q.1)
        (reverseWalkPrefix (I n q.1) q.1) (X n q.2.1) q.2.2)) ≠ recordCount q.1 n} ⊆
      (A ∪ C) ∪ (E ∪ F) ∪ Z := by
    intro q hq
    by_contra! hbad
    simp only [A, C, E, F, Z, mem_union, mem_ofPred_eq, not_or, not_le, not_lt, not_not,
      Real.dist_eq, sub_zero] at hbad
    apply hq
    apply splice_height_of_drift (B := B n) hn hBn
    · intro j hj
      exact (hdα q.1 j (by simpa using hj)).trans
        ((le_abs_self _).trans hbad.1.1.1.le)
    · intro j hj
      exact (hdβ q.2.2 j hj).trans ((le_abs_self _).trans hbad.1.1.2.le)
    · linarith [(abs_lt.mp hbad.1.2.1).1, hbad.2.2.2]
    · have hcast : (K : ℝ) = k + 1 := by simp [K]
      rw [hcast]
      linarith [(abs_lt.mp hbad.1.2.1).2, hbad.1.2.2]
    · exact hbad.2.1
    · exact hbad.2.2.1
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans_lt ?_
  have hsum : M.real ((A ∪ C) ∪ (E ∪ F) ∪ Z) ≤
      (M.real A + M.real C) + (M.real E + M.real F) + M.real Z :=
    (measureReal_union_le _ _).trans (add_le_add_left
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _)
        (measureReal_union_le _ _))) _)
  have hz : M.real Z = 0 := by
    change (M Z).toReal = 0
    rw [show M Z = 0 from hnull, ENNReal.toReal_zero]
  change M.real A < ε / 4 at hαn
  change M.real C < ε / 4 at hβn
  change M.real E < ε / 4 at hjn
  exact hsum.trans_lt (by linarith)

private theorem weakly_threeBlock_height (hμ : Hμ μ L) (ha : IsNorming (stepLaw μ) a)
    {Λ : ℝ → ℝ} (hΛ : Slow Λ)
    (hscale : Asymptotic atTop (weakLadderTail (stepLaw μ)) (fun n => 1 / Λ n)) :
    Weakly (fun n => (threeBlockLaw (stepLaw μ) a n).map
      (fun ω => (Hstar (firstPassagePlaneTree ω) : ℝ) / Λ n)) expOne := by
  let ν := stepLaw μ
  have hν := Theorem6.hμ_to_HX hμ
  let B n := |b ν a n|
  have hB := Theorem30.absCenter_atTop hν ha
  obtain ⟨X, J, hX, hJ, hXlaw, hJlaw, hXJ⟩ := tailJump_coupling hν hB
  let M : ProbabilityMeasure CouplingSpace :=
    ⟨couplingMeasure ν, by unfold couplingMeasure walkLaw; infer_instance⟩
  let z (n : ℕ) (q : CouplingSpace) :=
    spliceIncrements (I n q.1) (reverseWalkPrefix (I n q.1) q.1) (X n q.2.1) q.2.2
  let F (n : ℕ) (ω : Increments) := (Hstar (firstPassagePlaneTree ω) : ℝ) / Λ n
  let G (n : ℕ) (q : CouplingSpace) := (H n q.1 : ℝ) / Λ n
  have hz (n : ℕ) : Measurable (z n) := measurable_splice_reversed n (hX n)
  have hF (n : ℕ) : Measurable (F n) :=
    (measurable_of_countable (fun t : PlaneTree => (Hstar t : ℝ) / Λ n)).comp
      measurable_firstPassagePlaneTree
  have hG (n : ℕ) : Measurable (G n) :=
    (((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (Theorem2.measurable_H n)).comp measurable_fst).div_const _
  have hGlim : Tendsto (fun n => M.map (G n)) atTop (𝓝 Theorem2.expOnePMF) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
      (weakly_records_scaled_coupling hν hΛ hscale)
  have hback := coupled_height_error hμ ha hX hJ hJlaw hXJ
  have herr (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n => M.toMeasure.real
      {q | ε < dist (F n (z n q)) (G n q)}) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hback
    filter_upwards [(inv_scale_tendsto_zero hν hscale).eventually
      (Metric.ball_mem_nhds _ hε)] with n hn
    refine measureReal_mono (fun q hq he => ?_) (measure_ne_top _ _)
    change Hstar (firstPassagePlaneTree (z n q)) = recordCount q.1 n at he
    change ε < dist (F n (z n q)) (G n q) at hq
    simp only [F, G, H, he, Nat.cast_add, Nat.cast_one, add_div, Real.dist_eq,
      sub_add_cancel_left, abs_neg] at hq
    rw [Real.dist_eq, sub_zero] at hn
    exact (not_lt_of_ge hn.le) hq
  have h := BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability (fun _ => M)
    (fun n => (hF n).comp (hz n)) hG herr hGlim
  have hw := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
  have hrow : ∀ᶠ n in atTop, M.toMeasure.map (z n) = threeBlockLaw ν a n := by
    filter_upwards [hXlaw] with n hn
    change M.toMeasure.map (z n) = (cauchyThreeBlockLaw ν a n).toMeasure
    rw [show M.toMeasure.map (z n) = _ from map_reversed_splice hν n (B n) (hX n) hn,
      cauchyThreeBlockLaw_toMeasure]
    congr 1
    funext j
    rw [oneBigJumpAtLaw_toMeasure, Nat.cast_one, mul_one, iidStepLaw_toMeasure]
    rfl
  intro f
  apply (hw f).congr'
  filter_upwards [hrow] with n hn
  rw [ProbabilityMeasure.toMeasure_map, ← Measure.map_map (hF n) (hz n), hn]

/-- Theorem 5 (`thm:height-tail`). -/
theorem theorem5_height_proof (hμ : Hμ μ L) {Λ : ℝ → ℝ} (hΛ : Slow Λ)
    (hscale : Asymptotic atTop (weakLadderTail (stepLaw μ)) (fun n => 1 / Λ n)) :
    Weakly (fun n => (treeAtLeast μ n).map (fun t => (Hstar t : ℝ) / Λ n)) expOne := by
  have ha : IsNorming (stepLaw μ) (canonicalA (stepLaw μ)) :=
    tendsto_mul_tail_tailQuantile _ (CauchyFunctionalLimit.indexOneStepLaw (Theorem6.hμ_to_HX hμ))
  exact weakly_transfer_tree hμ ha (weakly_threeBlock_height hμ ha hΛ hscale)

/-- Theorem 5 (`thm:height-tail`). -/
theorem theorem5_height_with_local_scale_proof (hμ : Hμ μ L) {Λ : ℝ → ℝ} (hΛ : Slow Λ)
    (hlocal : Weakly (fun n => (treeExact μ n).map (fun t => (Hstar t : ℝ) / Λ n)) expOne) :
    Weakly (fun n => (treeAtLeast μ n).map (fun t => (Hstar t : ℝ) / Λ n)) expOne :=
  Theorem5.transfer_local_height hμ hΛ hlocal

end CriticalCauchyCondensation

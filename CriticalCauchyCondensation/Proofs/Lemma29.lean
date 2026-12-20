module

public import CriticalCauchyCondensation.Proofs.CauchyFunctionalLimit

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccLemma29ListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccLemma29GHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccLemma29MapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Lemma29

/-- A vanishing upper-window probability forces the window to diverge: otherwise the
last-ladder CDF at level `1 / 2` would have to approach one along a subsequence. -/
private theorem tendsto_atTop_of_window (hν : HX ν L) (ha : IsNorming ν a) {x : ℕ → ℕ}
    (hwindow : Tendsto (fun n => (walkLaw ν).real {ω | x n ≤ I n ω}) atTop (𝓝 0)) :
    Tendsto x atTop atTop := by
  have : IsProbabilityMeasure (walkLaw ν) := by
    unfold walkLaw
    infer_instance
  have hs := CauchyFunctionalLimit.indexOneStepLaw hν
  have hcdf := cauchy_lastLadder_lambda_ratio hs hν.centered hν.slow.pos
    hν.slow.measurable hν.slow.variation hν.tail ha
    (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have htail : Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => ν).real
      {ω | (1 / 2 : ℝ) < cauchyLambda ν (I n ω) / cauchyLambda ν n}) atTop
      (𝓝 (1 - 1 / 2 : ℝ)) := by
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hcdf
    apply hlim.congr'
    filter_upwards [] with n
    have hm : MeasurableSet {ω : ℕ → ℤ |
        cauchyLambda ν (I n ω) / cauchyLambda ν n ≤ (1 / 2 : ℝ)} := by
      apply measurableSet_le
      · exact ((monotone_cauchyLambda ν).measurable.comp
          ((measurable_of_countable _).comp (measurable_lastWeakLadder n) :
            Measurable (fun ω : ℕ → ℤ => (I n ω : ℝ)))).div_const _
      · exact measurable_const
    rw [show {ω : ℕ → ℤ | (1 / 2 : ℝ) < cauchyLambda ν (I n ω) / cauchyLambda ν n} =
      {ω | cauchyLambda ν (I n ω) / cauchyLambda ν n ≤ (1 / 2 : ℝ)}ᶜ by
        ext; simp, measureReal_compl hm, probReal_univ]
  have hΛtop : Tendsto (fun n : ℕ => cauchyLambda ν n) atTop atTop :=
    (tendsto_cauchyLambda_atTop hs hν.centered).comp tendsto_natCast_atTop_atTop
  rw [tendsto_atTop]
  intro q
  by_contra hq
  rw [not_eventually] at hq
  let M := ∑ i ∈ Finset.range q, cauchyLambda ν i
  have hM : Tendsto (fun n : ℕ => M / cauchyLambda ν n) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := M)).div_atTop hΛtop
  have hev := htail.eventually_const_lt
    (show (1 / 4 : ℝ) < 1 - 1 / 2 by norm_num)
  have hev' := hwindow.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)
  have hevM := hM.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨n, hnx, hn⟩ := (hq.and_eventually (hev.and (hev'.and hevM))).exists
  rcases hn with ⟨hntail, hnwindow, hnM⟩
  have hIq : ∀ i < q, cauchyLambda ν i / cauchyLambda ν n ≤ 1 / 2 := by
    intro i hi
    have hiM : cauchyLambda ν i ≤ M := by
      change cauchyLambda ν (i : ℝ) ≤ ∑ j ∈ Finset.range q, cauchyLambda ν j
      exact Finset.single_le_sum (f := fun j : ℕ => cauchyLambda ν (j : ℝ))
        (fun j _ => (cauchyLambda_pos ν j).le) (Finset.mem_range.mpr hi)
    exact (div_le_div_of_nonneg_right hiM (cauchyLambda_pos ν n).le).trans hnM.le
  have hsub : {ω : ℕ → ℤ | (1 / 2 : ℝ) < cauchyLambda ν (I n ω) / cauchyLambda ν n} ⊆
      {ω | x n ≤ I n ω} := by
    intro ω hω
    by_contra hnot
    have hI : I n ω < q := (Nat.lt_of_not_ge hnot).trans (Nat.lt_of_not_ge hnx)
    exact (not_lt_of_ge (hIq (I n ω) hI)) hω
  have hmass := measureReal_mono hsub (measure_ne_top (walkLaw ν) _)
  change (1 / 4 : ℝ) < (walkLaw ν).real
    {ω | (1 / 2 : ℝ) < cauchyLambda ν (I n ω) / cauchyLambda ν n} at hntail
  linarith

private theorem walkPath_sub_pred (ω : ℕ → ℤ) {i : ℕ} (hi : 0 < i) :
    walkPath ω i - walkPath ω (i - 1) = ω (i - 1) := by
  rw [show i = (i - 1) + 1 by omega, walkPath_succ]
  simp

/-- The path cylinder of the statement is the image under `walkPath` of the library's increment event. -/
private theorem preimage_G (ν : Measure ℤ) [IsProbabilityMeasure ν] (a : ℕ → ℝ)
    (x : ℕ → ℕ) (n : ℕ) :
    walkPath ⁻¹' G ν a x n = cauchyGoodEvent ν a x n := by
  ext ω
  simp only [G, cauchyGoodEvent, prefixEvent, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hnonneg, i, ⟨hi0, himin, hiLarge⟩, hiUnique⟩
    have hdiff : ((walkPath ω i - walkPath ω (i - 1) : ℤ) : ℝ) =
        (ω (i - 1) : ℝ) := by rw [walkPath_sub_pred ω hi0]
    refine ⟨fun k hk => hnonneg k (by omega), i - 1,
      ⟨by omega, by omega, by exact hdiff ▸ hiLarge⟩, ?_⟩
    intro j hj
    have hj' : 0 < j + 1 ∧ j + 1 ≤ min (x n) n ∧
        |b ν a n| ≤ ((walkPath ω (j + 1) - walkPath ω (j + 1 - 1) : ℤ) : ℝ) := by
      refine ⟨by omega, by omega, ?_⟩
      rw [walkPath_sub_pred ω (show 0 < j + 1 by omega)]
      simpa using hj.2.2
    have := hiUnique (j + 1) hj'
    omega
  · rintro ⟨hnonneg, j, ⟨hjx, hjn, hjLarge⟩, hjUnique⟩
    have hdiff : ((walkPath ω (j + 1) - walkPath ω (j + 1 - 1) : ℤ) : ℝ) =
        (ω j : ℝ) := by
      rw [walkPath_succ]
      simp
    refine ⟨fun i hi => hnonneg i (by omega), j + 1,
      ⟨by omega, by omega, by exact hdiff ▸ hjLarge⟩, ?_⟩
    intro i hi
    have hi0 : 0 < i := hi.1
    have hdiffi : ((walkPath ω i - walkPath ω (i - 1) : ℤ) : ℝ) =
        (ω (i - 1) : ℝ) := by rw [walkPath_sub_pred ω hi0]
    have hj' : i - 1 < x n ∧ i - 1 < n ∧ |truncCentering ν a n| ≤ (ω (i - 1) : ℝ) := by
      refine ⟨by omega, by omega, ?_⟩
      exact hdiffi ▸ hi.2.2
    have := hjUnique (i - 1) hj'
    omega

private theorem measurableSet_G (ν : Measure ℤ) [IsProbabilityMeasure ν] (a : ℕ → ℝ)
    (x : ℕ → ℕ) (n : ℕ) : MeasurableSet (G ν a x n) := by
  let m := min (x n) n
  let Jump : ℕ → Set (ℕ → ℤ) := fun k =>
    {w | |b ν a n| ≤ ((w k - w (k - 1) : ℤ) : ℝ)}
  have hJump (k : ℕ) : MeasurableSet (Jump k) :=
    measurableSet_le measurable_const (by fun_prop)
  have hunique : MeasurableSet {w : ℕ → ℤ | ∃! k : ℕ,
      (1 ≤ k ∧ k ≤ m) ∧ |b ν a n| ≤ ((w k - w (k - 1) : ℤ) : ℝ)} := by
    have heq : {w : ℕ → ℤ | ∃! k : ℕ,
        (1 ≤ k ∧ k ≤ m) ∧ |b ν a n| ≤ ((w k - w (k - 1) : ℤ) : ℝ)} =
        ⋃ k ∈ Finset.Icc 1 m, Jump k ∩ ⋂ l ∈ Finset.Icc 1 m,
          (Jump l)ᶜ ∪ {w | l = k} := by
      ext v
      simp only [Set.mem_ofPred_eq, ExistsUnique, Set.mem_iUnion, Finset.mem_Icc,
        Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_union, Jump]
      constructor
      · rintro ⟨k, ⟨hk, hPk⟩, huniq⟩
        refine ⟨k, hk, hPk, fun l hl => ?_⟩
        by_cases hPl : |b ν a n| ≤ ((v l - v (l - 1) : ℤ) : ℝ)
        · exact Or.inr (huniq l ⟨hl, hPl⟩)
        · exact Or.inl hPl
      · rintro ⟨k, hk, hPk, huniq⟩
        refine ⟨k, ⟨hk, hPk⟩, fun l hl => ?_⟩
        rcases huniq l hl.1 with hnl | hlk
        · exact (hnl hl.2).elim
        · exact hlk
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun k _ => (hJump k).inter <|
      Finset.measurableSet_biInter _ fun l _ =>
        (hJump l).compl.union (by by_cases h : l = k <;> simp [h])
  have hnonneg : MeasurableSet {w : ℕ → ℤ | ∀ i ≤ n, 0 ≤ w i} := by
    rw [show {w : ℕ → ℤ | ∀ i ≤ n, 0 ≤ w i} =
      ⋂ i ∈ Finset.range (n + 1), {w | 0 ≤ w i} by ext; simp]
    exact Finset.measurableSet_biInter _ fun i _ =>
      measurableSet_le measurable_const (measurable_pi_apply i)
  apply hnonneg.inter
  apply hunique.congr
  ext v
  simp only [Set.mem_ofPred_eq, ExistsUnique]
  constructor
  · rintro ⟨k, ⟨⟨hk1, hkm⟩, hkL⟩, hu⟩
    refine ⟨k, ⟨by omega, hkm, hkL⟩, fun l hl => hu l ?_⟩
    exact ⟨⟨by omega, hl.2.1⟩, hl.2.2⟩
  · rintro ⟨k, ⟨hk0, hkm, hkL⟩, hu⟩
    refine ⟨k, ⟨⟨by omega, hkm⟩, hkL⟩, fun l hl => hu l ?_⟩
    exact ⟨by omega, hl.1.2, hl.2⟩

end Lemma29

/-- Lemma 29 (`lem:PFCauchy`). -/
theorem lemma29_good_event_proof (hν : HX ν L) (ha : IsNorming ν a) (x : ℕ → ℕ)
    (hsub : Tendsto (fun n : ℕ => (x n : ℝ) / n) atTop (𝓝 0))
    (hwindow : Tendsto (fun n => (walkLaw ν).real {ω | x n ≤ I n ω}) atTop (𝓝 0)) :
    Tendsto (fun n => (νn ν a n).real (G ν a x n)) atTop (𝓝 1) := by
  have hs := CauchyFunctionalLimit.indexOneStepLaw hν
  have hx := Lemma29.tendsto_atTop_of_window hν ha hwindow
  have hgood := cauchyThreeBlock_mem_goodEvent_tendsto_one hs hν.centered hν.slow.pos
    hν.slow.measurable hν.slow.variation hν.tail ha hx hsub hwindow
  apply hgood.congr'
  filter_upwards [] with n
  rw [νn, measureReal_def, measureReal_def, Measure.map_apply measurable_walkPath_fun
    (Lemma29.measurableSet_G ν a x n), Lemma29.preimage_G]

end CriticalCauchyCondensation

module

public import CriticalCauchyCondensation.Defs
public import BGW.Probability.PoissonCharacterizationBasic
public import BGW.StableTrees.StableJumpCompensation
import all BGW.Probability.Levy.CadlagLaw
import all BGW.StableTrees.StableProcessMarkovAux
import all BGW.StableTrees.LargeJumpAmplitudeProbAux
import CriticalCauchyCondensation.Proofs.CauchyFunctionalLimit

public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccWindowsListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccWindowsGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccWindowsMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}

variable [IsProbabilityMeasure ν]

namespace CauchyJumps

open BGW.Probability BGW.Probability.Levy BGW.StableTrees.LargeJumpAmplitude

private theorem inc_law {P : Measure DLoc} (hP : IsCauchyProcess P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    P.map (fun f => DLoc.eval t f - DLoc.eval s f) =
      (CauchyFunctionalLimit.incrementLaw (t - s) : Measure ℝ) := by
  let v : Fin 2 → ℝ≥0 := ![s, t]
  have hv : Monotone v := Fin.monotone_iff_le_succ.mpr (fun i => by
    have hi : i = 0 := Fin.eq_zero i
    subst i
    exact hst)
  have h := (hP.2.2 1 v hv).2 0
  change P.map (fun f => DLoc.eval t f - DLoc.eval s f) =
    cauchyIncrement ((t : ℝ) - (s : ℝ)) at h
  simpa only [CauchyFunctionalLimit.incrementLaw, ProbabilityMeasure.toMeasure_map,
    NNReal.coe_sub hst, cauchyIncrement] using h

private theorem iIndepFun_map_iff {X Y E : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace E]
    {P : Measure X} [IsProbabilityMeasure P] {g : X → Y} (hg : Measurable g)
    {n : ℕ} {F : Fin n → Y → E} (hF : ∀ i, Measurable (F i)) :
    iIndepFun F (P.map g) ↔ iIndepFun (fun i => F i ∘ g) P := by
  let _ : IsProbabilityMeasure (P.map g) := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hF i).aemeasurable),
    iIndepFun_iff_map_fun_eq_pi_map (fun i => ((hF i).comp hg).aemeasurable)]
  rw [Measure.map_map (Measurable.of_eval hF) hg]
  simp_rw [Measure.map_map (hF _) hg]
  rfl

private theorem withinHorizon {P : Measure DLoc} (hP : IsCauchyProcess P) (n : ℕ) :
    WithinHorizonLaw CauchyFunctionalLimit.incrementLaw n
      (ProbabilityMeasure.map ⟨P, hP.1⟩ (DLoc.restrict (nnHorizon n))) := by
  let _ : IsProbabilityMeasure P := hP.1
  let R : ProbabilityMeasure DLoc := ⟨P, hP.1⟩
  let T := nnHorizon n
  let g : DLoc → D (horizon n) ℝ := DLoc.restrict T
  let K : Measure (D (horizon n) ℝ) := (R.map g).val
  have hr : Measurable g := DLoc.measurable_restrict T
  have hK : K = P.map g := ProbabilityMeasure.toMeasure_map _
  refine ⟨?_, ?_, ?_⟩
  · let z : Icc (0 : ℝ) (horizon n) := ⟨0, le_rfl, (nnHorizon n).2⟩
    change K.map (fun p => p z) = _
    rw [hK, Measure.map_map (BGW.Skorokhod.measurable_eval z) hr]
    exact hP.2.1
  · intro k t ht
    let v (i : Fin (k + 1)) := horizonTime (t i)
    have hv : Monotone v := fun _ _ h => ht h
    let F (i : Fin k) (p : D (horizon n) ℝ) := p (t i.succ) - p (t i.castSucc)
    have hF (i : Fin k) : Measurable (F i) :=
      (BGW.Skorokhod.measurable_eval _).sub (BGW.Skorokhod.measurable_eval _)
    change iIndepFun F K
    rw [hK]
    exact (iIndepFun_map_iff hr hF).2 (hP.2.2 k v hv).1
  · intro s t hst
    change K.map (fun p => p t - p s) = _
    have hm : Measurable (fun p : D (horizon n) ℝ => p t - p s) :=
      (BGW.Skorokhod.measurable_eval t).sub (BGW.Skorokhod.measurable_eval s)
    rw [hK, Measure.map_map hm hr]
    exact inc_law hP (show horizonTime s ≤ horizonTime t from hst)

private theorem law_unique {P Q : Measure DLoc} (hP : IsCauchyProcess P)
    (hQ : IsCauchyProcess Q) : P = Q := by
  let _ : IsProbabilityMeasure P := hP.1
  have hmap (n : ℕ) : P.map (DLoc.restrict (nnHorizon n)) =
      Q.map (DLoc.restrict (nnHorizon n)) := by
    exact congrArg ProbabilityMeasure.toMeasure
      (withinHorizonLaw_unique _ n (withinHorizon hP n) (withinHorizon hQ n))
  apply DLoc.measure_ext_of_restrict
  intro n
  have h : (n : ℝ≥0) ≤ nnHorizon n := by
    change (n : ℝ) ≤ (n : ℝ) + 1
    linarith
  let j : D (horizon n) ℝ → D ((n : ℝ≥0) : ℝ) ℝ :=
    Skorokhod.restrict (show (n : ℝ≥0).val ≤ (nnHorizon n).val from h)
  have hj : Measurable j := Skorokhod.measurable_restrict _
  have he : j ∘ DLoc.restrict (nnHorizon n) = DLoc.restrict (n : ℝ≥0) :=
    funext fun f => (DLoc.restrict_restrict h f).symm
  let g : DLoc → D (horizon n) ℝ := DLoc.restrict (nnHorizon n)
  have hg : Measurable g := DLoc.measurable_restrict (nnHorizon n)
  have hn := congrArg (Measure.map j) (show P.map g = Q.map g from hmap n)
  have hcomp : j ∘ g = DLoc.restrict (n : ℝ≥0) := he
  simpa only [Measure.map_map hj hg, hcomp] using hn

private theorem shift_process {P : Measure DLoc} (hP : IsCauchyProcess P) (s : ℝ≥0) :
    IsCauchyProcess (P.map (DLoc.shift s)) := by
  let _ : IsProbabilityMeasure P := hP.1
  have hm := DLoc.measurable_shift_fixed s
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ?_, ?_⟩
  · rw [Measure.map_map (DLoc.measurable_eval 0) hm]
    simp [Function.comp_def, DLoc.eval_shift]
  · intro n t ht
    let v (i : Fin (n + 1)) := s + t i
    have hv : Monotone v := fun _ _ hij => add_le_add_right (ht hij) s
    let F (i : Fin n) (f : DLoc) := DLoc.eval (t i.succ) f - DLoc.eval (t i.castSucc) f
    have hF (i : Fin n) : Measurable (F i) :=
      (DLoc.measurable_eval _).sub (DLoc.measurable_eval _)
    have he (i : Fin n) :
        F i ∘ DLoc.shift s = fun f => DLoc.eval (v i.succ) f - DLoc.eval (v i.castSucc) f := by
      funext f
      simp only [F, Function.comp_apply, DLoc.eval_shift, v]
      ring
    change iIndepFun F _ ∧ _
    constructor
    · exact (iIndepFun_map_iff hm hF).2 (by
        simp_rw [he]
        exact (hP.2.2 n v hv).1)
    · intro i
      rw [Measure.map_map (hF i) hm, he i]
      simpa only [v, NNReal.coe_add, add_sub_add_left_eq_sub] using (hP.2.2 n v hv).2 i

private theorem map_shift {P : Measure DLoc} (hP : IsCauchyProcess P) (s : ℝ≥0) :
    P.map (DLoc.shift s) = P := law_unique (shift_process hP s) hP

-- The finite-dimensional past/future argument is adapted from BGW.StableTrees.StableProcessMarkovAux.
private theorem indep_finite {P : Measure DLoc} (hP : IsCauchyProcess P) (s : ℝ≥0)
    (I : Finset (Iic s)) (J : Finset ℝ≥0) :
    IndepFun (fun (f : DLoc) (i : I) => DLoc.eval i.1.1 f)
      (fun (f : DLoc) (j : J) => DLoc.eval j.1 (DLoc.shift s f)) P := by
  classical
  let _ : IsProbabilityMeasure P := hP.1
  let U : Finset ℝ≥0 := ({0, s} ∪ I.image Subtype.val) ∪ J.image (s + ·)
  have h0U : 0 ∈ U := by simp [U]
  have hsU : s ∈ U := by simp [U]
  have hIU (i : I) : i.1.1 ∈ U := by simp [U, Finset.mem_image_of_mem _ i.2]
  have hJU (j : J) : s + j.1 ∈ U := by simp [U, Finset.mem_image_of_mem _ j.2]
  let n := U.card - 1
  have hcard : U.card = n + 1 := by
    have := Finset.card_pos.mpr ⟨0, h0U⟩
    dsimp [n]
    omega
  let e := U.orderIsoOfFin hcard
  let t (i : Fin (n + 1)) := (e i).val
  have ht : StrictMono t := e.strictMono
  let index (x : ℝ≥0) (hx : x ∈ U) := e.symm ⟨x, hx⟩
  let a (i : I) := index i.1.1 (hIU i)
  let b (j : J) := index (s + j.1) (hJU j)
  let c := index s hsU
  have ht_index (x : ℝ≥0) (hx : x ∈ U) : t (index x hx) = x :=
    congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  have hta (i : I) : t (a i) = i.1.1 := ht_index _ _
  have htb (j : J) : t (b j) = s + j.1 := ht_index _ _
  have htc : t c = s := ht_index _ _
  have ht0 : t 0 = 0 := by
    apply le_antisymm _ bot_le
    exact (ht.monotone (Fin.zero_le (index 0 h0U))).trans_eq (ht_index 0 h0U)
  let A : Set (Fin n) := {i | i.succ ≤ c}
  let B : Set (Fin n) := {i | c ≤ i.castSucc}
  have hab : Disjoint A B := Set.disjoint_left.mpr fun _ ha hb =>
    (not_lt_of_ge ha) (lt_of_le_of_lt hb Fin.castSucc_lt_succ)
  let inc (f : DLoc) (i : Fin n) := DLoc.eval (t i.succ) f - DLoc.eval (t i.castSucc) f
  have hm (i : Fin n) : Measurable (fun f => inc f i) :=
    (DLoc.measurable_eval _).sub (DLoc.measurable_eval _)
  have hind := ((hP.2.2 n t ht.monotone).1).indepFun_set A B hab hm
  let past (x : A → ℝ) (i : I) :=
    initialSum (a i) (fun k => if hk : k ∈ A then x ⟨k, hk⟩ else 0)
  let future (x : B → ℝ) (j : J) :=
    intervalSum c (b j) (fun k => if hk : k ∈ B then x ⟨k, hk⟩ else 0)
  have hmp : Measurable past := Measurable.of_eval fun i => by
    simp only [past, initialSum]
    fun_prop
  have hmf : Measurable future := Measurable.of_eval fun j => by
    simp only [future, intervalSum]
    fun_prop
  have hstart : ∀ᵐ f ∂P, DLoc.eval 0 f = 0 := by
    have hs : MeasurableSet {x : ℝ | x = 0} := measurableSet_singleton 0
    rw [← ae_map_iff (DLoc.measurable_eval 0).aemeasurable hs, hP.2.1, ae_dirac_iff hs]
  refine (hind.comp hmp hmf).congr ?_ ?_
  · filter_upwards [hstart] with f hf
    funext i
    have hai : a i ≤ c := ht.le_iff_le.mp (by rw [hta, htc]; exact i.1.2)
    have hsum : past (fun k : A => inc f k) i = initialSum (a i) (inc f) := by
      unfold past initialSum
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k.succ ≤ a i
      · have hkA : k ∈ A := hk.trans hai
        simp [hk, hkA]
      · simp [hk]
    change past (fun k : A => inc f k) i = _
    rw [hsum, initialSum_apply (a i) (fun q => DLoc.eval (t q) f), hta, ht0, hf, sub_zero]
  · filter_upwards [] with f
    funext j
    have hcj : c ≤ b j := ht.le_iff_le.mp (by rw [htc, htb]; exact le_self_add)
    have hsum : future (fun k : B => inc f k) j = intervalSum c (b j) (inc f) := by
      unfold future intervalSum
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : c ≤ k.castSucc ∧ k.succ ≤ b j
      · have hkB : k ∈ B := hk.1
        simp [hk, hkB]
      · simp [hk]
    change future (fun k : B => inc f k) j = _
    rw [hsum, intervalSum_eq _ _ hcj,
      initialSum_apply (b j) (fun q => DLoc.eval (t q) f),
      initialSum_apply c (fun q => DLoc.eval (t q) f), htc, htb, DLoc.eval_shift]
    ring

private theorem indep_raw_shift {P : Measure DLoc} (hP : IsCauchyProcess P) (s : ℝ≥0) :
    Indep (DLoc.rawFiltration s) (MeasurableSpace.comap (DLoc.shift s) inferInstance) P := by
  let _ : IsProbabilityMeasure P := hP.1
  have h := IndepFun.process_indepFun_process
    (X := fun (i : Iic s) => DLoc.eval i.1)
    (Y := fun (j : ℝ≥0) => DLoc.eval j ∘ DLoc.shift s)
    (fun _ => DLoc.measurable_eval _)
    (fun j => (DLoc.measurable_eval j).comp (DLoc.measurable_shift_fixed s))
    (indep_finite hP s)
  change Indep _ _ P at h
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp, Function.comp_def] at h
  have hpast :
      (⨆ i : Iic s, MeasurableSpace.comap (DLoc.eval i.1) inferInstance) =
        DLoc.rawFiltration s := by
    change _ = ⨆ t ≤ s, MeasurableSpace.comap (DLoc.eval t) inferInstance
    exact iSup_subtype
  have hfuture :
      MeasurableSpace.comap (DLoc.shift s) (inferInstance : MeasurableSpace DLoc) =
        ⨆ j : ℝ≥0, MeasurableSpace.comap (fun f => DLoc.eval j (DLoc.shift s f)) inferInstance := by
    change (⨆ j : ℝ≥0, MeasurableSpace.comap (DLoc.eval j) inferInstance).comap _ = _
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def]
  rw [hfuture, ← hpast]
  exact h

private theorem measurable_stop_raw (s : ℝ≥0) :
    Measurable[DLoc.rawFiltration s] (stopLoc s) := by
  rw [measurable_iff_comap_le]
  change (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance).comap _ ≤ _
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro t
  rw [MeasurableSpace.comap_comp]
  exact le_iSup_of_le (min t s) (le_iSup_of_le (min_le_right _ _) le_rfl)

-- The pathwise window identities are from BGW.StableTrees.LargeJumpAmplitudeProbAux.
theorem isTimeSimpleLevy_cauchy {P : Measure DLoc} (hP : IsCauchyProcess P) :
    IsTimeSimpleLevy P physicalJumpMeasure := by
  classical
  let _ : IsProbabilityMeasure P := hP.1
  refine ⟨measurable_physicalJumpMeasure, ae_of_all _ physicalJumpMeasure_zero_prod, ?_, ?_, ?_, ?_⟩
  · filter_upwards [] with f
    let atom : physicalJumpSet f → ℝ≥0 × ℝ := fun s => (s, physicalJumpSize f s)
    let e : physicalJumpSet f ≃ Set.range atom := Equiv.ofInjective atom fun s t h =>
      Subtype.ext (congrArg Prod.fst h)
    let _ := (countable_physicalJumpSet f).to_subtype
    exact ⟨Set.range atom, countable_range atom, Measure.sum_comp_equiv e
      (fun p : Set.range atom => Measure.dirac (p : ℝ≥0 × ℝ))⟩
  · filter_upwards [] with f
    intro s
    rw [physicalJumpMeasure_eq_encard f ((measurableSet_singleton s).prod MeasurableSet.univ)]
    have hcard : {r | r ∈ physicalJumpSet f ∧
        (r, physicalJumpSize f r) ∈ ({s} ×ˢ univ : Set (ℝ≥0 × ℝ))}.encard ≤ 1 := by
      apply Set.encard_le_one_iff_subsingleton.mpr
      intro a ha b hb
      exact ha.2.1.trans hb.2.1.symm
    simpa using ENat.toENNReal_mono hcard
  · intro a h
    have hm : Measurable (fun f => windowShift 0 h (physicalJumpMeasure f)) :=
      measurable_windowShift measurable_physicalJumpMeasure _ _
    have he : (fun f => windowShift a (a + h) (physicalJumpMeasure f)) =
        (fun f => windowShift 0 h (physicalJumpMeasure f)) ∘ DLoc.shift a := by
      funext f
      have hw := windowRestrict_tail (b := a + h) (le_add_of_nonneg_right bot_le)
        (physicalJump_tail_shift f a)
      simp only [add_tsub_cancel_left] at hw
      unfold windowShift
      rw [hw, Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      funext p
      simp
    rw [he, ← Measure.map_map hm (DLoc.measurable_shift_fixed a), map_shift hP a]
  · intro n t ht
    let W (k : Fin n) (f : DLoc) := windowRestrict (t k.castSucc) (t k.succ) (physicalJumpMeasure f)
    change iIndepFun W P
    apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro S sets hm
    induction S using Finset.induction_on_max with
    | empty => simp
    | insert k S hlt ih =>
      let a := t k.castSucc
      let b := t k.succ
      let A : Set DLoc := ⋂ j ∈ S,
        (fun f => windowRestrict (t j.castSucc) (t j.succ)
          (physicalJumpMeasure (stopLoc a f))) ⁻¹' sets j
      let B := futureLargeWindow a b ⁻¹' sets k
      have hA : MeasurableSet[DLoc.rawFiltration a] A := by
        apply MeasurableSet.biInter S.countable_toSet
        intro j hj
        exact ((measurable_windowRestrict measurable_physicalJumpMeasure _ _).comp
          (measurable_stop_raw a)) (hm j (Finset.mem_insert_of_mem hj))
      have hB := measurable_futureLargeWindow a b (hm k (Finset.mem_insert_self _ _))
      have heA : (⋂ j ∈ S, W j ⁻¹' sets j) = A := by
        ext f
        simp only [A, mem_iInter, mem_preimage]
        apply forall_congr'
        intro j
        apply forall_congr'
        intro hj
        have hjk : j.succ ≤ k.castSucc := by exact_mod_cast hlt j hj
        rw [show W j f = _ from windowRestrict_past (ht hjk) (physicalJump_restrict_stop f a)]
        rfl
      have heB : W k ⁻¹' sets k = DLoc.shift a ⁻¹' B := by
        ext f
        simp only [B, mem_preimage]
        rw [show W k f = _ from windowRestrict_tail (ht (Fin.castSucc_le_succ k))
          (physicalJump_tail_shift f a)]
        rfl
      have hfact := (Indep_iff _ _ _).mp (indep_raw_shift hP a) A (DLoc.shift a ⁻¹' B)
        hA ⟨B, hB, rfl⟩
      have hk : k ∉ S := fun hj => (lt_irrefl k) (hlt k hj)
      rw [Finset.prod_insert hk, Finset.set_biInter_insert, inter_comm, heA, heB, hfact,
        ← heA, ← heB, ih (fun j hj => hm j (Finset.mem_insert_of_mem hj)), mul_comm]

end CauchyJumps
end CriticalCauchyCondensation

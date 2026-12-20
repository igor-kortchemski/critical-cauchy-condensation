module

public import CriticalCauchyCondensation.Proofs.CauchyFunctionalLimit
public import BGW.ContinuumTrees.ExcursionCarrier
import Mathlib.Probability.Kernel.Representation
import BGW.Probability.SkorokhodRepresentationLift
import BGW.Skorokhod.PolishTightness

@[expose] public section

noncomputable section

open BGW BGW.Analysis.RegularVariation BGW.Looptrees BGW.Probability.RandomWalk
open BGW.RandomMaps BGW.Skorokhod BGW.StableTrees BGW.StableTrees.IndexOne
open Filter GromovHausdorff MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] planeTreeMeasurableSpace
local instance cccTheorem6WalkCouplingListMeas : MeasurableSpace (List ℤ) := ⊤
local instance cccTheorem6WalkCouplingGHMeas : MeasurableSpace GHSpace := borel GHSpace
local instance cccTheorem6WalkCouplingMapMeas : MeasurableSpace OptionalBoundaryMap := ⊤

namespace CriticalCauchyCondensation

variable {μ : PMF ℕ} {ν : Measure ℤ} {L : ℝ → ℝ} {a : ℕ → ℝ}
variable [IsProbabilityMeasure ν]

namespace Theorem6

-- Adapted from random-trees-lean, BGW.Probability.exists_countable_resampling.
-- The walk coordinate uses the product standard Borel structure.
private theorem exists_standardBorel_resampling
    {C S Ω : Type*} [MeasurableSpace C] [StandardBorelSpace C]
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : ProbabilityMeasure (C × S)) (X : Ω → S) (hX : Measurable X)
    (hLaw : Measure.map X μ = ((J.map Prod.snd : ProbabilityMeasure S) : Measure S)) :
    ∃ K : Ω × unitInterval → C, Measurable K ∧
      Measure.map (fun z => (K z, X z.1))
        (μ.prod (volume : Measure unitInterval)) = (J : Measure (C × S)) := by
  let _ : Nonempty (C × S) := J.nonempty
  let _ : Nonempty C := ⟨(Classical.choice (inferInstance : Nonempty (C × S))).1⟩
  let ρ : Measure (S × C) := Measure.map Prod.swap (J : Measure (C × S))
  have hρfst : ρ.fst = ((J.map Prod.snd : ProbabilityMeasure S) : Measure S) := by
    change Measure.map Prod.fst (Measure.map Prod.swap (J : Measure (C × S))) =
      Measure.map Prod.snd (J : Measure (C × S))
    rw [Measure.map_map measurable_fst measurable_swap]
    rfl
  obtain ⟨f, hf, hfLaw⟩ :=
    ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval ρ.condKernel
  let K : Ω × unitInterval → C := fun z => f (X z.1) z.2
  have hK : Measurable K := hf.comp ((hX.comp measurable_fst).prodMk measurable_snd)
  refine ⟨K, hK, ?_⟩
  apply (MeasurableEquiv.prodComm).measurableEmbedding.map_injective
  change Measure.map Prod.swap (Measure.map (fun z => (K z, X z.1))
    (μ.prod (volume : Measure unitInterval))) = Measure.map Prod.swap (J : Measure (C × S))
  have hF : Measurable (fun z : Ω × unitInterval => (K z, X z.1)) :=
    hK.prodMk (hX.comp measurable_fst)
  have hmap : Measure.map Prod.swap (Measure.map (fun z : Ω × unitInterval =>
      (K z, X z.1)) (μ.prod (volume : Measure unitInterval))) =
      Measure.map (fun z : Ω × unitInterval => (X z.1, K z))
        (μ.prod (volume : Measure unitInterval)) := by
    simpa only [Function.comp_def, Prod.swap_prod_mk] using
      Measure.map_map measurable_swap hF
  rw [hmap]
  change Measure.map (fun z : Ω × unitInterval => (X z.1, f (X z.1) z.2)) _ = _
  ext A hA
  have hXF : Measurable (fun z : Ω × unitInterval => (X z.1, f (X z.1) z.2)) :=
    (hX.comp measurable_fst).prodMk hK
  rw [Measure.map_apply hXF hA, Measure.prod_apply (hA.preimage hXF)]
  change _ = ρ A
  rw [← ρ.disintegrate ρ.condKernel, Measure.compProd_apply hA]
  rw [hρfst, ← hLaw]
  rw [lintegral_map (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hA) hX]
  apply lintegral_congr_ae
  filter_upwards with ω
  rw [← hfLaw (X ω)]
  rw [Measure.map_apply hf.of_uncurry_left]
  · rfl
  · exact measurable_prodMk_left hA



private theorem ae_graph_of_map {Ω C S : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
    [MeasurableSpace S] [MeasurableEq S] {M : Measure Ω} {P : Measure C}
    {ω : Ω → C} {X : Ω → S} {F : C → S} (hω : Measurable ω) (hX : Measurable X)
    (hF : Measurable F) (hmap : M.map (fun p => (ω p, X p)) = P.map (fun c => (c, F c))) :
    ∀ᵐ p ∂M, F (ω p) = X p := by
  let good (q : C × S) := F q.1 = q.2
  have hg : MeasurableSet {q | good q} :=
    measurableSet_eq_fun (hF.comp measurable_fst) measurable_snd
  have hgood : ∀ᵐ q ∂P.map (fun c => (c, F c)), good q :=
    (ae_map_iff (measurable_id.prodMk hF).aemeasurable hg).mpr (ae_of_all _ fun _ => rfl)
  rw [← hmap] at hgood
  exact ae_of_ae_map (hω.prodMk hX).aemeasurable hgood

abbrev WalkSample := (unitInterval × DLoc) × unitInterval

theorem exists_walkCoupling (hν : HX ν L) (ha : IsNorming ν a)
    (Q : ProbabilityMeasure DLoc) (hQ : IsCauchyProcess Q.toMeasure) (R : ℝ≥0) :
    ∃ (M : ProbabilityMeasure WalkSample) (ω : ℕ → WalkSample → Increments),
      (∀ n, Measurable (ω n)) ∧
      (∀ n, M.toMeasure.map (ω n) = walkLaw ν) ∧
      M.toMeasure.map (fun p => p.1.2) = Q.toMeasure ∧
      ∀ᵐ p ∂M.toMeasure, Tendsto
        (fun n => (centeredWalkD n (a n) (b ν a n) (ω n p)).restrict R) atTop
        (𝓝 (p.1.2.restrict R)) := by
  let P : ProbabilityMeasure Increments := ⟨walkLaw ν, by unfold walkLaw; infer_instance⟩
  let F (n : ℕ) (ω : Increments) := (centeredWalkD n (a n) (b ν a n) ω).restrict R
  have hF (n : ℕ) : Measurable (F n) := CauchyFunctionalLimit.measurable_centeredWalkD_restrict R n
  have hlim : Tendsto (fun n => P.map (F n)) atTop (𝓝 (Q.map (DLoc.restrict R))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
      (CauchyFunctionalLimit.weakly_centeredWalk hν ha hQ R)
  obtain ⟨η, X, hX, hXlaw, hηlaw, hconv⟩ :=
    BGW.Probability.exists_representation_with_lift (fun n => P.map (F n)) Q
      (DLoc.restrict R) (DLoc.measurable_restrict R) hlim
  let G (n : ℕ) (ω : Increments) := (ω, F n ω)
  have hG (n : ℕ) : Measurable (G n) := measurable_id.prodMk (hF n)
  have hmap (n : ℕ) : ((P.map (G n)).map Prod.snd : ProbabilityMeasure _) = P.map (F n) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_snd (hG n)]
    rfl
  choose ω hω hωlaw using fun n => exists_standardBorel_resampling η.toMeasure
    (P.map (G n)) (X n) (hX n) (by rw [hmap]; exact hXlaw n)
  let M : ProbabilityMeasure WalkSample := ⟨η.toMeasure.prod volume, inferInstance⟩
  have hm (n : ℕ) : Measurable (fun p : WalkSample => (ω n p, X n p.1)) :=
    (hω n).prodMk ((hX n).comp measurable_fst)
  have hfirst : MeasurePreserving (Prod.fst : WalkSample → unitInterval × DLoc)
      M.toMeasure η.toMeasure := measurePreserving_fst
  refine ⟨M, ω, hω, ?_, ?_, ?_⟩
  · intro n
    change (η.toMeasure.prod volume).map (Prod.fst ∘ fun p => (ω n p, X n p.1)) = P.toMeasure
    rw [← Measure.map_map measurable_fst (hm n), hωlaw n,
      ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst (hG n)]
    exact Measure.map_id
  · change M.toMeasure.map (Prod.snd ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_snd measurable_fst, hfirst.map_eq, hηlaw]
  · have hgraph : ∀ᵐ p ∂M.toMeasure, ∀ n, F n (ω n p) = X n p.1 := by
      apply ae_all_iff.mpr
      intro n
      exact ae_graph_of_map (M := η.toMeasure.prod volume) (P := P.toMeasure)
        (hω n) ((hX n).comp measurable_fst) (hF n) (hωlaw n)
    filter_upwards [hgraph, hfirst.quasiMeasurePreserving.ae hconv] with p hp hc
    exact hc.congr (fun n => (hp n).symm)

end Theorem6
end CriticalCauchyCondensation

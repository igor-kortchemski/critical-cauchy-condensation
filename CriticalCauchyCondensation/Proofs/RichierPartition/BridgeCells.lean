module

public import CriticalCauchyCondensation.Proofs.RichierPartition.BridgeMap
import all BGW.RandomMaps.ScoopLawAuxPartition

/-! The bridge bijection at a prescribed perimeter, restricted to nonzero terms. -/

public section

noncomputable section

open BGW.RandomMaps

namespace CriticalCauchyCondensation.RichierPartition

/-- A disk of half-perimeter `n` with nonzero weight. -/
abbrev PositiveDisk (n : ℕ) :=
  {M : OptionalBoundaryMap // fullPerimeter M = 2 * n ∧ optionalFillingWeight qStar M ≠ 0}

/-- A rooted disk of half-perimeter `n` whose root is a bridge and whose weight is nonzero. -/
abbrev PositiveBridge (n : ℕ) :=
  {M : (Σ m, BoundaryMap m) // BridgeRoot M ∧ M.2.perimeter = 2 * n ∧ fillingWeight qStar M ≠ 0}

/-- Ordered disks of half-perimeters adding to `n-1`. -/
abbrev BridgePair (n : ℕ) :=
  Σ i : Fin n, PositiveDisk i × PositiveDisk (n - 1 - i)

theorem even_perimeter_of_weight_ne_zero {M : OptionalBoundaryMap}
    (h : optionalFillingWeight qStar M ≠ 0) : Even (fullPerimeter M) := by
  cases M with
  | none => exact ⟨0, rfl⟩
  | some M =>
    by_contra he
    exact h (BGW.RandomMaps.fillingWeight_eq_zero_of_odd qStar M he)

/-- Glue the ordered pair at the chosen splitting of the perimeter. -/
def joinBridgeCell {n : ℕ} (p : BridgePair n) : PositiveBridge n := by
  let L := p.2.1.val
  let R := p.2.2.val
  let M := bridgeMapEquiv (L, R)
  refine ⟨M.val, M.2, ?_, ?_⟩
  · rw [bridgeMap_perimeter, p.2.1.2.1, p.2.2.2.1]
    have hi := p.1.isLt
    omega
  · rw [bridgeMap_weight]
    exact mul_ne_zero p.2.1.2.2 p.2.2.2.2

private theorem joinBridgeCell_injective (n : ℕ) :
    Function.Injective (@joinBridgeCell n) := by
  rintro ⟨i, L, R⟩ ⟨j, L', R'⟩ he
  have hh := congrArg Subtype.val he
  change (bridgeMapEquiv (L.val, R.val)).val = (bridgeMapEquiv (L'.val, R'.val)).val at hh
  have hp : (L.val, R.val) = (L'.val, R'.val) :=
    bridgeMapEquiv.injective (Subtype.ext hh)
  have hl := congrArg Prod.fst hp
  have hr := congrArg Prod.snd hp
  change L.val = L'.val at hl
  change R.val = R'.val at hr
  have hi : i = j := by
    apply Fin.ext
    have hh := congrArg fullPerimeter hl
    rw [L.2.1, L'.2.1] at hh
    omega
  subst j
  exact congrArg (Sigma.mk i) (Prod.ext (Subtype.ext hl) (Subtype.ext hr))

private theorem joinBridgeCell_surjective (n : ℕ) :
    Function.Surjective (@joinBridgeCell n) := by
  intro M
  obtain ⟨⟨L, R⟩, h⟩ := bridgeMapEquiv.surjective ⟨M.val, M.2.1⟩
  have he : (bridgeMapEquiv (L, R)).val = M.val := congrArg Subtype.val h
  have hp := bridgeMap_perimeter L R
  rw [he, M.2.2.1] at hp
  have hw := bridgeMap_weight qStar L R
  rw [he] at hw
  have hL : optionalFillingWeight qStar L ≠ 0 :=
    fun hz => M.2.2.2 (by rw [hw, hz, zero_mul])
  have hR : optionalFillingWeight qStar R ≠ 0 :=
    fun hz => M.2.2.2 (by rw [hw, hz, mul_zero])
  obtain ⟨i, hi⟩ := even_perimeter_of_weight_ne_zero hL
  obtain ⟨j, hj⟩ := even_perimeter_of_weight_ne_zero hR
  have hi' : i < n := by omega
  have hj' : j = n - 1 - i := by omega
  have hPL : fullPerimeter L = 2 * i := by omega
  have hPR : fullPerimeter R = 2 * (n - 1 - i) := by omega
  exact ⟨⟨⟨i, hi'⟩, ⟨L, hPL, hL⟩, ⟨R, hPR, hR⟩⟩, Subtype.ext he⟩

/-- The bijection preserves the splitting index at fixed total perimeter. -/
def bridgeCellEquiv (n : ℕ) : BridgePair n ≃ PositiveBridge n :=
  Equiv.ofBijective joinBridgeCell ⟨joinBridgeCell_injective n, joinBridgeCell_surjective n⟩

theorem bridgeCell_weight {n : ℕ} (p : BridgePair n) :
    fillingWeight qStar (bridgeCellEquiv n p).val =
      optionalFillingWeight qStar p.2.1.val * optionalFillingWeight qStar p.2.2.val :=
  bridgeMap_weight qStar _ _

theorem bridgeCell_edges {n : ℕ} (p : BridgePair n) :
    (bridgeCellEquiv n p).val.1 = mapEdges p.2.1.val + mapEdges p.2.2.val + 1 :=
  bridgeMap_edges _ _

end CriticalCauchyCondensation.RichierPartition

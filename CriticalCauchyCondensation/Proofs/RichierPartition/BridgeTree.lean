module

public import BGW.RandomMaps.ScoopLawAuxBase

/-! Splitting the ordered tree at a unary first black child of the root. -/

public section

noncomputable section

open BGW BGW.PlaneTree BGW.Looptrees

namespace CriticalCauchyCondensation.RichierPartition

/-- Attach the left disk below a new first black child of the right disk's root. -/
@[expose] def bridgeTree (left right : PlaneTree) : PlaneTree :=
  node (node [left] :: right.children)

theorem bridgeTree_size (left right : PlaneTree) :
    (bridgeTree left right).size = left.size + right.size + 1 := by
  have hr := size_node right.children
  rw [node_children] at hr
  simp [bridgeTree]
  omega

theorem bridgeTree_headDegree (left right : PlaneTree) :
    childCount (bridgeTree left right) [0] = 1 := by
  simp [childCount, bridgeTree]

theorem bridgeTree_injective : Function.Injective (fun T : PlaneTree × PlaneTree =>
    bridgeTree T.1 T.2) := by
  rintro ⟨l, r⟩ ⟨l', r'⟩ h
  simp only [bridgeTree, node_inj, List.cons.injEq, and_true] at h
  exact Prod.ext h.1 (BGW.PlaneTree.ext h.2)

theorem exists_bridgeTree (t : PlaneTree) (h : childCount t [0] = 1) :
    ∃ left right, t = bridgeTree left right := by
  cases t with
  | node ts =>
    cases ts with
    | nil => simp [childCount] at h
    | cons u us =>
      have hu : u.children.length = 1 := by simpa [childCount, rootDegree] using h
      obtain ⟨l, hl⟩ := List.length_eq_one_iff.mp hu
      use l, node us
      simp [bridgeTree, ← hl]

private theorem bridgeTree_leftFringe (left right : PlaneTree) (u : List ℕ) :
    (bridgeTree left right).fringe? (0 :: 0 :: u) = left.fringe? u := by simp [bridgeTree]

private theorem bridgeTree_rightFringe (left right : PlaneTree) (i : ℕ) (u : List ℕ) :
    (bridgeTree left right).fringe? ((i + 1) :: u) = right.fringe? (i :: u) := by
  simp [bridgeTree]

/-- The black child carrying the bridge. -/
@[expose] def bridgeTreeHead (left right : PlaneTree) : BlackVertex (bridgeTree left right) :=
  ⟨⟨[0], ⟨node [left], by simp [bridgeTree]⟩⟩, ⟨0, rfl⟩⟩

/-- Address inclusion from the disk below the bridge. -/
def bridgeTreeLeft (left right : PlaneTree) (b : BlackVertex left) :
    BlackVertex (bridgeTree left right) :=
  ⟨⟨0 :: 0 :: b.1.1, by
    simpa only [IsVertex, bridgeTree_leftFringe] using b.1.2⟩,
    by
      obtain ⟨k, hk⟩ := b.2
      refine ⟨k + 1, ?_⟩
      simp only [List.length_cons]
      omega⟩

private def shiftHead : List ℕ → List ℕ
  | [] => []
  | i :: u => (i + 1) :: u

private theorem shiftHead_length (u : List ℕ) : (shiftHead u).length = u.length := by
  cases u <;> rfl

private theorem black_address_ne_nil {t : PlaneTree} (b : BlackVertex t) : b.1.1 ≠ [] :=
  fun h => by have ho := b.2; rw [h] at ho; simp at ho

/-- Address inclusion from the disk on the root side of the bridge. -/
def bridgeTreeRight (left right : PlaneTree) (b : BlackVertex right) :
    BlackVertex (bridgeTree left right) :=
  ⟨⟨shiftHead b.1.1, by
    have hh := b.1.2
    cases hb : b.1.1 with
    | nil => exact (black_address_ne_nil b hb).elim
    | cons i u =>
      rw [hb] at hh
      simpa only [IsVertex, hb, shiftHead, bridgeTree_rightFringe] using hh⟩,
    by
      change Odd (shiftHead b.1.1).length
      rw [shiftHead_length]
      exact b.2⟩

theorem bridgeTreeLeft_childCount (left right : PlaneTree) (b : BlackVertex left) :
    childCount (bridgeTree left right) (bridgeTreeLeft left right b).1.1 =
      childCount left b.1.1 := by
  simp only [bridgeTreeLeft, childCount, bridgeTree_leftFringe]

theorem bridgeTreeRight_childCount (left right : PlaneTree) (b : BlackVertex right) :
    childCount (bridgeTree left right) (bridgeTreeRight left right b).1.1 =
      childCount right b.1.1 := by
  change childCount _ (shiftHead b.1.1) = _
  cases h : b.1.1 with
  | nil => exact (black_address_ne_nil b h).elim
  | cons i u => simp only [shiftHead, childCount, bridgeTree_rightFringe]

private theorem black_ext {t : PlaneTree} {b c : BlackVertex t} (h : b.1.1 = c.1.1) : b = c :=
  Subtype.ext (Subtype.ext h)

private theorem shiftHead_injective : Function.Injective shiftHead := by
  intro u w h
  cases u <;> cases w <;> simp_all [shiftHead]

/-- The bridge child and the two collections of inherited black vertices exhaust the black
vertices of the joined tree. -/
def bridgeTreeBlackEquiv (left right : PlaneTree) :
    Option (BlackVertex left ⊕ BlackVertex right) ≃ BlackVertex (bridgeTree left right) :=
  Equiv.ofBijective
    (fun z => match z with
      | none => bridgeTreeHead left right
      | some (Sum.inl b) => bridgeTreeLeft left right b
      | some (Sum.inr b) => bridgeTreeRight left right b)
    (by
      constructor
      · intro p q hh
        have h := congrArg (fun b : BlackVertex (bridgeTree left right) => b.1.1) hh
        rcases p with _ | (b | b) <;> rcases q with _ | (c | c)
        · rfl
        · change [0] = 0 :: 0 :: c.1.1 at h
          simp at h
        · change [0] = shiftHead c.1.1 at h
          cases hc : c.1.1 <;> simp [hc, shiftHead] at h
        · change 0 :: 0 :: b.1.1 = [0] at h
          simp at h
        · change 0 :: 0 :: b.1.1 = 0 :: 0 :: c.1.1 at h
          exact congrArg (some ∘ Sum.inl) (black_ext (by simpa using h))
        · change 0 :: 0 :: b.1.1 = shiftHead c.1.1 at h
          cases hc : c.1.1 <;> simp [hc, shiftHead] at h
        · change shiftHead b.1.1 = [0] at h
          cases hb : b.1.1 <;> simp [hb, shiftHead] at h
        · change shiftHead b.1.1 = 0 :: 0 :: c.1.1 at h
          cases hb : b.1.1 <;> simp [hb, shiftHead] at h
        · change shiftHead b.1.1 = shiftHead c.1.1 at h
          exact congrArg (some ∘ Sum.inr) (black_ext (shiftHead_injective h))
      · intro b
        have hv := b.1.2
        have ho := b.2
        cases hb : b.1.1 with
        | nil => exact (black_address_ne_nil b hb).elim
        | cons i u =>
          cases i with
          | zero =>
            cases u with
            | nil => exact ⟨none, black_ext hb.symm⟩
            | cons j u =>
              cases j with
              | zero =>
                have hl : left.IsVertex u := by
                  simpa only [IsVertex, hb, bridgeTree_leftFringe] using hv
                have ho' : Odd u.length := by
                  obtain ⟨k, hk⟩ := ho
                  rw [hb] at hk
                  simp only [List.length_cons] at hk
                  refine ⟨k - 1, ?_⟩
                  omega
                exact ⟨some (Sum.inl ⟨⟨u, hl⟩, ho'⟩), black_ext hb.symm⟩
              | succ j =>
                simp [IsVertex, hb, bridgeTree] at hv
          | succ i =>
            have hr : right.IsVertex (i :: u) := by
              simpa only [IsVertex, hb, bridgeTree_rightFringe] using hv
            have ho' : Odd (i :: u).length := by simpa only [hb, List.length_cons] using ho
            exact ⟨some (Sum.inr ⟨⟨i :: u, hr⟩, ho'⟩), black_ext hb.symm⟩)

@[simp] theorem bridgeTreeBlackEquiv_none (l r : PlaneTree) :
    bridgeTreeBlackEquiv l r none = bridgeTreeHead l r := by rfl

@[simp] theorem bridgeTreeBlackEquiv_left (l r : PlaneTree) (b : BlackVertex l) :
    bridgeTreeBlackEquiv l r (some (Sum.inl b)) = bridgeTreeLeft l r b := by rfl

@[simp] theorem bridgeTreeBlackEquiv_right (l r : PlaneTree) (b : BlackVertex r) :
    bridgeTreeBlackEquiv l r (some (Sum.inr b)) = bridgeTreeRight l r b := by rfl

end CriticalCauchyCondensation.RichierPartition

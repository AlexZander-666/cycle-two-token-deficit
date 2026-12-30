import Tail

/-!
# Positive lengths for the two stretches in §4

Enumeration splits by the first length: it equals one or is obtained by incrementing
a positive first length. The two maps are injective and have disjoint images.
-/

namespace P66

private def prependOne : List ℕ ↪ List ℕ :=
  ⟨List.cons 1, List.cons_injective⟩

private def bumpHead : List ℕ ↪ List ℕ :=
  ⟨List.modifyHead Nat.succ, Function.LeftInverse.injective
    (g := List.modifyHead Nat.pred) (by intro l; cases l <;> rfl)⟩

/-- All ordered lists of s positive lengths summing to t. -/
def posLists : ℕ → ℕ → Finset (List ℕ)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | _ + 1, 0 => ∅
  | t + 1, s + 1 =>
    (posLists t s).map prependOne ∪ (posLists t (s + 1)).map bumpHead

theorem mem_posLists {t s : ℕ} {l : List ℕ} :
    l ∈ posLists t s ↔ l.length = s ∧ l.sum = t ∧ ∀ x ∈ l, 0 < x := by
  induction t generalizing s l with
  | zero =>
    cases s with
    | zero => cases l <;> simp [posLists]
    | succ s =>
      cases l with
      | nil => simp [posLists]
      | cons x xs =>
        simp only [posLists, Finset.notMem_empty, false_iff, List.sum_cons,
          List.forall_mem_cons]
        rintro ⟨_, hsum, hx, _⟩
        omega
  | succ t ih =>
    cases s with
    | zero => cases l <;> simp [posLists]
    | succ s =>
      rw [posLists, Finset.mem_union, Finset.mem_map, Finset.mem_map]
      constructor
      · rintro (⟨xs, hx, rfl⟩ | ⟨xs, hx, rfl⟩)
        · obtain ⟨hl, hs, hp⟩ := ih.mp hx
          simp [prependOne, hl, hs, Nat.add_comm]
          exact hp
        · obtain ⟨hl, hs, hp⟩ := ih.mp hx
          cases xs with
          | nil => simp at hl
          | cons x xs =>
            rw [List.sum_cons] at hs
            change ((x + 1) :: xs).length = _ ∧ ((x + 1) :: xs).sum = _ ∧
              ∀ y ∈ (x + 1) :: xs, 0 < y
            rw [List.forall_mem_cons] at hp
            rw [List.sum_cons, List.forall_mem_cons]
            exact ⟨hl, by omega, by omega, hp.2⟩
      · rintro ⟨hl, hs, hp⟩
        cases l with
        | nil => simp at hl
        | cons x xs =>
          rw [List.length_cons, Nat.succ.injEq] at hl
          rw [List.sum_cons] at hs
          rw [List.forall_mem_cons] at hp
          by_cases hx : x = 1
          · subst x
            exact Or.inl ⟨xs, ih.mpr ⟨hl, by omega, hp.2⟩, rfl⟩
          · right
            refine ⟨(x - 1) :: xs, ih.mpr ?_, ?_⟩
            · rw [List.sum_cons, List.forall_mem_cons, List.length_cons]
              exact ⟨by omega, by omega, by omega, hp.2⟩
            · change ((x - 1 + 1) :: xs) = x :: xs
              rw [Nat.sub_add_cancel hp.1]

private theorem posLists_disjoint (t s : ℕ) :
    Disjoint ((posLists t s).map prependOne) ((posLists t (s + 1)).map bumpHead) := by
  rw [Finset.disjoint_left]
  intro l h1 h2
  obtain ⟨xs, _, rfl⟩ := Finset.mem_map.mp h1
  obtain ⟨ys, hy, he⟩ := Finset.mem_map.mp h2
  cases ys with
  | nil => contradiction
  | cons y ys =>
    have hpos := (mem_posLists.mp hy).2.2 y (List.mem_cons_self ..)
    have heq : y + 1 = 1 := (List.cons.inj he).1
    omega

theorem card_posLists (t s : ℕ) : (posLists t s).card = posCount t s := by
  induction t generalizing s with
  | zero => cases s <;> simp [posLists, posCount]
  | succ t ih =>
    cases s with
    | zero => simp [posLists, posCount]
    | succ s =>
      rw [posLists, Finset.card_union_of_disjoint (posLists_disjoint t s),
        Finset.card_map, Finset.card_map, ih, ih, posCount_pair]
      rfl

/-- Positive lists after reserving b positions out of n. -/
def slotLists (n b s : ℕ) : Finset (List ℕ) :=
  if b ≤ n then posLists (n - b) s else ∅

theorem mem_slotLists {n b s : ℕ} {l : List ℕ} :
    l ∈ slotLists n b s ↔ l.length = s ∧ b + l.sum = n ∧ ∀ x ∈ l, 0 < x := by
  unfold slotLists
  split
  · rw [mem_posLists]
    exact and_congr_right fun _ ↦ and_congr_left fun _ ↦ by omega
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨_, h, _⟩
    omega

theorem card_slotLists (n b s : ℕ) : (slotLists n b s).card = slots n b s := by
  unfold slotLists slots
  split
  · exact card_posLists _ _
  · rfl

private def prependZero : List ℕ ↪ List ℕ :=
  ⟨List.cons 0, List.cons_injective⟩

/-- First length unrestricted, followed by s positive lengths. -/
def pairedLists (n b s : ℕ) : Finset (List ℕ) :=
  (slotLists n b s).map prependZero ∪ slotLists n b (s + 1)

theorem mem_pairedLists {n b s : ℕ} {l : List ℕ} :
    l ∈ pairedLists n b s ↔
      l.length = s + 1 ∧ b + l.sum = n ∧ ∀ x ∈ l.tail, 0 < x := by
  rw [pairedLists, Finset.mem_union, Finset.mem_map, mem_slotLists]
  constructor
  · rintro (⟨xs, hx, rfl⟩ | ⟨hl, hs, hp⟩)
    · obtain ⟨hl, hs, hp⟩ := mem_slotLists.mp hx
      change (0 :: xs).length = _ ∧ _ ∧ _
      exact ⟨by simp [hl], by simpa [prependZero] using hs, hp⟩
    · exact ⟨hl, hs, fun x hx ↦ hp x (List.mem_of_mem_tail hx)⟩
  · rintro ⟨hl, hs, hp⟩
    cases l with
    | nil => simp at hl
    | cons x xs =>
      by_cases hx : x = 0
      · subst x
        rw [List.length_cons, Nat.succ.injEq] at hl
        rw [List.sum_cons, zero_add] at hs
        exact Or.inl ⟨xs, mem_slotLists.mpr ⟨hl, hs, hp⟩, rfl⟩
      · exact Or.inr ⟨hl, hs, List.forall_mem_cons.mpr ⟨Nat.pos_of_ne_zero hx, hp⟩⟩

theorem card_pairedLists (n b s : ℕ) :
    (pairedLists n b s).card = if b ≤ n then (n - b).choose s else 0 := by
  have hd : Disjoint ((slotLists n b s).map prependZero) (slotLists n b (s + 1)) := by
    rw [Finset.disjoint_left]
    intro l h1 h2
    obtain ⟨xs, _, rfl⟩ := Finset.mem_map.mp h1
    exact (Nat.lt_irrefl 0) ((mem_slotLists.mp h2).2.2 0 (List.mem_cons_self ..))
  rw [pairedLists, Finset.card_union_of_disjoint hd, Finset.card_map, card_slotLists,
    card_slotLists, slots_pair]

/-- Vertical lengths (including the optional first run at residue zero) and gap lengths. -/
def Term.lengthPairs (a q : ℕ) (T : Term) : Finset (List ℕ × List ℕ) :=
  (if a = 0 then pairedLists q (T.r + 1) T.h else slotLists q T.r T.h) ×ˢ
    slotLists (2 * q + a / 2) (T.p + 1) T.u

theorem Term.mem_lengthPairs {a q : ℕ} {T : Term} {v w : List ℕ} :
    (v, w) ∈ T.lengthPairs a q ↔
      (if a = 0 then
        v.length = T.h + 1 ∧ T.r + 1 + v.sum = q ∧ ∀ x ∈ v.tail, 0 < x
       else v.length = T.h ∧ T.r + v.sum = q ∧ ∀ x ∈ v, 0 < x) ∧
      (w.length = T.u ∧ T.p + 1 + w.sum = 2 * q + a / 2 ∧ ∀ x ∈ w, 0 < x) := by
  rw [lengthPairs, Finset.mem_product, mem_slotLists]
  split
  · rw [mem_pairedLists]
  · rw [mem_slotLists]

theorem Term.card_lengthPairs (a q : ℕ) (T : Term) :
    (T.lengthPairs a q).card = T.weight a q := by
  rw [lengthPairs, Finset.card_product, card_slotLists, weight]
  split
  · rw [card_pairedLists]
  · rw [card_slotLists]

end P66

#print axioms P66.mem_posLists
#print axioms P66.card_posLists
#print axioms P66.Term.mem_lengthPairs
#print axioms P66.Term.card_lengthPairs

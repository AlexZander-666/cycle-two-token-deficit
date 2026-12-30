import Composition
import Stretch

/-!
# Rooted horizontal gap compression

True denotes a marked column. False is the only extensible letter. The seam column at
index k-1 is deliberately excluded from the binary list, including when k equals one.
-/

namespace P66.Gap

open Finset

variable {k K i d : ℕ} {M : Finset ℕ}

def free (b : Bool) := !b

def word (k : ℕ) (M : Finset ℕ) : List Bool :=
  (List.range (k - 1)).map fun i ↦ decide (i ∈ M)

def collect : List Bool → Finset ℕ
  | [] => ∅
  | b :: xs =>
    if b then insert 0 ((collect xs).image Nat.succ) else (collect xs).image Nat.succ

@[simp] theorem word_length (k : ℕ) (M : Finset ℕ) : (word k M).length = k - 1 := by
  simp [word]

theorem mem_collect (xs : List Bool) (i : ℕ) : i ∈ collect xs ↔ xs[i]? = some true := by
  induction xs generalizing i with
  | nil => simp [collect]
  | cons b xs ih =>
    cases i <;> cases b <;> simp [collect, mem_image, ih]

theorem collect_subset (xs : List Bool) : collect xs ⊆ range xs.length := by
  intro i hi
  exact mem_range.mpr ((List.getElem?_eq_some_iff.mp ((mem_collect _ _).mp hi)).choose)

theorem collect_word (hM : M ⊆ range (k - 1)) : collect (word k M) = M := by
  ext i
  by_cases hi : i < k - 1
  · rw [mem_collect, word, List.getElem?_map, List.getElem?_range hi]
    simp
  · have hm : i ∉ M := fun h ↦ hi (mem_range.mp (hM h))
    have hx : i ∉ collect (word k M) := by
      intro h
      have h' := mem_range.mp (collect_subset _ h)
      exact hi (by simpa using h')
    simp [hm, hx]

theorem word_collect (xs : List Bool) : word (xs.length + 1) (collect xs) = xs := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [word, List.getElem_map, List.getElem_range]
  simp [mem_collect, List.getElem?_eq_getElem h₂]

theorem collect_partition (xs : List Bool) :
    (collect xs).card + (xs.filter free).length = xs.length := by
  induction xs with
  | nil => simp [collect]
  | cons b xs ih =>
    have hz : 0 ∉ (collect xs).image Nat.succ := by simp [mem_image]
    have hi : ((collect xs).image Nat.succ).card = (collect xs).card :=
      card_image_of_injective _ Nat.succ_injective
    cases b <;> simp [collect, free, hz, hi] at * <;> omega

/-- No adjacent unmarked columns before the seam. -/
def Separated (K : ℕ) (M : Finset ℕ) : Prop :=
  ∀ i ∈ range (K - 2), i ∈ M ∨ i + 1 ∈ M

theorem reduced_iff (xs : List Bool) :
    Runs.reduced free xs ↔ Separated (xs.length + 1) (collect xs) := by
  induction xs with
  | nil => simp [Runs.reduced, Separated]
  | cons b xs ih =>
    rw [Runs.reduced, ih]
    constructor
    · rintro ⟨hb, ht⟩ i hi
      rw [mem_range, List.length_cons] at hi
      cases i with
      | zero =>
        rw [mem_collect, mem_collect]
        cases b <;> cases xs <;> simp [free] at hb hi ⊢
        rename_i c cs
        cases c <;> simp_all
      | succ i =>
        have h := ht i (mem_range.mpr (by omega))
        simpa only [mem_collect, List.getElem?_cons_succ] using h
    · intro h
      constructor
      · intro hb he
        cases xs with
        | nil => simp at he
        | cons c cs =>
          have h' := h 0 (mem_range.mpr (by simp))
          cases b <;> cases c <;> simp [mem_collect, free] at hb he h'
      · intro i hi
        rw [mem_range] at hi
        have h' := h (i + 1) (mem_range.mpr (by rw [List.length_cons]; omega))
        simpa only [mem_collect, List.getElem?_cons_succ] using h'

theorem unmarked_bound (hM : M ⊆ range (K - 1)) (hs : Separated K M) :
    K - 1 - M.card ≤ M.card + 1 := by
  have h : (range (K - 1) \ M).card ≤ (insert (K - 1) M).card := by
    apply card_le_card_of_injOn Nat.succ
    · intro i hi
      obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
      rw [mem_range] at hi
      apply mem_insert.mpr
      by_cases he : i + 1 = K - 1
      · exact Or.inl he
      · exact Or.inr ((hs i (mem_range.mpr (by omega))).resolve_left hn)
    · exact Nat.succ_injective.injOn
  have hp := card_sdiff_add_card_eq_card hM
  rw [card_range] at hp
  have h' := card_insert_le (K - 1) M
  omega

/-- Duplicating column i shifts the later marked indices by one. -/
def shift (i x : ℕ) : ℕ := if x ≤ i then x else x + 1

def Stable (g : ℕ → Finset ℕ → ℕ) : Prop :=
  ∀ k M i, 1 ≤ k → M ⊆ range (k - 1) → i < k - 1 → i ∉ M →
    g (k + 1) (M.image (shift i)) = g k M

def value (g : ℕ → Finset ℕ → ℕ) (xs : List Bool) : ℕ :=
  g (xs.length + 1) (collect xs)

variable {g : ℕ → Finset ℕ → ℕ}

theorem duplicate (u v : List Bool) :
    collect (u ++ false :: false :: v) =
      (collect (u ++ false :: v)).image (shift u.length) := by
  induction u with
  | nil =>
    have h : shift 0 ∘ Nat.succ = Nat.succ ∘ Nat.succ := by
      funext x
      simp [shift]
    simp [collect, image_image, h]
  | cons b u ih =>
    have h : shift (u.length + 1) ∘ Nat.succ = Nat.succ ∘ shift u.length := by
      funext x
      simp only [Function.comp_apply, shift]
      split <;> split <;> omega
    have hz : shift (u.length + 1) 0 = 0 := by simp [shift]
    cases b <;> simp only [List.cons_append, List.length_cons, collect, ih,
      Bool.false_eq_true, if_false, if_true, image_insert, image_image, h, hz]

theorem stable_dup (hg : Stable g) (u v : List Bool) :
    value g (u ++ false :: false :: v) = value g (u ++ false :: v) := by
  let xs := u ++ false :: v
  have hh : u.length < xs.length := by simp [xs]
  have hi : u.length ∉ collect xs := by simp [mem_collect, xs]
  have h := hg (xs.length + 1) (collect xs) u.length (by omega) (by
    simpa using collect_subset xs) (by omega) hi
  have hl : (u ++ false :: false :: v).length + 1 = xs.length + 1 + 1 := by
    simp [xs]
    omega
  rw [value, duplicate, hl]
  exact h

theorem stable_replicate (hg : Stable g) (u v : List Bool) (n : ℕ) :
    value g (u ++ (List.replicate (n + 1) false ++ v)) = value g (u ++ false :: v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append,
      stable_dup hg]
    exact ih

theorem stable_runs (hg : Stable g) (rs : List (Bool × ℕ)) (hn : Runs.normal free rs)
    (u : List Bool) : value g (u ++ Runs.decode rs) = value g (u ++ rs.map Prod.fst) := by
  induction rs generalizing u with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨x, n⟩ := r
    rw [Runs.normal] at hn
    rw [Runs.decode, List.map_cons]
    have h := ih hn.2.2 (u ++ [x])
    simp only [List.append_assoc, List.singleton_append] at h
    cases x with
    | false => exact (stable_replicate hg u (Runs.decode rs) n).trans h
    | true =>
      have hn' : n = 0 := hn.1.resolve_right (by decide)
      rw [hn']
      exact h

theorem stable_skeleton (hg : Stable g) (xs : List Bool) :
    value g xs = value g (Runs.skeleton free xs) := by
  have h := stable_runs hg _ (Runs.normal_encode free xs) []
  simpa only [Runs.decode_encode, List.nil_append, Runs.skeleton] using h

theorem stable_card : Stable (fun _ M ↦ M.card) := by
  intro k M i _ _ _ _
  apply card_image_of_injective
  intro x y h
  unfold shift at h
  split at h <;> split at h <;> omega

theorem skeleton_card (xs : List Bool) :
    (collect (Runs.skeleton free xs)).card = (collect xs).card :=
  (stable_skeleton stable_card xs).symm

/-- Compressed width (including the seam), marked subset, and positive gap lengths. -/
structure Code where
  K : ℕ
  M : Finset ℕ
  w : List ℕ
  deriving DecidableEq

def Code.Valid (c : Code) (k : ℕ) : Prop :=
  1 ≤ c.K ∧ c.M ⊆ range (c.K - 1) ∧ Separated c.K c.M ∧
    c.w ∈ slotLists k (c.M.card + 1) (c.K - 1 - c.M.card)

def compress (k : ℕ) (M : Finset ℕ) : Code :=
  let xs := word k M
  let ys := Runs.skeleton free xs
  ⟨ys.length + 1, collect ys, Runs.lengths free xs⟩

def Code.expanded (c : Code) : List Bool :=
  Runs.stretch free (word c.K c.M) c.w

def expand (c : Code) : Finset ℕ := collect c.expanded

theorem compressed_card (hM : M ⊆ range (k - 1)) :
    (compress k M).M.card = M.card := by
  simp only [compress, skeleton_card, collect_word hM]

theorem compress_valid (hk : 1 ≤ k) (M : Finset ℕ) : (compress k M).Valid k := by
  let xs := word k M
  let ys := Runs.skeleton free xs
  let w := Runs.lengths free xs
  have hr : Runs.reduced free ys := Runs.skeleton_reduced free xs
  have hf : Runs.fits free ys w := Runs.lengths_fit free xs
  have h₁ : (Runs.stretch free ys w).length + w.length = ys.length + w.sum :=
    Runs.stretch_length free hr hf
  have h₂ : Runs.stretch free ys w = xs := Runs.stretch_reduction free xs
  rw [h₂] at h₁
  have h₃ : xs.length = k - 1 := word_length _ _
  have h₄ := collect_partition ys
  change (Code.mk (ys.length + 1) (collect ys) w).Valid k
  refine ⟨Nat.succ_pos _, ?_, (reduced_iff ys).mp hr, mem_slotLists.mpr ?_⟩
  · simpa using collect_subset ys
  · change w.length = ys.length + 1 - 1 - (collect ys).card ∧
      (collect ys).card + 1 + w.sum = k ∧ ∀ x ∈ w, 0 < x
    have h₅ := hf.1
    exact ⟨by omega, by omega, hf.2⟩

theorem compressed_expanded (k : ℕ) (M : Finset ℕ) :
    (compress k M).expanded = word k M := by
  simp only [Code.expanded, compress, word_collect, Runs.stretch_reduction]

theorem expand_compress (hM : M ⊆ range (k - 1)) : expand (compress k M) = M := by
  rw [expand, compressed_expanded, collect_word hM]

variable {c : Code}

theorem Code.Valid.lengths (h : c.Valid k) :
    c.w.length = c.K - 1 - c.M.card ∧ c.M.card + 1 + c.w.sum = k ∧ ∀ x ∈ c.w, 0 < x :=
  mem_slotLists.mp h.2.2.2

theorem Code.Valid.width (h : c.Valid k) : c.K = c.M.card + c.w.length + 1 := by
  have h₁ := card_le_card h.2.1
  rw [card_range] at h₁
  have h₂ := h.lengths.1
  have h₃ := h.1
  omega

theorem Code.Valid.gaps (h : c.Valid k) : c.w.length ≤ c.M.card + 1 := by
  rw [h.lengths.1]
  exact unmarked_bound h.2.1 h.2.2.1

theorem Code.Valid.bound (h : c.Valid k) (hm : c.M.card ≤ 2 * d + 1) :
    c.K ≤ 4 * d + 4 := by
  have h₁ := h.gaps
  have h₂ := h.width
  omega

theorem compress_bound (hk : 1 ≤ k) (hM : M ⊆ range (k - 1)) (hm : M.card ≤ 2 * d + 1) :
    (compress k M).K ≤ 4 * d + 4 :=
  (compress_valid hk M).bound (by rwa [compressed_card hM])

theorem Code.Valid.reduced (h : c.Valid k) : Runs.reduced free (word c.K c.M) := by
  rw [reduced_iff, word_length, Nat.sub_add_cancel h.1, collect_word h.2.1]
  exact h.2.2.1

theorem Code.Valid.fits (h : c.Valid k) : Runs.fits free (word c.K c.M) c.w := by
  have hp := collect_partition (word c.K c.M)
  rw [collect_word h.2.1, word_length] at hp
  have h₁ := h.lengths.1
  exact ⟨by omega, h.lengths.2.2⟩

theorem Code.Valid.expanded_length (h : c.Valid k) : c.expanded.length + 1 = k := by
  have hl := Runs.stretch_length free h.reduced h.fits
  rw [word_length] at hl
  have h₁ := h.width
  have h₂ := h.lengths.2.1
  unfold Code.expanded
  omega

theorem expand_subset (h : c.Valid k) : expand c ⊆ range (k - 1) := by
  have hl : k - 1 = c.expanded.length := by have := h.expanded_length; omega
  rw [hl]
  exact collect_subset _

theorem compress_expand (h : c.Valid k) : compress k (expand c) = c := by
  have hr : Runs.skeleton free c.expanded = word c.K c.M ∧ Runs.lengths free c.expanded = c.w :=
    Runs.reduction_stretch free h.reduced h.fits
  have he : word k (expand c) = c.expanded := by
    rw [← h.expanded_length, expand, word_collect]
  simp only [compress, he, hr.1, hr.2, collect_word h.2.1, word_length,
    Nat.sub_add_cancel h.1]

theorem expanded_card (h : c.Valid k) : (expand c).card = c.M.card := by
  have h' := compressed_card (expand_subset h)
  rwa [compress_expand h, eq_comm] at h'

/-- Every subset, including the empty subset at k=1, has one code and conversely. -/
def equiv (k : ℕ) (hk : 1 ≤ k) :
    {M : Finset ℕ // M ⊆ range (k - 1)} ≃ {c : Code // c.Valid k} where
  toFun M := ⟨compress k M.val, compress_valid hk M.val⟩
  invFun c := ⟨expand c.val, expand_subset c.property⟩
  left_inv M := Subtype.ext (expand_compress M.property)
  right_inv c := Subtype.ext (compress_expand c.property)

/-- Duplication invariance implies that evaluating the compressed support suffices. -/
theorem weight_compress (hg : Stable g) (hk : 1 ≤ k) (hM : M ⊆ range (k - 1)) :
    g k M = g (compress k M).K (compress k M).M := by
  have h := stable_skeleton hg (word k M)
  rw [value, word_length, Nat.sub_add_cancel hk, collect_word hM] at h
  exact h

theorem weight_expand (hg : Stable g) (h : c.Valid k) : g k (expand c) = g c.K c.M := by
  have hk : 1 ≤ k := by have := h.expanded_length; omega
  have he := weight_compress hg hk (expand_subset h)
  rwa [compress_expand h] at he

end P66.Gap

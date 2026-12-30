import Runs
import Mathlib.Algebra.BigOperators.Group.List.Basic
namespace P66.Runs
variable {α : Type} [DecidableEq α] (free : α → Bool)

/-- Run data omit the forced length 1 at a rigid letter. -/
def sizes : List (α × ℕ) → List ℕ
  | [] => []
  | (x,t) :: rs =>
    if free x then (t+1) :: sizes rs else sizes rs

def attach : List α → List ℕ → List (α × ℕ)
  | [], _ => []
  | x :: xs, ts =>
    if free x then (x, ts.headD 1 - 1) :: attach xs ts.tail else (x, 0) :: attach xs ts

def stretch (xs : List α) (ts : List ℕ) := decode (attach free xs ts)

def skeleton (xs : List α) := (encode free xs).map Prod.fst

def lengths (xs : List α) := sizes free (encode free xs)

omit [DecidableEq α] in
theorem restore (rs : List (α × ℕ)) (hr : normal free rs) :
    attach free (rs.map Prod.fst) (sizes free rs) = rs := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    obtain ⟨x,t⟩ := a
    rw [normal] at hr
    specialize ih hr.2.2
    cases h : free x
    · have ht := hr.1.resolve_right (by simp [h])
      simp [sizes, attach, h, ht, ih]
    · simp [sizes, attach, h, ih]

theorem stretch_reduction (xs : List α) :
    stretch free (skeleton free xs) (lengths free xs) = xs := by
  rw [stretch, skeleton, lengths, restore free _ (normal_encode free xs), decode_encode]

omit [DecidableEq α] in
theorem letters_attach (xs : List α) (ts : List ℕ) :
    (attach free xs ts).map Prod.fst = xs := by
  induction xs generalizing ts with
  | nil => rfl
  | cons x xs ih =>
    rw [attach]
    split <;> simp [ih]

def reduced : List α → Prop
  | [] => True
  | x :: xs => (free x = true → xs.head? ≠ some x) ∧ reduced xs

omit [DecidableEq α] in
theorem attach_normal {xs : List α} (hx : reduced free xs) (ts : List ℕ) :
    normal free (attach free xs ts) := by
  induction xs generalizing ts with
  | nil => trivial
  | cons x xs ih =>
    rw [reduced] at hx
    have hf (us : List ℕ) : fresh free x (attach free xs us) := by
      have e := letters_attach free xs us
      cases h : attach free xs us with
      | nil => trivial
      | cons a rs =>
        obtain ⟨y,t⟩ := a
        rw [h, List.map_cons] at e
        rintro ⟨h1, h2⟩
        apply hx.1 h1
        rw [← e, List.head?_cons]
        exact congrArg some h2.symm
    rw [attach]
    split
    · exact ⟨Or.inr ‹_›, hf _, ih hx.2 _⟩
    · exact ⟨Or.inl rfl, hf _, ih hx.2 _⟩

def fits (xs : List α) (ts : List ℕ) : Prop :=
  ts.length = (xs.filter free).length ∧ ∀ t ∈ ts, 0 < t

omit [DecidableEq α] in
theorem sizes_attach {xs : List α} {ts : List ℕ} (h : fits free xs ts) :
    sizes free (attach free xs ts) = ts := by
  induction xs generalizing ts with
  | nil => exact (List.eq_nil_of_length_eq_zero h.1).symm
  | cons x xs ih =>
    cases hx : free x with
    | false =>
      simp only [attach, hx, Bool.false_eq_true, if_false, sizes]
      apply ih
      simpa [fits, List.filter_cons, hx] using h
    | true =>
      cases ts with
      | nil => simp [fits, hx] at h
      | cons t ts =>
        simp [fits, hx] at h
        simp [attach, hx, sizes, Nat.sub_add_cancel h.2.1, ih ⟨h.1,h.2.2⟩]

theorem reduction_stretch {xs : List α} {ts : List ℕ} (hx : reduced free xs)
    (ht : fits free xs ts) :
    skeleton free (stretch free xs ts) = xs ∧ lengths free (stretch free xs ts) = ts := by
  rw [skeleton, lengths, stretch, encode_decode free _ (attach_normal free hx _),
    letters_attach, sizes_attach free ht]
  exact ⟨rfl,rfl⟩

omit [DecidableEq α] in
theorem measure (rs : List (α × ℕ)) (hr : normal free rs) :
    fits free (rs.map Prod.fst) (sizes free rs) ∧
    (decode rs).length + (sizes free rs).length = rs.length + (sizes free rs).sum := by
  induction rs with
  | nil => simp [fits, sizes, decode]
  | cons a rs ih =>
    obtain ⟨x,t⟩ := a
    rw [normal] at hr
    obtain ⟨⟨hl,hp⟩,hs⟩ := ih hr.2.2
    cases h : free x
    · have ht := hr.1.resolve_right (by simp [h])
      simp [fits, sizes, decode, ht, h, hl]
      exact ⟨hp, by omega⟩
    · simp [fits, sizes, decode, h, hl]
      exact ⟨hp, by omega⟩

omit [DecidableEq α] in
theorem stretch_length {xs : List α} {ts : List ℕ} (hx : reduced free xs)
    (ht : fits free xs ts) :
    (stretch free xs ts).length + ts.length = xs.length + ts.sum := by
  have h := (measure free _ (attach_normal free hx ts)).2
  have hl := congrArg List.length (letters_attach free xs ts)
  rw [List.length_map] at hl
  rw [sizes_attach free ht,hl] at h
  exact h

theorem skeleton_reduced (xs : List α) : reduced free (skeleton free xs) := by
  have aux (rs : List (α × ℕ)) (hr : normal free rs) : reduced free (rs.map Prod.fst) := by
    induction rs with
    | nil => trivial
    | cons a rs ih =>
      obtain ⟨x,t⟩ := a
      rw [normal] at hr
      refine ⟨?_, ih hr.2.2⟩
      intro hx
      cases rs with
      | nil => simp
      | cons b rs =>
        obtain ⟨y,u⟩ := b
        intro e
        exact hr.2.1 ⟨hx,(Option.some.inj e).symm⟩
  exact aux _ (normal_encode free xs)

theorem lengths_fit (xs : List α) : fits free (skeleton free xs) (lengths free xs) :=
  (measure free _ (normal_encode free xs)).1

end P66.Runs

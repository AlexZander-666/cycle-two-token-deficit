import Mathlib.Data.List.Basic

/-! Ordered runs. Only labels marked extensible may repeat inside a run.
    The second coordinate counts repetitions *after* the first copy. -/
namespace P66.Runs
variable {α : Type} [DecidableEq α] (free : α → Bool)

def fresh (x : α) : List (α × ℕ) → Prop
  | [] => True
  | (y,_) :: _ => ¬(free x = true ∧ x = y)

def normal : List (α × ℕ) → Prop
  | [] => True
  | (x,t) :: rs => (t = 0 ∨ free x = true) ∧ fresh free x rs ∧ normal rs

def push (x : α) : List (α × ℕ) → List (α × ℕ)
  | [] => [(x,0)]
  | (y,t) :: rs =>
    if free x = true ∧ x = y then (x,t+1) :: rs else (x,0) :: (y,t) :: rs

def encode : List α → List (α × ℕ)
  | [] => []
  | x :: xs => push free x (encode xs)

def decode : List (α × ℕ) → List α
  | [] => []
  | (x,t) :: rs => List.replicate (t+1) x ++ decode rs

theorem decode_push (x : α) (rs : List (α × ℕ)) :
    decode (push free x rs) = x :: decode rs := by
  cases rs with
  | nil => rfl
  | cons a rs =>
    obtain ⟨y,t⟩ := a
    rw [push]
    split
    · rename_i h
      rw [← h.2]
      rfl
    · rfl

theorem decode_encode (xs : List α) : decode (encode free xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [encode, decode_push, ih]

theorem normal_push (x : α) {rs : List (α × ℕ)} (h : normal free rs) :
    normal free (push free x rs) := by
  cases rs with
  | nil => simp [push, normal, fresh]
  | cons a rs =>
    obtain ⟨y,t⟩ := a
    rw [push]
    split
    · rename_i he
      rw [← he.2] at h
      rw [normal] at h
      exact ⟨Or.inr he.1, h.2⟩
    · rename_i he
      exact ⟨Or.inl rfl, he, h⟩

theorem normal_encode (xs : List α) : normal free (encode free xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact normal_push free x ih

theorem push_fresh (x : α) {rs : List (α × ℕ)} (h : fresh free x rs) :
    push free x rs = (x,0) :: rs := by
  cases rs with
  | nil => rfl
  | cons a rs =>
    obtain ⟨y,t⟩ := a
    exact if_neg h

theorem encode_decode (rs : List (α × ℕ)) (h : normal free rs) :
    encode free (decode rs) = rs := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    obtain ⟨x,t⟩ := a
    rw [normal] at h
    obtain ⟨ht,hfresh,hn⟩ := h
    specialize ih hn
    rw [decode]
    induction t with
    | zero => exact (congrArg (push free x) ih).trans (push_fresh free x hfresh)
    | succ t hit =>
      have hx : free x = true := ht.resolve_left (Nat.succ_ne_zero _)
      rw [List.replicate_succ, List.cons_append, encode, hit (Or.inr hx), push, if_pos ⟨hx,rfl⟩]

theorem decode_injective {rs ss : List (α × ℕ)} (hr : normal free rs) (hs : normal free ss)
    (e : decode rs = decode ss) : rs = ss :=
  (encode_decode free rs hr).symm.trans ((congrArg (encode free) e).trans (encode_decode free ss hs))

end P66.Runs

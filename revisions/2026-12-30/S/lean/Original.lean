import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff

namespace P66

def alpha (n : ℕ) := n * (n / 2) / 2

def vertices (n : ℕ) : Finset (Finset ℕ) := (Finset.range n).powersetCard 2

def edges (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.range n).image fun i ↦ {i, (i + 1) % n}

def delta (x y : Finset ℕ) := (x \ y) ∪ (y \ x)

def independent (n : ℕ) (s : Finset (Finset ℕ)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, delta x y ∉ edges n

instance (n : ℕ) (s : Finset (Finset ℕ)) : Decidable (independent n s) := by
  unfold independent
  infer_instance

def family (n d : ℕ) : Finset (Finset (Finset ℕ)) :=
  (vertices n).powerset.filter fun s ↦ independent n s ∧ s.card + d = alpha n

def count (n d : ℕ) := (family n d).card

theorem mem_family (n d : ℕ) (s : Finset (Finset ℕ)) :
    s ∈ family n d ↔
      (∀ x ∈ s, x ⊆ Finset.range n ∧ x.card = 2) ∧
      independent n s ∧ s.card + d = alpha n := by
  simp only [family, Finset.mem_filter, Finset.mem_powerset, vertices,
    Finset.subset_iff, Finset.mem_powersetCard]

theorem below_zero {n d : ℕ} (h : alpha n < d) : count n d = 0 := by
  rw [count, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro s hs
  have := ((mem_family n d s).mp hs).2.2
  omega

theorem empty_once (n : ℕ) : count n (alpha n) = 1 := by
  have h : family n (alpha n) = {∅} := by
    ext s
    rw [mem_family, Finset.mem_singleton]
    constructor
    · intro hs
      exact Finset.card_eq_zero.mp (Nat.add_right_cancel (hs.2.2.trans (Nat.zero_add _).symm))
    · rintro rfl
      simp [independent]
  rw [count, h, Finset.card_singleton]

end P66

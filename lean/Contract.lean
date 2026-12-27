import Original
import Tail

/-! A correct table gives a finite exception list. This does not construct a table. -/
namespace P66
open Polynomial
abbrev Table := Finset (Term × ℕ)
abbrev Tables := ℕ → Table

def exactValue (s : Tables) (n : ℕ) :=
  tableCount (n % 4) (n / 4) (s (n % 4)) Prod.fst Prod.snd

noncomputable def tailPoly (s : Tables) (a : ℕ) :=
  tablePoly a (s a) Prod.fst Prod.snd

def predicted (s : Tables) (n : ℕ) :=
  tableEval (n % 4) (s (n % 4)) Prod.fst Prod.snd (n : ℚ)

def prefixValues (s : Tables) (d : ℕ) :=
  ((Finset.range (4*d+4)).filter (fun n ↦ 3 ≤ n)).image fun n ↦ (n, exactValue s n)

def exceptions (s : Tables) (d : ℕ) :=
  (prefixValues s d).filter fun z ↦ (z.2 : ℚ) ≠ predicted s z.1

structure Represents (d : ℕ) (s : Tables) : Prop where
  bounds : ∀ a < 4, ∀ z ∈ s a, z.1.Valid a d
  matchesGraph : ∀ n ≥ 3, exactValue s n = count n d

def Goal (generate : ℕ → Tables) : Prop := ∀ d, Represents d (generate d)

theorem predicted_eq (s : Tables) (n : ℕ) :
    predicted s n = (tailPoly s (n%4)).eval (n : ℚ) :=
  tableEval_eq _ _ _ _ _

namespace Represents
variable {d : ℕ} {s : Tables} (h : Represents d s)
include h

theorem degree {a : ℕ} (ha : a < 4) :
    (tailPoly s a).natDegree ≤ 4*d+2 :=
  degree_tablePoly (h.bounds a ha)

theorem tail_eq {n : ℕ} (hn : 4*d+4 ≤ n) :
    (tailPoly s (n%4)).eval (n : ℚ) = (count n d : ℚ) := by
  rw [← h.matchesGraph n (by omega)]
  exact eval_tablePoly_tail (h.bounds (n%4) (by omega)) hn

theorem prefix_iff (n v : ℕ) :
    (n,v) ∈ prefixValues s d ↔ 3 ≤ n ∧ n < 4*d+4 ∧ v = count n d := by
  simp only [prefixValues, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro ⟨m, ⟨hm,hl⟩, rfl, rfl⟩
    exact ⟨hl, hm, h.matchesGraph m hl⟩
  · rintro ⟨hl,hm,rfl⟩
    exact ⟨n, ⟨hm,hl⟩, rfl, h.matchesGraph n hl⟩

theorem exceptions_iff (n v : ℕ) :
    (n,v) ∈ exceptions s d ↔ 3 ≤ n ∧ v = count n d ∧
      (v : ℚ) ≠ (tailPoly s (n%4)).eval (n : ℚ) := by
  rw [exceptions, Finset.mem_filter, h.prefix_iff]
  change (_ ∧ _ ∧ _) ∧ (v : ℚ) ≠ predicted s n ↔ _
  rw [predicted_eq]
  constructor
  · rintro ⟨⟨a,_,b⟩,c⟩
    exact ⟨a,b,c⟩
  · rintro ⟨a,rfl,c⟩
    exact ⟨⟨a, lt_of_not_ge (fun hn ↦ c (h.tail_eq hn).symm),rfl⟩, c⟩
end Represents
end P66

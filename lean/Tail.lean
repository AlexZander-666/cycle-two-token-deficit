import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-!
# The polynomial conversion for the finite table in §4

At residue zero we first group a pair of representatives differing in the initial
lower full run. The paired index stores the number of *other* positive runs.
The finite table itself is a parameter. Its construction and correspondence with
the graph count are separate obligations.
-/

namespace P66

open Polynomial

/-- Positive compositions, with the empty composition allowed exactly at zero. -/
def posCount : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | t + 1, j + 1 => t.choose j

/-- The initial run can be empty or positive, even at the endpoint t = 0. -/
theorem posCount_pair (t j : ℕ) :
    posCount t j + posCount t (j + 1) = t.choose j := by
  cases t <;> cases j <;> simp [posCount, Nat.choose_succ_succ]

/-- Reserve b places out of n. A negative remainder is impossible, even when s = 0. -/
def slots (n b s : ℕ) : ℕ := if b ≤ n then posCount (n - b) s else 0

theorem slots_pair (n b j : ℕ) :
    slots n b j + slots n b (j + 1) = if b ≤ n then (n - b).choose j else 0 := by
  unfold slots
  split
  · exact posCount_pair _ _
  · rfl

/-- The table key. At residue zero, h counts positive runs other than the initial one. -/
structure Term where
  r : ℕ
  h : ℕ
  p : ℕ
  u : ℕ
  deriving DecidableEq, Repr

/-- Bounds required of each table entry. -/
def Term.Valid (a d : ℕ) (T : Term) : Prop :=
  T.r ≤ d ∧ T.h ≤ 2 * T.r + (if a = 0 then 1 else 2) ∧
  T.p ≤ 2 * d + (if a = 3 then 1 else 0) ∧ T.u ≤ T.p + 1

/-- Formula (1) after grouping pairs. The input is n = 4q + a. -/
def Term.weight (a q : ℕ) (T : Term) : ℕ :=
  (if a = 0 then
    if T.r + 1 ≤ q then (q - (T.r + 1)).choose T.h else 0
   else slots q T.r T.h) *
  slots (2 * q + a / 2) (T.p + 1) T.u

/-- Equality with the ungrouped formula, also for inputs before the tail. -/
theorem Term.weight_zero (q : ℕ) (T : Term) :
    T.weight 0 q =
      slots q (T.r + 1) T.h * slots (2 * q) (T.p + 1) T.u +
      slots q (T.r + 1) (T.h + 1) * slots (2 * q) (T.p + 1) T.u := by
  rw [← add_mul, slots_pair]
  simp [Term.weight]

noncomputable section

/-- Binomial polynomial evaluated symbolically at an affine polynomial. -/
def binPoly (f : ℚ[X]) (j : ℕ) : ℚ[X] :=
  C (j.factorial : ℚ)⁻¹ * (descPochhammer ℚ j).comp f

theorem eval_binPoly {f : ℚ[X]} {x : ℚ} {t : ℕ} (hf : f.eval x = t) (j : ℕ) :
    (binPoly f j).eval x = (t.choose j : ℚ) := by
  rw [binPoly, eval_mul, eval_C, eval_comp, hf, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]

theorem degree_binPoly {f : ℚ[X]} (hf : f.natDegree ≤ 1) (j : ℕ) :
    (binPoly f j).natDegree ≤ j := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]
  refine natDegree_comp_le.trans ?_
  rw [descPochhammer_natDegree]
  simpa using Nat.mul_le_mul_left j hf

/-- Polynomial for positive compositions at strictly positive total. -/
def posPoly (f : ℚ[X]) : ℕ → ℚ[X]
  | 0 => 0
  | j + 1 => binPoly (f - 1) j

theorem eval_posPoly {f : ℚ[X]} {x : ℚ} {t : ℕ} (hf : f.eval x = t)
    (ht : 0 < t) (j : ℕ) : (posPoly f j).eval x = (posCount t j : ℚ) := by
  cases t with
  | zero => exact False.elim (by omega)
  | succ t =>
    cases j with
    | zero => simp [posPoly, posCount]
    | succ j =>
      apply eval_binPoly
      simp [hf]

theorem degree_posPoly {f : ℚ[X]} (hf : f.natDegree ≤ 1) (j : ℕ) :
    (posPoly f j).natDegree ≤ j - 1 := by
  cases j with
  | zero => simp [posPoly]
  | succ j =>
    apply degree_binPoly
    exact (natDegree_sub_le _ _).trans (max_le hf (by simp))

/-- The quotient q = (n - a)/4 on the specified residue class. -/
def qPoly (a : ℕ) : ℚ[X] := (X - C (a : ℚ)) * C (1 / 4 : ℚ)

theorem eval_qPoly (a q : ℕ) : (qPoly a).eval (↑(4 * q + a : ℕ)) = (q : ℚ) := by
  simp [qPoly]
  ring

theorem degree_qPoly (a : ℕ) : (qPoly a).natDegree ≤ 1 := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, add_zero, natDegree_X_sub_C]

/-- The vertical factor for the paired or unpaired table, respectively. -/
def Term.vertical (a : ℕ) (T : Term) : ℚ[X] :=
  if a = 0 then binPoly (qPoly a - C (↑(T.r + 1 : ℕ) : ℚ)) T.h
  else posPoly (qPoly a - C (T.r : ℚ)) T.h

/-- The number of positions available for positive horizontal lengths. -/
def Term.spanPoly (a : ℕ) (T : Term) : ℚ[X] :=
  C 2 * qPoly a + C (↑(a / 2 : ℕ) : ℚ) - C (↑(T.p + 1 : ℕ) : ℚ)

/-- Formula (2) in paired form, in the original variable n. -/
def Term.poly (a : ℕ) (T : Term) : ℚ[X] :=
  T.vertical a * posPoly (T.spanPoly a) T.u

theorem Term.eval_poly {a d q : ℕ} {T : Term} (hT : T.Valid a d) (hq : d + 1 ≤ q) :
    (T.poly a).eval (↑(4 * q + a : ℕ)) = (T.weight a q : ℚ) := by
  obtain ⟨hr, _, hp, _⟩ := hT
  have hw : T.p + 1 < 2 * q + a / 2 := by split at hp <;> omega
  have hs : (T.spanPoly a).eval (↑(4 * q + a : ℕ)) =
      (↑(2 * q + a / 2 - (T.p + 1) : ℕ) : ℚ) := by
    rw [Term.spanPoly, eval_sub, eval_add, eval_mul, eval_qPoly, eval_C, eval_C, eval_C,
      Nat.cast_sub hw.le, Nat.cast_add (2 * q) (a / 2), Nat.cast_mul, Nat.cast_ofNat]
  have hh : slots (2 * q + a / 2) (T.p + 1) T.u =
      posCount (2 * q + a / 2 - (T.p + 1)) T.u := if_pos hw.le
  rw [Term.poly, eval_mul, eval_posPoly hs (by omega), Term.weight, Nat.cast_mul,
    hh]
  congr 1
  unfold Term.vertical
  by_cases ha : a = 0
  · rw [if_pos ha, if_pos ha, if_pos (show T.r + 1 ≤ q by omega)]
    apply eval_binPoly
    rw [eval_sub, eval_qPoly, eval_C, Nat.cast_sub (by omega)]
  · rw [if_neg ha, if_neg ha, slots, if_pos (show T.r ≤ q by omega)]
    apply eval_posPoly
    · rw [eval_sub, eval_qPoly, eval_C, Nat.cast_sub (by omega)]
    · omega

theorem Term.degree_poly {a d : ℕ} {T : Term} (hT : T.Valid a d) :
    (T.poly a).natDegree ≤ 4 * d + 2 := by
  obtain ⟨hr, hh, hp, hu⟩ := hT
  have hq (b : ℚ) : (qPoly a - C b).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (degree_qPoly a) (by simp))
  have hv : (T.vertical a).natDegree ≤ 2 * d + 1 := by
    unfold Term.vertical
    split
    · refine (degree_binPoly (hq _) _).trans ?_
      split at hh <;> omega
    · refine (degree_posPoly (hq _) _).trans ?_
      split at hh <;> omega
  have hs : (T.spanPoly a).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
    refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    exact degree_qPoly a
  refine natDegree_mul_le.trans ((Nat.add_le_add hv (degree_posPoly hs T.u)).trans ?_)
  split at hp <;> omega

end

variable {ι : Type*}

/-- Finite sum of the exact counts, including all initial values. -/
def tableCount (a q : ℕ) (s : Finset ι) (key : ι → Term) (c : ι → ℕ) : ℕ :=
  ∑ i ∈ s, c i * (key i).weight a q

/-- The polynomial for one residue. Use c = 1 for a table of individual representatives. -/
noncomputable def tablePoly (a : ℕ) (s : Finset ι) (key : ι → Term) (c : ι → ℕ) : ℚ[X] :=
  ∑ i ∈ s, C (c i : ℚ) * (key i).poly a

theorem eval_tablePoly {a d q : ℕ} {s : Finset ι} {key : ι → Term} {c : ι → ℕ}
    (h : ∀ i ∈ s, (key i).Valid a d) (hq : d + 1 ≤ q) :
    (tablePoly a s key c).eval (↑(4 * q + a : ℕ)) = (tableCount a q s key c : ℚ) := by
  rw [tablePoly, eval_finsetSum, tableCount, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [eval_mul, eval_C, Term.eval_poly (h i hi) hq, Nat.cast_mul]

theorem degree_tablePoly {a d : ℕ} {s : Finset ι} {key : ι → Term} {c : ι → ℕ}
    (h : ∀ i ∈ s, (key i).Valid a d) :
    (tablePoly a s key c).natDegree ≤ 4 * d + 2 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]
  exact Term.degree_poly (h i hi)

/-- The common threshold, stated in the original variable. -/
theorem eval_tablePoly_tail {d n : ℕ} {s : Finset ι} {key : ι → Term} {c : ι → ℕ}
    (h : ∀ i ∈ s, (key i).Valid (n % 4) d) (hn : 4 * d + 4 ≤ n) :
    (tablePoly (n % 4) s key c).eval (n : ℚ) = (tableCount (n % 4) (n / 4) s key c : ℚ) := by
  have he := eval_tablePoly (c := c) (q := n / 4) h (by omega)
  rwa [Nat.div_add_mod] at he

/-- Executable falling factorial at an arbitrary rational input. -/
def falling (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | j + 1 => falling x j * (x - j)

theorem falling_eq (x : ℚ) (j : ℕ) :
    falling x j = (descPochhammer ℚ j).eval x := by
  induction j with
  | zero => simp [falling]
  | succ j ih =>
    rw [falling, ih, descPochhammer_succ_right, eval_mul, eval_sub, eval_X, eval_natCast]

/-- Executable evaluation of Bⱼ, including negative arguments. -/
def binEval (x : ℚ) (j : ℕ) : ℚ := (j.factorial : ℚ)⁻¹ * falling x j

theorem binEval_eq (f : ℚ[X]) (x : ℚ) (j : ℕ) :
    binEval (f.eval x) j = (binPoly f j).eval x := by
  rw [binEval, falling_eq, binPoly, eval_mul, eval_C, eval_comp]

def posEval (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | j + 1 => binEval (x - 1) j

theorem posEval_eq (f : ℚ[X]) (x : ℚ) (j : ℕ) :
    posEval (f.eval x) j = (posPoly f j).eval x := by
  cases j with
  | zero => simp [posEval, posPoly]
  | succ j => rw [posEval, posPoly, ← binEval_eq, eval_sub, eval_one]

/-- Exact executable evaluation of one polynomial term, even before the threshold. -/
def Term.polyEval (a : ℕ) (T : Term) (x : ℚ) : ℚ :=
  let q := (x - a) * (1 / 4)
  (if a = 0 then binEval (q - ↑(T.r + 1 : ℕ)) T.h else posEval (q - T.r) T.h) *
    posEval (2 * q + ↑(a / 2 : ℕ) - ↑(T.p + 1 : ℕ)) T.u

theorem Term.polyEval_eq (a : ℕ) (T : Term) (x : ℚ) :
    T.polyEval a x = (T.poly a).eval x := by
  unfold Term.polyEval Term.poly Term.vertical Term.spanPoly qPoly
  split <;> simp only [eval_mul, ← binEval_eq, ← posEval_eq, eval_sub, eval_add, eval_C, eval_X]

/-- Exact executable evaluation of the polynomial associated to a table. -/
def tableEval (a : ℕ) (s : Finset ι) (key : ι → Term) (c : ι → ℕ) (x : ℚ) : ℚ :=
  ∑ i ∈ s, (c i : ℚ) * (key i).polyEval a x

theorem tableEval_eq (a : ℕ) (s : Finset ι) (key : ι → Term) (c : ι → ℕ) (x : ℚ) :
    tableEval a s key c x = (tablePoly a s key c).eval x := by
  rw [tableEval, tablePoly, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Term.polyEval_eq, eval_mul, eval_C]

end P66

#print axioms P66.Term.weight_zero
#print axioms P66.eval_tablePoly
#print axioms P66.degree_tablePoly
#print axioms P66.eval_tablePoly_tail
#print axioms P66.tableEval_eq

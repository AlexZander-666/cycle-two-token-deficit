import Tail

/-! # Executable coefficient extraction from the factored table formula

Coefficient streams are functions from naturals to rationals. At every step of
a falling factorial we cache the prefix through the requested index. The update
uses the Cauchy product. No division by an input-dependent polynomial is needed.
-/

namespace P66
open Polynomial

namespace Coeff

/-- Materialise a prefix for reuse by the next convolution. -/
def cache (limit : ℕ) (f : ℕ → ℚ) : ℕ → ℚ :=
  let xs := (List.range (limit + 1)).map f
  fun j ↦ if h : j < xs.length then xs[j] else f j

theorem cache_eq (limit : ℕ) (f : ℕ → ℚ) : cache limit f = f := by
  funext j
  unfold cache
  split
  · rw [List.getElem_map, List.getElem_range]
  · rfl

def convolve (f g : ℕ → ℚ) (j : ℕ) : ℚ :=
  ∑ x ∈ Finset.antidiagonal j, f x.1 * g x.2

theorem convolve_eq (p q : ℚ[X]) : convolve p.coeff q.coeff = (p * q).coeff :=
  funext fun j ↦ (coeff_mul p q j).symm

def constant (c : ℚ) (j : ℕ) : ℚ := if j = 0 then c else 0

/-- Coefficients of the descending factorial, prior to the factorial denominator. -/
def descend (limit : ℕ) (f : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0 => constant 1
  | n + 1 =>
    let prev := descend limit f n
    cache limit (convolve prev (fun j ↦ f j - constant n j))

theorem descend_eq (limit : ℕ) (p : ℚ[X]) (n : ℕ) :
    descend limit p.coeff n = ((descPochhammer ℚ n).comp p).coeff := by
  induction n with
  | zero =>
    funext j
    rw [descend, descPochhammer_zero, one_comp, coeff_one]
    rfl
  | succ n ih =>
    have hs : (fun j ↦ p.coeff j - constant n j) = (p - (n : ℚ[X])).coeff := by
      funext j
      rw [coeff_sub, ← _root_.map_natCast (C : ℚ →+* ℚ[X]), coeff_C]
      rfl
    rw [descend, cache_eq, ih, hs, convolve_eq, descPochhammer_succ_right, mul_comp,
      sub_comp, X_comp, natCast_comp]

def bin (limit : ℕ) (f : ℕ → ℚ) (n : ℕ) : ℕ → ℚ :=
  let stream := descend limit f n
  fun j ↦ (n.factorial : ℚ)⁻¹ * stream j

theorem bin_eq (limit : ℕ) (p : ℚ[X]) (n : ℕ) :
    bin limit p.coeff n = (binPoly p n).coeff := by
  funext j
  rw [bin, descend_eq, binPoly, coeff_C_mul]

def positive (limit : ℕ) (f : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0 => fun _ ↦ 0
  | n + 1 => bin limit (fun j ↦ f j - constant 1 j) n

theorem positive_eq (limit : ℕ) (p : ℚ[X]) (n : ℕ) :
    positive limit p.coeff n = (posPoly p n).coeff := by
  cases n with
  | zero => exact funext fun j ↦ (coeff_zero j).symm
  | succ n =>
    have hs : (fun j ↦ p.coeff j - constant 1 j) = (p - 1).coeff := by
      funext j
      rw [coeff_sub, coeff_one]
      rfl
    rw [positive, hs, bin_eq, posPoly]

def q (a j : ℕ) : ℚ := ((if 1 = j then 1 else 0) - constant a j) * (1 / 4)

theorem q_eq (a : ℕ) : q a = (qPoly a).coeff := by
  funext j
  rw [qPoly, coeff_mul_C, coeff_sub, coeff_X, coeff_C]
  rfl

def vertical (limit a : ℕ) (T : Term) : ℕ → ℚ :=
  if a = 0 then bin limit (fun j ↦ q a j - constant (↑(T.r + 1 : ℕ)) j) T.h
  else positive limit (fun j ↦ q a j - constant T.r j) T.h

theorem vertical_eq (limit a : ℕ) (T : Term) :
    vertical limit a T = (T.vertical a).coeff := by
  have hs (c : ℚ) : (fun j ↦ q a j - constant c j) = (qPoly a - C c).coeff := by
    funext j
    rw [q_eq, coeff_sub, coeff_C]
    rfl
  unfold vertical Term.vertical
  split
  · rw [hs, bin_eq]
  · rw [hs, positive_eq]

def span (a : ℕ) (T : Term) (j : ℕ) : ℚ :=
  2 * q a j + constant (↑(a / 2 : ℕ)) j - constant (↑(T.p + 1 : ℕ)) j

theorem span_eq (a : ℕ) (T : Term) : span a T = (T.spanPoly a).coeff := by
  funext j
  rw [span, q_eq, Term.spanPoly, coeff_sub, coeff_add, coeff_C_mul, coeff_C, coeff_C]
  rfl

/-- One coefficient of the product of the two directional factors. -/
def term (a : ℕ) (T : Term) (j : ℕ) : ℚ :=
  convolve (vertical j a T) (positive j (span a T) T.u) j

theorem term_eq (a : ℕ) (T : Term) (j : ℕ) : term a T j = (T.poly a).coeff j := by
  rw [term, vertical_eq, span_eq, positive_eq, convolve_eq, Term.poly]

end Coeff

variable {ι : Type*}

/-- Exact rational coefficient of the polynomial for one residue, computed from the table. -/
def tableCoeff (a : ℕ) (s : Finset ι) (key : ι → Term) (c : ι → ℕ) (j : ℕ) : ℚ :=
  ∑ i ∈ s, (c i : ℚ) * Coeff.term a (key i) j

theorem tableCoeff_eq (a : ℕ) (s : Finset ι) (key : ι → Term) (c : ι → ℕ) (j : ℕ) :
    tableCoeff a s key c j = (tablePoly a s key c).coeff j := by
  rw [tableCoeff, tablePoly, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  rw [Coeff.term_eq, coeff_C_mul]

/-- Above the uniform degree bound no omitted coefficient is nonzero. -/
theorem tableCoeff_zero {d a j : ℕ} {s : Finset ι} {key : ι → Term} {c : ι → ℕ}
    (h : ∀ i ∈ s, (key i).Valid a d) (hj : 4 * d + 2 < j) :
    tableCoeff a s key c j = 0 := by
  rw [tableCoeff_eq]
  exact coeff_eq_zero_of_natDegree_lt ((degree_tablePoly h).trans_lt hj)

end P66

#print axioms P66.tableCoeff_eq
#print axioms P66.tableCoeff_zero

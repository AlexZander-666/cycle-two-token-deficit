import Solution

/-! Supplement for the revised two-token cycle paper. All tables, array
predicates and graph vertices below are those of the released development. -/
namespace P66.Revision
open Finset Polynomial

/-- Pascal as an identity of polynomials, including the absent-run convention. -/
theorem pascal (f : ℚ[X]) (j : ℕ) :
    posPoly f j + posPoly f (j + 1) = binPoly f j := by
  cases j with
  | zero => simp [posPoly, binPoly]
  | succ j =>
    have step := congrArg (fun p : ℚ[X] => p.comp f)
      (descPochhammer_succ_comp_X_sub_one ℚ j)
    simp only [smul_eq_mul, sub_comp, add_comp, mul_comp, natCast_comp, one_comp,
      comp_assoc, X_comp] at step
    have fac : C ((↑(j+1).factorial : ℚ)⁻¹) * (↑j + 1) =
        (C ((↑j.factorial : ℚ)⁻¹) : ℚ[X]) := by
      have nz : (↑j + 1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      rw [← map_natCast C j, ← map_one C, ← map_add, ← map_mul, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_succ, mul_inv_rev, mul_assoc, inv_mul_cancel₀ nz, mul_one]
    rw [posPoly, posPoly, binPoly, binPoly, binPoly, step, mul_sub, ← mul_assoc, fac]
    ring

/-- The executable version uses rational arguments even to the left of the tail. -/
theorem pascal_eval (t : ℚ) (j : ℕ) :
    posEval t j + posEval t (j + 1) = binEval t j := by
  simpa only [eval_add, ← posEval_eq, ← binEval_eq, eval_X] using
    congrArg (Polynomial.eval t) (pascal X j)

theorem bin_nat (t j : ℕ) : binEval (t : ℚ) j = (t.choose j : ℚ) := by
  simpa only [← binEval_eq, eval_X] using
    eval_binPoly (f := X) (x := (t : ℚ)) (t := t) (eval_X) j

/-- This is the discrepancy of each individual positive-length term at zero. -/
theorem sign_at_zero (j : ℕ) : posEval 0 (j + 1) = (-1 : ℚ)^j := by
  induction j with
  | zero => simp [posEval, binEval, falling]
  | succ j ih =>
    have e := pascal_eval 0 (j + 1)
    rw [ih, ← Nat.cast_zero (R := ℚ), bin_nat, Nat.choose_zero_succ, Nat.cast_zero] at e
    rw [pow_succ, mul_neg_one]
    exact eq_neg_of_add_eq_zero_right e

/-- At t = 0 the two exact terms and their formal replacements agree in sum. -/
theorem cancel_at_zero (j : ℕ) :
    (posCount 0 j : ℚ) + posCount 0 (j + 1) =
      posEval 0 j + posEval 0 (j + 1) := by
  rw [← Nat.cast_add, posCount_pair, pascal_eval, ← Nat.cast_zero (R := ℚ), bin_nat]

theorem first_boundary :
    posCount 0 0 = 1 ∧ posCount 0 1 = 0 ∧ posEval 0 0 = 0 ∧ posEval 0 1 = 1 := by
  simp [posCount, posEval, binEval, falling]

/-- The paper's P, with a signed total to avoid truncated subtraction. -/
def P (t : ℤ) (s : ℕ) : ℕ := if 0 ≤ t then posCount t.toNat s else 0

theorem P_neg {t : ℤ} (ht : t < 0) (s : ℕ) : P t s = 0 :=
  if_neg (not_le.mpr ht)

theorem P_nat (t s : ℕ) : P (t : ℤ) s = posCount t s := by simp [P]

theorem P_zero (s : ℕ) : P 0 s = if s = 0 then 1 else 0 := by
  cases s <;> simp [P, posCount]

theorem P_slots (n b s : ℕ) : P ((n : ℤ) - b) s = slots n b s := by
  by_cases h : b ≤ n
  · rw [← Nat.cast_sub h, P_nat, slots, if_pos h]
  · rw [P_neg (by omega), slots, if_neg h]

theorem P_pos {t : ℕ} (ht : 0 < t) (s : ℕ) :
    posEval t s = (P t s : ℚ) := by
  rw [P_nat]
  simpa only [← posEval_eq, eval_X] using
    eval_posPoly (f := X) (x := (t : ℚ)) (t := t) eval_X ht s

theorem P_pair (t : ℤ) (j : ℕ) :
    P t j + P t (j+1) = if 0 ≤ t then t.toNat.choose j else 0 := by
  by_cases ht : 0 ≤ t <;> simp [P, ht, posCount_pair]

/-- Signed list semantics, including the negative and empty cases. -/
def lists (t : ℤ) (s : ℕ) :=
  if 0 ≤ t then posLists t.toNat s else (∅ : Finset (List ℕ))

theorem lists_spec (t : ℤ) (s : ℕ) (v : List ℕ) :
    (v ∈ lists t s ↔ v.length = s ∧ (v.sum : ℤ) = t ∧ ∀ x ∈ v, 0 < x) ∧
    (lists t s).card = P t s := by
  by_cases ht : 0 ≤ t
  · simp only [lists, P, if_pos ht, mem_posLists, card_posLists]
    have h : v.sum = t.toNat ↔ (v.sum : ℤ) = t := by omega
    simp only [h, and_true]
  · have h : (v.sum : ℤ) ≠ t := by omega
    simp only [lists, P, if_neg ht, h, false_and, and_false, notMem_empty, card_empty]
    simp

variable {n d : ℕ}

/-- Decode a legal rectangle without quotienting the cyclic labels. -/
noncomputable def labelled (hn : 3 ≤ n) (d : ℕ) :
    {S // S ∈ actual n d} ≃ {s // s ∈ family n d} :=
  (actualEquiv hn d).symm.trans (arcFamilyEquiv hn d)

/-- Recover the selected bit at the *same* start, including the canonical
half-range of diameter starts. -/
theorem label_iff (hn : 3 ≤ n) (S : {S // S ∈ actual n d}) (a : Arc n) :
    (a.j - 1, a.x) ∈ S.val ↔ {a.x, (a.x + a.j) % n} ∈ (labelled hn d S).val := by
  obtain ⟨s, rfl⟩ := (actualEquiv hn d).surjective S
  change a.cell ∈ packed s.val ↔ a.pair ∈ (arcFamilyEquiv hn d
    ((actualEquiv hn d).symm ((actualEquiv hn d) s))).val
  rw [Equiv.symm_apply_apply]
  exact (mem_map' ⟨Arc.cell, Arc.cell_injective⟩).trans
    (mem_map' ⟨Arc.pair, Arc.pair_injective⟩).symm

/-- An arbitrary lower start sees upper starts y and y-1 in a long row. -/
theorem long_interface (hn : 3 ≤ n) (a b : Arc n)
    (hj : b.j = a.j + 1) (hb : 2 * b.j < n) :
    delta a.pair b.pair ∈ edges n ↔ a.x = b.x ∨ (b.x + 1) % n = a.x := by
  rw [adjacent_layers hn a b hj, wrap_mod b.bound (by omega) a.bound]
  simp [hb.ne]

/-- The two orientations already differ on the example in the paper. -/
theorem orientation_nine :
    delta {0,2} {8,2} ∈ edges 9 ∧ delta {0,2} {1,4} ∉ edges 9 ∧
    ¬ (Rep.mk (actualLayout 9) {(1,0),(2,8)}).edges 1 ∧
      (Rep.mk (actualLayout 9) {(1,0),(2,1)}).edges 1 := by
  exact ⟨by decide, by decide, of_decide_eq_false (inst := Rep.decidableEdges 1 _) rfl,
    of_decide_eq_true (inst := Rep.decidableEdges 1 _) rfl⟩

/-- Lengths in the unpaired formula, evaluated in ℤ even on the short prefix. -/
def v (a q : ℕ) (T : Term) : ℤ :=
  (q : ℤ) - (if a = 0 then 1 else 0) - T.r

def w (a q : ℕ) (T : Term) : ℤ :=
  ((2*q + a/2 : ℕ) : ℤ) - (T.p+1 : ℕ)

def raw (a q : ℕ) (T : Term) : ℕ :=
  P (v a q T) T.h * P (w a q T) T.u

def addLower (T : Term) : Term := { T with h := T.h + 1 }

/-- At a = 0 one stored key encodes two terms, for every q, even below threshold. -/
theorem split_weight (a q : ℕ) (T : Term) :
    T.weight a q = raw a q T + if a = 0 then raw a q (addLower T) else 0 := by
  by_cases ha : a = 0
  · subst a
    have hv : (q : ℤ) - 1 - T.r = (q : ℤ) - (↑(T.r+1 : ℕ) : ℤ) := by omega
    simp only [Term.weight_zero, raw, v, w, addLower, if_true, hv, P_slots,
      Nat.zero_div, Nat.add_zero]
  · simp only [Term.weight, raw, v, w, if_neg ha, sub_zero, P_slots, add_zero]

/-- The vertical zero is possible only at the first admissible quotient,
with all d deficient pairs present. There is no horizontal zero in the tail. -/
theorem threshold {a q : ℕ} {T : Term} (h : T.Valid a d)
    (hq : d+1 ≤ q) :
    1 + (↑(a/2 : ℕ) : ℤ) - (if a = 3 then 1 else 0) ≤ w a q T ∧
    1 ≤ w a q T ∧ 0 ≤ v a q T ∧
    (v a q T = 0 ↔ a = 0 ∧ q = d+1 ∧ T.r = d) := by
  obtain ⟨hr, _, hp, _⟩ := h
  unfold w v
  split_ifs at * <;> omega

theorem paired_vertical (T : Term) :
    T.vertical 0 =
      posPoly (qPoly 0 - C (↑(T.r+1 : ℕ) : ℚ)) T.h +
      posPoly (qPoly 0 - C (↑(T.r+1 : ℕ) : ℚ)) (T.h + 1) := by
  rw [pascal, Term.vertical, if_pos rfl]

/-- Equality of the *whole* paired term at the threshold, including h = 0. -/
theorem endpoint {T : Term} (h : T.Valid 0 d) (hr : T.r = d) :
    (T.poly 0).eval (↑(4 * (d+1) : ℕ)) =
      (if T.h = 0 then (P (w 0 (d+1) T) T.u : ℚ) else 0) := by
  have he := T.eval_poly h (le_refl (d+1))
  rw [split_weight, if_pos rfl] at he
  have hz := (threshold h (le_refl (d+1))).2.2.2.mpr ⟨rfl,rfl,hr⟩
  have hz' : v 0 (d+1) (addLower T) = 0 := hz
  rw [Nat.add_zero] at he
  rw [he, raw, raw, hz, hz', P_zero, P_zero]
  split <;> simp_all only [addLower, Nat.succ_ne_zero, if_false, zero_mul,
    add_zero, one_mul, Nat.cast_zero]

/-- Insert the optional lower pair at the bottom of a residue-zero array. -/
def prepend (R : Rep) := Vertical.ins R 0 0

theorem shifted (R : Rep) (j x : ℕ) :
    (j+2,x) ∈ (prepend R).bits 0 ↔ (j,x) ∈ R.bits 0 :=
  Vertical.above (Nat.zero_le 1) (Nat.zero_le j)

theorem prepend_marks (R : Rep) : (prepend R).marks 0 = R.marks 0 := by
  ext i
  rw [Rep.marks, Rep.marks, mem_filter, mem_filter]
  apply and_congr_right
  intro hi
  change i ∈ range (R.shape.k - 1) at hi
  rw [mem_range] at hi
  have bottom (x : ℕ) (hx : x < 2*R.shape.k) : (0,x) ∈ (prepend R).bits 0 := by
    exact (Vertical.inserted (s := 0) (Nat.zero_le 1) (Nat.zero_le 1)).mpr
      ⟨rfl, by simpa [Layout.width] using hx⟩
  have hs (t x : ℕ) :
      (2*(t+1)+1,x) ∈ (prepend R).bits 0 ↔ (2*t+1,x) ∈ R.bits 0 := by
    rw [show 2*(t+1)+1 = 2*t+1+2 by omega, shifted]
  have hl (t x : ℕ) :
      (2*(t+1),x) ∈ (prepend R).bits 0 ↔ (2*t,x) ∈ R.bits 0 := by
    rw [Nat.mul_succ, shifted]
  have hm : (prepend R).shape.m = R.shape.m + 1 := rfl
  have hk : (prepend R).shape.k = R.shape.k := rfl
  simp only [Rep.marked, hm, hk, hl, true_and, Nat.zero_ne_add_one, false_and, or_false]
  apply or_congr_left
  constructor
  · rintro ⟨t,ht,x,hx,e⟩
    cases t with
    | zero =>
      simp only [mem_insert, mem_singleton] at hx
      have hx₀ := bottom x (by omega)
      have hx₁ := bottom (x+1) (by omega)
      simp [hx₀, hx₁] at e
    | succ t =>
      refine ⟨t, by simpa using ht, x, hx, ?_⟩
      simpa only [hl, hs] using e
  · rintro ⟨t,ht,x,hx,e⟩
    refine ⟨t+1, by simpa using ht, x, hx, ?_⟩
    simpa only [hl, hs] using e

theorem prepend_full (R : Rep) :
    (prepend R).shape.full = insert 0 (R.shape.full.map (Vertical.rowEmb 0)) := rfl

theorem no_zero (s : Finset ℕ) : 0 ∉ s.map (Vertical.rowEmb 0) := by
  rintro h
  obtain ⟨j,_,hj⟩ := mem_map.mp h
  change Vertical.shift 0 j = 0 at hj
  simp [Vertical.shift] at hj

theorem prepend_key (R : Rep) : (prepend R).key 0 = addLower (R.key 0) := by
  have hm : (prepend R).shape.m = R.shape.m + 1 := rfl
  simp only [Rep.key, Layout.numX, prepend_full, card_insert_of_notMem (no_zero _),
    card_map, hm, Nat.add_sub_add_right, prepend_marks, addLower]
  rfl

theorem prepend_injective : Function.Injective prepend := by
  rintro ⟨⟨m,k,s⟩,B⟩ ⟨⟨m',k',s'⟩,B'⟩ he
  have hf := congrArg (fun R : Rep => R.shape.full.erase 0) he
  simp only [prepend_full, erase_insert (no_zero _)] at hf
  have hs : s = s' := map_injective (Vertical.rowEmb 0) hf
  have hb : B = B' := map_injective (Vertical.cellEmb 0) (congrArg Rep.extra he)
  have hm : m+1 = m'+1 := congrArg (fun R : Rep => R.shape.m) he
  have hk : k = k' := congrArg (fun R : Rep => R.shape.k) he
  rw [Nat.succ.inj hm, hk, hs, hb]

theorem stored_no_lower {R : Rep} (hr : R ∈ representatives d 0) :
    0 ∉ R.shape.full :=
  (Layout.mem_enumerate.mp (mem_representatives.mp hr).1).2.2.2.2.1 rfl

theorem halves_disjoint (d : ℕ) :
    Disjoint (representatives d 0) ((representatives d 0).image prepend) := by
  rw [disjoint_left]
  intro R hr hi
  obtain ⟨S,_,rfl⟩ := mem_image.mp hi
  exact stored_no_lower hr (by rw [prepend_full]; exact mem_insert_self ..)

/-- The unpaired table in the paper. Both partners occur exactly once. -/
def paper (d a : ℕ) :=
  if a = 0 then representatives d 0 ∪ (representatives d 0).image prepend
  else representatives d a

section Layouts
open LayoutRun LayoutRun.Tag

/-- Direct trial test, allowing either choice of the first run.
The fiber predicate checks free cells, all edges and strict deficits. -/
def trial (d a k : ℕ) (xs : List Tag) (B : Finset (ℕ × ℕ)) : Prop :=
  1 ≤ k ∧ k ≤ 4*d+4 ∧ (a = 1 → 0 < xs.length) ∧ numX xs ≤ d ∧ good xs ∧ Runs.reduced full xs ∧
  B ∈ fiber d a (layout k xs) ∧ (Rep.mk (layout k xs) B).separated a

theorem trial_iff (d : ℕ) {a : ℕ} (ha : a < 4) (k : ℕ) (xs : List Tag) (B : Finset (ℕ × ℕ)) :
    Rep.mk (layout k xs) B ∈ representatives d a ↔
      trial d a k xs B ∧ (a = 0 → xs.head? ≠ some L) := by
  constructor
  · intro h
    obtain ⟨hf,hb,he,hd,hsep,_⟩ := mem_representatives.mp h
    obtain ⟨_,hk,hK,_,hp⟩ := Layout.mem_enumerate.mp hf
    obtain ⟨h0,h1,hx,hg,hr⟩ := (pattern_iff d a k xs).mp hp
    exact ⟨⟨hk,hK,h1,hx,hg,hr,mem_fiber.mpr ⟨hb,he,hd⟩,hsep⟩,h0⟩
  · rintro ⟨⟨hk,hK,h1,hx,hg,hr,hb,hsep⟩,h0⟩
    have hh := full_bound xs hg hr h0
    have hm : xs.length ≤ 3*d+2 := by
      unfold numX at hh hx
      split at hh <;> omega
    have hf : layout k xs ∈ Layout.enumerate d a :=
      Layout.mem_enumerate.mpr ⟨hm,hk,hK,rows_sub xs,(pattern_iff d a k xs).mpr
        ⟨h0,h1,hx,hg,hr⟩⟩
    have hs := HSum.marks_of_fiber ha hk (rows_sub xs) hb
    have hv := HSum.valid_of_reduced hf (HSum.mem_reduced.mpr ⟨hs,hsep⟩)
    obtain ⟨hsb,he,hd⟩ := mem_fiber.mp hb
    exact mem_representatives.mpr ⟨hf,hsb,he,hd,hsep,hv⟩

abbrev kept (d k : ℕ) := trial d 0 k

theorem stored_iff (d k : ℕ) (xs : List Tag) (B : Finset (ℕ × ℕ)) :
    Rep.mk (layout k xs) B ∈ representatives d 0 ↔
      kept d k xs B ∧ xs.head? ≠ some L := by
  simpa only [forall_const] using trial_iff d (by decide : 0 < 4) k xs B

theorem shape_cons (k : ℕ) (xs : List Tag) :
    Vertical.insertShape (layout k xs) 0 0 = layout k (L :: xs) :=
  insert_layout k [] xs (Nat.zero_le 1)

theorem prepend_eq (k : ℕ) (xs : List Tag) (B : Finset (ℕ × ℕ)) :
    prepend (Rep.mk (layout k xs) B) =
      Rep.mk (layout k (L :: xs)) (B.map (Vertical.cellEmb 0)) :=
  congrArg (fun F => Rep.mk F (B.map (Vertical.cellEmb 0))) (shape_cons k xs)

theorem kept_cons (d k : ℕ) (xs : List Tag) (C : Finset (ℕ × ℕ)) :
    kept d k (L :: xs) C ↔
      ∃ B, Rep.mk (layout k xs) B ∈ representatives d 0 ∧
        prepend (Rep.mk (layout k xs) B) = Rep.mk (layout k (L :: xs)) C := by
  have hf : fiber d 0 (layout k (L :: xs)) =
      (fiber d 0 (layout k xs)).image (Finset.map (Vertical.cellEmb 0)) := by
    rw [← shape_cons]
    exact Vertical.fiber_image (Nat.zero_le 1) (by simp [Layout.longRows]) (.inl ⟨rfl,rfl⟩) d
  have hs (B : Finset (ℕ × ℕ)) :
      (Rep.mk (layout k (L :: xs)) (B.map (Vertical.cellEmb 0))).separated 0 ↔
      (Rep.mk (layout k xs) B).separated 0 := by
    rw [← prepend_eq, Rep.separated, Rep.separated, prepend_marks]
    rfl
  simp only [kept, trial, Nat.zero_ne_one, IsEmpty.forall_iff, numX_cons, full, if_true, Nat.add_zero, good, Runs.reduced, hf,
    mem_image, stored_iff, prepend_eq, Rep.mk.injEq, true_and]
  constructor
  · rintro ⟨hk,hK,hx,⟨_,hg⟩,⟨h0,hr⟩,⟨B,hb,rfl⟩,hz⟩
    exact ⟨B,⟨⟨hk,hK,hx,hg,hr,hb,(hs B).mp hz⟩,h0 trivial⟩,rfl⟩
  · rintro ⟨B,⟨⟨hk,hK,hx,hg,hr,hb,hz⟩,h0⟩,rfl⟩
    exact ⟨hk,hK,hx,⟨by simp,hg⟩,⟨fun _ => h0,hr⟩,⟨B,hb,rfl⟩,(hs B).mpr hz⟩

/-- No assumed pairing: the union is exactly the direct trial set at a = 0. -/
theorem paper_zero_iff (d : ℕ) (R : Rep) :
    R ∈ paper d 0 ↔ ∃ k xs B, kept d k xs B ∧ Rep.mk (layout k xs) B = R := by
  have decomp (S : Rep) (hs : S ∈ representatives d 0) :
      ∃ k xs B, Rep.mk (layout k xs) B = S := by
    obtain ⟨_,_,_,hsub,hp⟩ := Layout.mem_enumerate.mp (mem_representatives.mp hs).1
    exact ⟨S.shape.k,tags S.shape,S.extra,by rw [layout_tags hsub hp.2.2.2.1]⟩
  rw [paper, if_pos rfl, mem_union, mem_image]
  constructor
  · rintro (hr | ⟨S,hs,rfl⟩)
    · obtain ⟨k,xs,B,rfl⟩ := decomp R hr
      exact ⟨k,xs,B,((stored_iff ..).mp hr).1,rfl⟩
    · obtain ⟨k,xs,B,rfl⟩ := decomp S hs
      exact ⟨k,L :: xs,B.map (Vertical.cellEmb 0),
        (kept_cons ..).mpr ⟨B,hs,prepend_eq ..⟩,(prepend_eq ..).symm⟩
  · rintro ⟨k,xs,B,h,rfl⟩
    by_cases h0 : xs.head? = some L
    · cases xs with
      | nil => contradiction
      | cons x xs =>
        have hx : x = L := Option.some.inj h0
        subst x
        obtain ⟨C,hc,he⟩ := (kept_cons ..).mp h
        exact .inr ⟨_,hc,he⟩
    · exact .inl ((stored_iff ..).mpr ⟨h,h0⟩)
theorem paper_iff (d : ℕ) {a : ℕ} (ha : a < 4) (R : Rep) :
    R ∈ paper d a ↔ ∃ k xs B, trial d a k xs B ∧ Rep.mk (layout k xs) B = R := by
  by_cases hz : a = 0
  · subst a
    exact paper_zero_iff d R
  rw [paper, if_neg hz]
  constructor
  · intro hr
    obtain ⟨_,_,_,hs,hp⟩ := Layout.mem_enumerate.mp (mem_representatives.mp hr).1
    have he : Rep.mk (layout R.shape.k (tags R.shape)) R.extra = R := by
      rw [layout_tags hs hp.2.2.2.1]
    exact ⟨_,_,_,((trial_iff d ha ..).mp (he.symm ▸ hr)).1,he⟩
  · rintro ⟨k,xs,B,h,rfl⟩
    exact (trial_iff d ha ..).mpr ⟨h,fun h0 => (hz h0).elim⟩
end Layouts

theorem weight_sum (d a q : ℕ) :
    (∑ R ∈ representatives d a, (R.key a).weight a q) =
      ∑ R ∈ paper d a, raw a q (R.key a) := by
  by_cases ha : a = 0
  · subst a
    rw [paper, if_pos rfl, sum_union (halves_disjoint d),
      sum_image prepend_injective.injOn, ← sum_add_distrib]
    exact sum_congr rfl fun R _ => by rw [prepend_key, split_weight, if_pos rfl]
  · simp only [paper, if_neg ha, split_weight, add_zero]

/-- Equation (2), before collecting identical keys. No asymptotic restriction. -/
theorem paper_exact (hn : 3 ≤ n) (d : ℕ) :
    count n d = ∑ R ∈ paper d (n%4), raw (n%4) (n/4) (R.key (n%4)) := by
  rw [← (complete d).matchesGraph n hn, exactValue, tableCount_generate, weight_sum]

/-- Collecting by a key multiplies the term by its actual number of arrays. -/
theorem paper_coefficients (hn : 3 ≤ n) (d : ℕ) :
    count n d =
      ∑ z ∈ aggregate (n%4) (paper d (n%4)), z.2 * raw (n%4) (n/4) z.1 := by
  simpa only [smul_eq_mul] using (paper_exact hn d).trans
    (sum_aggregate (n%4) (paper d (n%4)) (raw (n%4) (n/4))).symm

/-- The stored a = 0 table is exactly the requested subtotal, by key. -/
theorem subtotal (d : ℕ) :
    generate d 0 = aggregate 0 ((paper d 0).filter fun R => 0 ∉ R.shape.full) := by
  have h : ((paper d 0).filter fun R => 0 ∉ R.shape.full) = representatives d 0 := by
    ext R
    rw [mem_filter, paper, if_pos rfl, mem_union, mem_image]
    constructor
    · rintro ⟨hr | ⟨S,_,rfl⟩,hn⟩
      · exact hr
      · exact (hn (by rw [prepend_full]; exact mem_insert_self ..)).elim
    · exact fun hr => ⟨.inl hr,stored_no_lower hr⟩
  rw [h]
  rfl

/-- Formal individual substitution, which need not agree with raw at v = 0. -/
noncomputable def rawPoly (a : ℕ) (T : Term) : ℚ[X] :=
  posPoly (qPoly a - C (↑(T.r + if a = 0 then 1 else 0 : ℕ) : ℚ)) T.h *
    posPoly (T.spanPoly a) T.u

theorem split_poly (T : Term) :
    T.poly 0 = rawPoly 0 T + rawPoly 0 (addLower T) := by
  rw [Term.poly, paired_vertical, add_mul]
  rfl

/-- Cancellation in the sum of polynomials, before evaluating or extracting
any coefficients. The same threshold and prefix tests may therefore be used. -/
theorem paper_poly (d a : ℕ) :
    tailPoly (generate d) a = ∑ R ∈ paper d a, rawPoly a (R.key a) := by
  have hg : tailPoly (generate d) a =
      ∑ R ∈ representatives d a, (R.key a).poly a := by
    simpa only [tailPoly, generate, tablePoly, map_natCast, nsmul_eq_mul] using
      sum_aggregate a (representatives d a) (fun T => T.poly a)
  rw [hg]
  by_cases ha : a = 0
  · subst a
    rw [paper, if_pos rfl, sum_union (halves_disjoint d), sum_image prepend_injective.injOn,
      ← sum_add_distrib]
    exact sum_congr rfl fun R _ => by rw [prepend_key, split_poly]
  · simp only [paper, if_neg ha, Term.poly, Term.vertical, rawPoly, Nat.add_zero]

theorem paper_tail (hn : 4*d+4 ≤ n) :
    (∑ R ∈ paper d (n%4), rawPoly (n%4) (R.key (n%4))).eval (n : ℚ) =
      (∑ R ∈ paper d (n%4), raw (n%4) (n/4) (R.key (n%4)) : ℕ) := by
  rw [← paper_poly, main d n hn, ← paper_exact (by omega)]

/-- The two lists for one unpaired array form a Cartesian product. -/
def expansions (a q : ℕ) (T : Term) :=
  lists (v a q T) T.h ×ˢ lists (w a q T) T.u

theorem expansion_spec (a q : ℕ) (T : Term) (vlist wlist : List ℕ) :
    ((vlist,wlist) ∈ expansions a q T ↔
      (vlist.length = T.h ∧ (vlist.sum : ℤ) = v a q T ∧ ∀ x ∈ vlist, 0 < x) ∧
      (wlist.length = T.u ∧ (wlist.sum : ℤ) = w a q T ∧ ∀ x ∈ wlist, 0 < x)) ∧
    (expansions a q T).card = raw a q T := by
  rw [expansions, mem_product, card_product, (lists_spec _ _ vlist).1,
    (lists_spec _ _ wlist).1, (lists_spec _ _ vlist).2, (lists_spec _ _ wlist).2]
  exact ⟨Iff.rfl,rfl⟩

theorem P_empty (t : ℤ) : P t 0 = if t = 0 then 1 else 0 := by
  by_cases ht : t < 0
  · rw [P_neg ht, if_neg (ne_of_lt ht)]
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt ht)
  cases k <;> simp [P, posCount]
  omega

theorem no_gaps (a q : ℕ) (T : Term) (hu : T.u = 0) :
    raw a q T = if w a q T = 0 then P (v a q T) T.h else 0 := by
  rw [raw, hu, P_empty]
  split <;> simp

theorem no_runs (a q : ℕ) (T : Term) (hh : T.h = 0) :
    raw a q T = if v a q T = 0 then P (w a q T) T.u else 0 := by
  rw [raw, hh, P_empty]
  split <;> simp

/-- The trial with no ordinary pair in residue two contributes zero. -/
theorem only_diameters {q : ℕ} (hn : 3 ≤ 4*q+2) (p u : ℕ) :
    raw 2 q ⟨0,0,p,u⟩ = 0 := by
  rw [no_runs _ _ _ rfl, if_neg]
  simp only [v, if_neg (by decide : (2 : ℕ) ≠ 0)]
  omega

/-- The paired implementation uses the single length [0] at t = j = 0. -/
theorem empty_pair (b : ℕ) : pairedLists b b 0 = {[0]} := by
  ext l
  rw [mem_pairedLists, mem_singleton]
  cases l with
  | nil => simp
  | cons x xs => cases xs <;> simp

/-- At zero total, even one required positive run makes the pair impossible. -/
theorem impossible_pair (b j : ℕ) : pairedLists b b (j+1) = ∅ := by
  rw [← card_eq_zero, card_pairedLists, if_pos le_rfl, Nat.sub_self, Nat.choose_zero_succ]

/-- The folded array at n = 4, d = 0, with its lower row selected. -/
def four : Rep := ⟨LayoutRun.layout 2 [], {(0,0),(0,1),(0,2),(0,3)}⟩

theorem folded_four :
    four ∈ representatives 0 0 ∧ prepend four ∈ paper 0 0 ∧
    four.key 0 = ⟨0,0,0,1⟩ ∧ raw 0 1 (four.key 0) = 1 ∧
    raw 0 1 ((prepend four).key 0) = 0 := by
  have hf : four ∈ representatives 0 0 := by
    apply (stored_iff ..).mpr
    refine ⟨⟨by decide,by decide,by simp,by decide,by trivial,by trivial,?_,?_⟩,by simp⟩
    · rw [mem_fiber]
      exact ⟨by decide, of_decide_eq_true (inst := Rep.decidableEdges 0 _) rfl,
        by unfold Rep.deficits; decide⟩
    · intro i hi
      simp [LayoutRun.layout] at hi
  have hp : prepend four ∈ paper 0 0 := by
    rw [paper, if_pos rfl, mem_union]
    exact .inr (mem_image_of_mem _ hf)
  have hk : four.key 0 = ⟨0,0,0,1⟩ := by decide
  rw [prepend_key, hk]
  exact ⟨hf,hp,rfl,by decide,by decide⟩

/-- In residue one the extra odd-top edges can be empty without marking.
Here both ends of the top diagonal A₀ B₁ are absent. -/
def five : Rep := ⟨⟨1,2,{0}⟩, ∅⟩

theorem odd_top_test :
    five.edges 1 ∧ five.deficits 0 1 ∧ five.marks 1 = ∅ ∧
    (1,0) ∉ five.bits 1 ∧ (1,3) ∉ five.bits 1 ∧ five.ZeroCol 1 0 := by
  rw [Rep.zeroCol_iff]
  exact ⟨of_decide_eq_true (inst := Rep.decidableEdges 1 _) rfl,
    by unfold Rep.deficits; decide, by decide, by decide, by decide, by decide⟩

open RingWord in
theorem empty_edges {M : ℕ} [NeZero M] {b : Fin M → Bool} (h : No11 b) :
    ((encode b).z.length : ℤ) = (M : ℤ) - 2 * weight b := by
  have := vacancy_count h
  omega

open RingWord in
theorem triangle_control :
    let b : Fin 3 → Bool := fun x => decide (x.val < 2)
    ¬ No11 b ∧ (encode b).z.length = 0 ∧ (3 : ℤ) - 2 * weight b = -1 := by
  intro b
  exact ⟨fun h => Bool.noConfusion (h 0 (by decide) rfl), rfl, by decide⟩

end P66.Revision

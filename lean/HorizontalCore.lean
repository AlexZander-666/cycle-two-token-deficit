import Representative

/-! # Horizontal stretching of a rectangle (independent height and width) -/

namespace P66
open Finset
namespace Rep

variable {a i j t x : ℕ} {R : Rep}

/-- A stretchable column has no marks and is strictly before the seam. -/
def ZeroCol (a : ℕ) (R : Rep) (i : ℕ) : Prop :=
  i + 1 < R.shape.k ∧ ¬ R.marked a i

theorem zeroCol_iff : R.ZeroCol a i ↔ i + 1 < R.shape.k ∧ i ∉ R.marks a := by
  rw [ZeroCol, marks, mem_filter, mem_range]
  constructor
  · exact fun h ↦ ⟨h.1, fun hz ↦ h.2 hz.2⟩
  · exact fun h ↦ ⟨h.1, fun hz ↦ h.2 ⟨by omega, hz⟩⟩

/-- In an ordinary pair the two edges leaving a zero column both have one occupied end. -/
theorem ZeroCol.ordinary (hi : R.ZeroCol a i) (he : R.edges a)
    (ht : t < R.shape.m) (hx : x = i ∨ x = R.shape.k + i) :
    ((2 * t, x) ∈ R.bits a ↔ (2 * t + 1, x) ∉ R.bits a) ∧
    ((2 * t, x + 1) ∈ R.bits a ↔ (2 * t + 1, x) ∉ R.bits a) := by
  have hk := hi.1
  have hn : x + 1 < R.shape.width a := by unfold Layout.width; omega
  have hl : 2 * t < R.shape.longRows a - 1 := by unfold Layout.longRows; omega
  have hedge := he.1 (2 * t) (mem_range.mpr hl) x (mem_range.mpr (by omega))
  rw [Nat.mod_eq_of_lt hn] at hedge
  have hm : ¬ (((2 * t, x) ∉ R.bits a ∧ (2 * t + 1, x) ∉ R.bits a) ∨
      ((2 * t + 1, x) ∉ R.bits a ∧ (2 * t, x + 1) ∉ R.bits a)) := by
    intro hb
    exact hi.2 (.inl ⟨t, mem_range.mpr ht, x, by simpa using hx, hb⟩)
  exact ⟨⟨fun h h' ↦ (hedge h').1 h,
    fun h ↦ by_contra fun h' ↦ hm (.inl ⟨h', h⟩)⟩,
    ⟨fun h h' ↦ (hedge h').2 h,
    fun h ↦ by_contra fun h' ↦ hm (.inr ⟨h, h'⟩)⟩⟩

theorem ZeroCol.folded (hi : R.ZeroCol 0 i) (he : R.edges 0) :
    (2 * R.shape.m, i) ∈ R.bits 0 ∧ (2 * R.shape.m, R.shape.k + i) ∈ R.bits 0 ∧
    (2 * R.shape.m + 1, i) ∉ R.bits 0 := by
  have ha : (2 * R.shape.m, i) ∈ R.bits 0 :=
    by_contra fun h ↦ hi.2 (.inr (.inl ⟨rfl, .inl h⟩))
  have hb : (2 * R.shape.m, R.shape.k + i) ∈ R.bits 0 :=
    by_contra fun h ↦ hi.2 (.inr (.inl ⟨rfl, .inr h⟩))
  have hk := hi.1
  exact ⟨ha, hb, fun hd ↦
    (he.2.1 ⟨rfl, Nat.succ_pos _⟩ i (mem_range.mpr (by omega)) hd).1 ha⟩

theorem ZeroCol.diameter (hi : R.ZeroCol 2 i) : (2 * R.shape.m, i) ∈ R.bits 2 :=
  by_contra fun h ↦ hi.2 (.inr (.inr (.inl ⟨rfl, h⟩)))

/-- On the solitary odd top the edge from B(i+1) to A(i) is used in reverse. -/
theorem ZeroCol.odd (hi : R.ZeroCol 3 i) (he : R.edges 3) :
    ((2 * R.shape.m, R.shape.k + i) ∈ R.bits 3 ↔ (2 * R.shape.m, i) ∉ R.bits 3) ∧
    ((2 * R.shape.m, R.shape.k + i + 1) ∈ R.bits 3 ↔ (2 * R.shape.m, i) ∉ R.bits 3) := by
  have hk := hi.1
  have ht : ∀ y < 2 * R.shape.k + 1, (2 * R.shape.m, y) ∈ R.bits 3 →
      (2 * R.shape.m, (y + R.shape.k) % (2 * R.shape.k + 1)) ∉ R.bits 3 :=
    fun y hy ↦ he.2.2 rfl y (mem_range.mpr hy)
  have hA := ht i (by omega)
  rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm i] at hA
  have hB := ht (R.shape.k + i + 1) (by omega)
  rw [show R.shape.k + i + 1 + R.shape.k = i + (2 * R.shape.k + 1) by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hB
  have hm : (2 * R.shape.m, i) ∉ R.bits 3 →
      (2 * R.shape.m, R.shape.k + i) ∈ R.bits 3 ∧
      (2 * R.shape.m, R.shape.k + i + 1) ∈ R.bits 3 := by
    intro ha
    exact ⟨by_contra fun h ↦ hi.2 (.inr (.inr (.inr ⟨rfl, ha, .inl h⟩))),
      by_contra fun h ↦ hi.2 (.inr (.inr (.inr ⟨rfl, ha, .inr h⟩)))⟩
  exact ⟨⟨fun h h' ↦ hA h' h, fun h ↦ (hm h).1⟩, ⟨hB, fun h ↦ (hm h).2⟩⟩

/-- Equality of both bands on every long row and of the diameter entry when present. -/
def SameColumn (a : ℕ) (R : Rep) (i j : ℕ) : Prop :=
  (∀ r < R.shape.longRows a,
    ((r, i) ∈ R.bits a ↔ (r, j) ∈ R.bits a) ∧
    ((r, R.shape.k + i) ∈ R.bits a ↔ (r, R.shape.k + j) ∈ R.bits a)) ∧
  (a % 2 = 0 → ((R.shape.longRows a, i) ∈ R.bits a ↔
    (R.shape.longRows a, j) ∈ R.bits a))

theorem adjacent_zero_same (ha : a < 4) (he : R.edges a)
    (hi : R.ZeroCol a i) (hj : R.ZeroCol a (i + 1)) : R.SameColumn a i (i + 1) := by
  have ho (r x : ℕ) (hr : r < 2 * R.shape.m) (hx : x = i ∨ x = R.shape.k + i) :
      (r, x) ∈ R.bits a ↔ (r, x + 1) ∈ R.bits a := by
    have h := hi.ordinary he (t := r / 2) (by omega) hx
    have h' := hj.ordinary he (t := r / 2) (x := x + 1) (by omega) (by omega)
    rcases show r = 2 * (r / 2) ∨ r = 2 * (r / 2) + 1 by omega with heq | heq
    · rw [heq]
      exact h.1.trans h.2.symm
    · rw [heq]
      exact not_iff_not.mp (h.2.symm.trans h'.1)
  constructor
  · intro r hr
    by_cases ht : r < 2 * R.shape.m
    · rw [← Nat.add_assoc R.shape.k i 1]
      exact ⟨ho r i ht (.inl rfl), ho r _ ht (.inr rfl)⟩
    unfold Layout.longRows at hr
    obtain rfl : r = 2 * R.shape.m := by split at hr <;> omega
    rcases show a = 0 ∨ a = 3 by split at hr <;> omega with rfl | rfl
    · exact ⟨iff_of_true (hi.folded he).1 (hj.folded he).1,
        iff_of_true (hi.folded he).2.1 (hj.folded he).2.1⟩
    · have h := hi.odd he
      have h' := hj.odd he
      rw [← Nat.add_assoc R.shape.k i 1] at h' ⊢
      exact ⟨not_iff_not.mp (h.2.symm.trans h'.1), h.1.trans h.2.symm⟩
  · intro h
    rcases show a = 0 ∨ a = 2 by omega with rfl | rfl
    · exact iff_of_false (hi.folded he).2.2 (hj.folded he).2.2
    · exact iff_of_true hi.diameter hj.diameter

end Rep

namespace Horizontal

variable {k i x y j : ℕ} {S : Finset (ℕ × ℕ)}

/-- Project a widened row to its source. The two copied sites are i+1 and k+i+2. -/
def pull (k i x : ℕ) : ℕ :=
  if x ≤ i then x else if x ≤ k + i + 1 then x - 1 else x - 2

/-- Canonical image of an old position, taking the first occurrence on a doubled column. -/
def push (k i x : ℕ) : ℕ :=
  if x ≤ i then x else if x ≤ k + i then x + 1 else x + 2

abbrev site (k i x : ℕ) : Prop := x = i ∨ x = k + i

theorem pull_push (_hk : i + 1 < k) (x : ℕ) : pull k i (push k i x) = x := by
  unfold push pull
  split_ifs <;> omega

theorem pull_copy (hk : i + 1 < k) (hx : site k i x) : pull k i (push k i x + 1) = x := by
  unfold site at hx
  unfold push pull
  split_ifs <;> omega

theorem push_pull (hk : i + 1 < k) (x : ℕ) :
    push k i (pull k i x) = x ∨ (site k i (pull k i x) ∧ push k i (pull k i x) + 1 = x) := by
  unfold site push pull
  split_ifs <;> omega

def copies (k i : ℕ) (S : Finset (ℕ × ℕ)) := S.filter fun z ↦ site k i z.2

def expand (k i : ℕ) (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (S.image fun z ↦ (z.1, push k i z.2)) ∪
  ((copies k i S).image fun z ↦ (z.1, push k i z.2 + 1))

theorem mem_expand (hk : i + 1 < k) :
    (j, x) ∈ expand k i S ↔ (j, pull k i x) ∈ S := by
  rw [expand, mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨⟨r, y⟩, hy, he⟩ | ⟨⟨r, y⟩, hy, he⟩)
    · cases he
      rwa [pull_push hk]
    · cases he
      obtain ⟨hy, hs⟩ := mem_filter.mp hy
      rw [pull_copy hk hs]
      exact hy
  · intro h
    rcases push_pull hk x with hp | ⟨hs, hp⟩
    · exact .inl ⟨_, h, Prod.ext rfl hp⟩
    · exact .inr ⟨_, mem_filter.mpr ⟨h, hs⟩, Prod.ext rfl hp⟩

theorem card_expand (hk : i + 1 < k) (S : Finset (ℕ × ℕ)) :
    (expand k i S).card = S.card + (copies k i S).card := by
  have inj : Function.Injective (push k i) :=
    Function.LeftInverse.injective (g := pull k i) (pull_push hk)
  unfold expand
  rw [card_union_of_disjoint, card_image_of_injective, card_image_of_injective]
  · intro z z' h
    exact Prod.ext (Prod.mk.inj h).1 (inj (Nat.succ.inj (Prod.mk.inj h).2))
  · intro z z' h
    exact Prod.ext (Prod.mk.inj h).1 (inj (Prod.mk.inj h).2)
  · rw [disjoint_left]
    intro z hz hz'
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    obtain ⟨y, hy, he⟩ := mem_image.mp hz'
    have hp := (Prod.mk.inj he).2
    have heq := congrArg (pull k i) hp
    rw [pull_copy hk (mem_filter.mp hy).2, pull_push hk] at heq
    rw [heq] at hp
    omega

theorem pull_lt_width (hk : i + 1 < k) (b x : ℕ) :
    pull k i x < 2 * k + b ↔ x < 2 * (k + 1) + b := by
  unfold pull
  split_ifs <;> omega

theorem pull_lt_k (hk : i + 1 < k) (x : ℕ) : pull k i x < k ↔ x < k + 1 := by
  unfold pull
  split_ifs <;> omega

theorem pull_band (hk : i + 1 < k) (hx : x < k + 1) :
    pull k i (k + 1 + x) = k + pull k i x := by
  unfold pull
  split_ifs <;> omega


private theorem wrap {n : ℕ} (h : x < 2 * n) :
    x % n = if x < n then x else x - n := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem pull_next (hk : i + 1 < k) (b : ℕ) (hx : x < 2 * (k + 1) + b) :
    pull k i ((x + 1) % (2 * (k + 1) + b)) = pull k i x ∨
    pull k i ((x + 1) % (2 * (k + 1) + b)) = (pull k i x + 1) % (2 * k + b) := by
  have hp := (pull_lt_width hk b x).mpr hx
  rw [wrap (by omega), wrap (by omega)]
  unfold pull
  split_ifs <;> omega

theorem pull_next_band (hk : i + 1 < k) (hx : x < k + 1) :
    pull k i ((x + 1) % (k + 1)) = pull k i x ∨
    pull k i ((x + 1) % (k + 1)) = (pull k i x + 1) % k := by
  have hp := (pull_lt_k hk x).mpr hx
  rw [wrap (by omega), wrap (by omega)]
  unfold pull
  split_ifs <;> omega

theorem pull_odd (hk : i + 1 < k) (hx : x < 2 * (k + 1) + 1)
    (hy : y = (x + (k + 1)) % (2 * (k + 1) + 1)) :
    pull k i y = (pull k i x + k) % (2 * k + 1) ∨
    pull k i x = (pull k i y + k) % (2 * k + 1) := by
  have hy' : y < 2 * (k + 1) + 1 := hy.symm ▸ Nat.mod_lt _ (by omega)
  have hpx := (pull_lt_width hk 1 x).mpr hx
  have hpy := (pull_lt_width hk 1 y).mpr hy'
  rw [wrap (by omega)] at hy
  rw [wrap (by omega), wrap (by omega)]
  unfold pull
  split_ifs at * <;> omega

end Horizontal

namespace Rep
open Horizontal

variable {a d i j x : ℕ} {R : Rep}

/-- Duplicate a column simultaneously in both long-row bands and in the diameter. -/
def stretch (i : ℕ) (R : Rep) : Rep :=
  ⟨{ R.shape with k := R.shape.k + 1 }, expand R.shape.k i R.extra⟩

theorem mem_stretch (hi : i + 1 < R.shape.k) :
    (j, x) ∈ (R.stretch i).bits a ↔ (j, pull R.shape.k i x) ∈ R.bits a := by
  simp only [stretch, bits, mem_union, mem_expand hi, mem_product, mem_range, Layout.width,
    pull_lt_width hi]

theorem bits_stretch (hi : i + 1 < R.shape.k) :
    (R.stretch i).bits a = expand R.shape.k i (R.bits a) := by
  ext ⟨j, x⟩
  rw [mem_stretch hi, mem_expand hi]

theorem stretch_free (hi : i + 1 < R.shape.k) (hf : R.extra ⊆ R.shape.free a) :
    (R.stretch i).extra ⊆ (R.stretch i).shape.free a := by
  rintro ⟨j, x⟩ h
  have hm := hf ((mem_expand hi).mp h)
  rw [Layout.free, mem_filter]
  simp only [stretch, Layout.free, Layout.cells, mem_filter, mem_union, mem_product, mem_range,
    Layout.width, pull_lt_width hi, Layout.longRows, Layout.isX] at hm ⊢
  by_cases he : a % 2 = 0 <;>
    simp only [he, if_true, if_false, notMem_empty, mem_product, mem_range, pull_lt_k hi] at hm ⊢ <;> exact hm

/-- Each widened edge projects to an edge, possibly reversing an odd top edge. -/
theorem stretch_edges (hi : i + 1 < R.shape.k) (he : R.edges a) : (R.stretch i).edges a := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj x hx h
    have hx' : x < 2 * (R.shape.k + 1) + a % 2 := mem_range.mp hx
    have ho := he.1 j hj _ (mem_range.mpr ((pull_lt_width hi _ _).mpr hx'))
      ((mem_stretch hi).mp h)
    rw [mem_stretch hi, mem_stretch hi]
    refine ⟨ho.1, ?_⟩
    rcases pull_next hi (a % 2) hx' with hh | hh
    · exact hh.symm ▸ ho.1
    · exact hh.symm ▸ ho.2
  · intro hL x hx h
    have hx' : x < R.shape.k + 1 := mem_range.mp hx
    have ho := he.2.1 hL _ (mem_range.mpr ((pull_lt_k hi _).mpr hx')) ((mem_stretch hi).mp h)
    have hxx : (x + 1) % (R.shape.k + 1) < R.shape.k + 1 := Nat.mod_lt _ (by omega)
    simp only [mem_stretch hi]
    simp only [stretch, pull_band hi hx', pull_band hi hxx]
    refine ⟨ho.1, ho.2.1, ?_⟩
    rcases pull_next_band hi hx' with hh | hh
    · rw [hh]
      exact ⟨ho.1, ho.2.1⟩
    · rw [hh]
      exact ho.2.2
  · intro ha x hx h h'
    have hx' : x < 2 * (R.shape.k + 1) + a % 2 := mem_range.mp hx
    have hpx := (pull_lt_width hi (a % 2) _).mpr hx'
    let y := (x + (R.shape.k + 1)) % (2 * (R.shape.k + 1) + a % 2)
    have hy : y < 2 * (R.shape.k + 1) + a % 2 := Nat.mod_lt _ (by omega)
    have hpy := (pull_lt_width hi (a % 2) _).mpr hy
    have hb := (mem_stretch hi).mp h
    have hb' : (R.shape.longRows a - 1, pull R.shape.k i y) ∈ R.bits a :=
      (mem_stretch hi).mp h'
    have hodd := pull_odd hi (x := x) (y := y) (by omega) (by unfold y; rw [ha])
    rw [← ha] at hodd
    rcases hodd with hh | hh
    · rw [hh] at hb'
      exact he.2.2 ha _ (mem_range.mpr hpx) hb hb'
    · rw [hh] at hb
      exact he.2.2 ha _ (mem_range.mpr hpy) hb' hb

end Rep
end P66

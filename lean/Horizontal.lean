import HorizontalCore

/-! # Transporting marks and deficits under horizontal stretching -/

namespace P66
open Finset Horizontal

namespace Horizontal

/-- Move a non-seam mark forward by one exactly when it follows the doubled column. -/
def shift (i x : ℕ) : ℕ := if x ≤ i then x else x + 1

theorem shift_strict (i : ℕ) : StrictMono (shift i) := by
  intro x y h
  unfold shift
  split_ifs <;> omega

/-- The non-seam mark predicate separated into a present and a following column. -/
def markAt (a m k : ℕ) (B : Finset (ℕ × ℕ)) (x y : ℕ) : Prop :=
  (∃ t ∈ range m,
    (((2 * t, x) ∉ B ∧ (2 * t + 1, x) ∉ B) ∨
     ((2 * t + 1, x) ∉ B ∧ (2 * t, y) ∉ B)) ∨
    (((2 * t, k + x) ∉ B ∧ (2 * t + 1, k + x) ∉ B) ∨
     ((2 * t + 1, k + x) ∉ B ∧ (2 * t, k + y) ∉ B))) ∨
  (a = 0 ∧ ((2 * m, x) ∉ B ∨ (2 * m, k + x) ∉ B)) ∨
  (a = 2 ∧ (2 * m, x) ∉ B) ∨
  (a = 3 ∧ (2 * m, x) ∉ B ∧ ((2 * m, k + x) ∉ B ∨ (2 * m, k + y) ∉ B))

end Horizontal

namespace Rep
variable {a i x y : ℕ} {R : Rep}

theorem marked_iff :
    R.marked a x ↔ markAt a R.shape.m R.shape.k (R.bits a) x (x + 1) := by
  simp [marked, markAt, ← Nat.add_assoc]

theorem markAt_stretch (hi : i + 1 < R.shape.k) (hx : x < R.shape.k + 1)
    (hy : y < R.shape.k + 1) :
    markAt a R.shape.m (R.shape.k + 1) ((R.stretch i).bits a) x y ↔
      markAt a R.shape.m R.shape.k (R.bits a)
        (pull R.shape.k i x) (pull R.shape.k i y) := by
  simp only [markAt, mem_stretch hi, pull_band hi hx, pull_band hi hy]

theorem ZeroCol.no_loop (hi : R.ZeroCol a i) :
    ¬ markAt a R.shape.m R.shape.k (R.bits a) i i := by
  have h := mt marked_iff.mpr hi.2
  unfold markAt at h ⊢
  exact fun hb ↦ h (by
    rcases hb with ⟨t, ht, hor⟩ | hor | hor | ⟨ha, h1, h2⟩
    · left
      refine ⟨t, ht, ?_⟩
      rcases hor with (⟨h1, h2⟩ | ⟨h2, h1⟩) | (⟨h1, h2⟩ | ⟨h2, h1⟩)
      · exact .inl (.inl ⟨h1, h2⟩)
      · exact .inl (.inl ⟨h1, h2⟩)
      · exact .inr (.inl ⟨h1, h2⟩)
      · exact .inr (.inl ⟨h1, h2⟩)
    · exact .inr (.inl hor)
    · exact .inr (.inr (.inl hor))
    · exact .inr (.inr (.inr ⟨ha, h1, .inl (h2.elim id id)⟩)))

theorem marked_stretch (hi : R.ZeroCol a i) (hx : x < R.shape.k) :
    (R.stretch i).marked a x ↔ R.marked a (pull R.shape.k i x) := by
  have hk := hi.1
  rw [marked_iff, marked_iff]
  change markAt a R.shape.m (R.shape.k + 1) ((R.stretch i).bits a) x (x + 1) ↔ _
  rw [markAt_stretch hk (by omega) (by omega)]
  by_cases he : x = i
  · subst x
    have h1 : pull R.shape.k i i = i := if_pos le_rfl
    have h2 : pull R.shape.k i (i + 1) = i := by unfold pull; split_ifs <;> omega
    rw [h1, h2]
    exact iff_of_false hi.no_loop (mt marked_iff.mpr hi.2)
  · rw [show pull R.shape.k i (x + 1) = pull R.shape.k i x + 1 by
      unfold pull; split_ifs <;> omega]

theorem marks_stretch (hi : R.ZeroCol a i) :
    (R.stretch i).marks a = (R.marks a).image (shift i) := by
  have hk := hi.1
  ext x
  rw [marks, mem_filter, mem_range, mem_image]
  change x < R.shape.k + 1 - 1 ∧ _ ↔ _
  constructor
  · rintro ⟨hx, hm⟩
    have hy := (marked_stretch hi (x := x) (by omega)).mp hm
    have hne : pull R.shape.k i x ≠ i := fun h ↦ hi.2 (h ▸ hy)
    refine ⟨_, mem_filter.mpr ⟨mem_range.mpr ?_, hy⟩, ?_⟩
    · unfold pull at *
      split_ifs at * <;> omega
    · unfold shift
      unfold pull at *
      split_ifs at * <;> omega
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hyk, hm⟩ := mem_filter.mp hy
    rw [mem_range] at hyk
    have hx : shift i y < R.shape.k := by unfold shift; split_ifs <;> omega
    refine ⟨by omega, (marked_stretch hi hx).mpr ?_⟩
    rwa [show pull R.shape.k i (shift i y) = y by unfold shift pull; split_ifs <;> omega]

/-- The duplicate and the source are both non-seam zero columns. -/
theorem stretch_zero (hi : R.ZeroCol a i) :
    (R.stretch i).ZeroCol a i ∧ (R.stretch i).ZeroCol a (i + 1) := by
  have hk := hi.1
  have h1 : pull R.shape.k i i = i := if_pos le_rfl
  have h2 : pull R.shape.k i (i + 1) = i := by unfold pull; split_ifs <;> omega
  constructor
  · exact ⟨Nat.succ_lt_succ (by omega),
      mt (marked_stretch hi (by omega : i < R.shape.k)).mp (by rw [h1]; exact hi.2)⟩
  · exact ⟨Nat.succ_lt_succ hk, mt (marked_stretch hi hk).mp (by rw [h2]; exact hi.2)⟩

/-- Domain condition retained by a stretch, with no requirement of separation. -/
def InShape (a : ℕ) (R : Rep) : Prop :=
  R.shape.full ⊆ range (2 * R.shape.m) ∧ R.extra ⊆ R.shape.free a

theorem inShape_of_mem {d : ℕ} (h : R ∈ representatives d a) : R.InShape a := by
  obtain ⟨hf, hb, _⟩ := mem_representatives.mp h
  exact ⟨(Layout.mem_enumerate.mp hf).2.2.2.1, hb⟩

theorem InShape.stretch (h : R.InShape a) (hi : i + 1 < R.shape.k) :
    (R.stretch i).InShape a := ⟨h.1, stretch_free hi h.2⟩

theorem InShape.rows (h : R.InShape a) {j : ℕ} (hb : (j, x) ∈ R.bits a) :
    j < R.shape.longRows a ∨
    (a % 2 = 0 ∧ j = R.shape.longRows a ∧ x < R.shape.k) := by
  rcases mem_union.mp hb with hb | hb
  · have hc := (mem_filter.mp (h.2 hb)).1
    rcases mem_union.mp hc with hm | hm
    · exact .inl (mem_range.mp (mem_product.mp hm).1)
    · split at hm
      · exact .inr ⟨‹_›, mem_singleton.mp (mem_product.mp hm).1,
          mem_range.mp (mem_product.mp hm).2⟩
      · contradiction
  · have hj : j < 2 * R.shape.m := mem_range.mp (h.1 (mem_product.mp hb).1)
    left
    unfold Layout.longRows
    omega

/-- Count the bits copied in one ordinary pair by projecting them onto the two sites. -/
theorem copies_pair (hi : R.ZeroCol a i) (he : R.edges a) {t : ℕ} (ht : t < R.shape.m) :
    ((copies R.shape.k i (R.bits a)).filter fun z ↦ z.1 / 2 = t).card = 2 := by
  have hk := hi.1
  let s : Finset ℕ := {i, R.shape.k + i}
  have hs : s.card = 2 := card_pair (by omega)
  refine Eq.trans (b := s.card) ?_ hs
  apply card_bij (fun z _ ↦ z.2)
  · intro z hz
    exact (show z.2 ∈ s by simpa [s, site] using (mem_filter.mp (mem_filter.mp hz).1).2)
  · rintro ⟨r, x⟩ h ⟨r', x'⟩ h' (hxx : x = x')
    subst x'
    obtain ⟨h, hr⟩ := mem_filter.mp h
    obtain ⟨h', hr'⟩ := mem_filter.mp h'
    obtain ⟨hb, hx⟩ := mem_filter.mp h
    have hb' := (mem_filter.mp h').1
    have heq := (hi.ordinary he ht hx).1
    change r / 2 = t at hr
    change r' / 2 = t at hr'
    rcases show r = r' ∨ r = 2 * t ∧ r' = 2 * t + 1 ∨ r' = 2 * t ∧ r = 2 * t + 1 by
      omega with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h]
    · exact False.elim (heq.mp hb hb')
    · exact False.elim (heq.mp hb' hb)
  · intro x hx
    have hsite : site R.shape.k i x := by simpa [s, site] using hx
    by_cases h : (2 * t + 1, x) ∈ R.bits a
    · exact ⟨(2 * t + 1, x), mem_filter.mpr ⟨mem_filter.mpr ⟨h, hsite⟩,
        by change (2 * t + 1) / 2 = t; omega⟩, rfl⟩
    · exact ⟨(2 * t, x), mem_filter.mpr ⟨mem_filter.mpr
        ⟨(hi.ordinary he ht hsite).1.mpr h, hsite⟩,
        by change (2 * t) / 2 = t; omega⟩, rfl⟩

/-- At the last block the number of copied bits equals the increase in capacity. -/
def tailInc (a : ℕ) : ℕ := if a = 0 then 2 else if a = 1 then 0 else 1

theorem copies_tail (ha : a < 4) (hf : R.InShape a) (hi : R.ZeroCol a i) (he : R.edges a) :
    ((copies R.shape.k i (R.bits a)).filter fun z ↦ z.1 / 2 = R.shape.m).card = tailInc a := by
  have hk := hi.1
  have heq : ((copies R.shape.k i (R.bits a)).filter fun z ↦ z.1 / 2 = R.shape.m) =
      (if (2 * R.shape.m, i) ∈ R.bits a then {(2 * R.shape.m, i)} else ∅) ∪
      (if (2 * R.shape.m, R.shape.k + i) ∈ R.bits a then
        {(2 * R.shape.m, R.shape.k + i)} else ∅) := by
    ext ⟨r, x⟩
    simp only [copies, mem_filter, mem_union, site]
    constructor
    · rintro ⟨⟨hb, hx⟩, hr⟩
      have hrow := hf.rows hb
      unfold Layout.longRows at hrow
      have hr' : r = 2 * R.shape.m := by
        by_contra hne
        have h0 : a = 0 := by split at hrow <;> omega
        subst a
        have hx' : x = i := by simp only [true_or, if_true] at hrow; omega
        have hr'' : r = 2 * R.shape.m + 1 := by omega
        subst r x
        exact (hi.folded he).2.2 hb
      subst r
      rcases hx with rfl | rfl
      · left
        rw [if_pos hb]
        exact mem_singleton_self _
      · right
        rw [if_pos hb]
        exact mem_singleton_self _
    · rintro (h | h)
      · split at h
        · cases mem_singleton.mp h
          exact ⟨⟨‹_›, .inl rfl⟩, by omega⟩
        · contradiction
      · split at h
        · cases mem_singleton.mp h
          exact ⟨⟨‹_›, .inr rfl⟩, by omega⟩
        · contradiction
  rw [heq]
  rcases show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega with rfl | rfl | rfl | rfl
  · rw [if_pos (hi.folded he).1, if_pos (hi.folded he).2.1, singleton_union]
    exact card_pair (by intro h; have := (Prod.mk.inj h).2; omega)
  · have hn (x : ℕ) : (2 * R.shape.m, x) ∉ R.bits 1 := by
      intro h
      have := hf.rows h
      simp [Layout.longRows] at this
    simp [hn, tailInc]
  · have hn : (2 * R.shape.m, R.shape.k + i) ∉ R.bits 2 := by
      intro h
      have := hf.rows h
      simp [Layout.longRows] at this
    simp [hi.diameter, hn, tailInc]
  · rw [if_congr (hi.odd he).1 rfl rfl]
    by_cases h : (2 * R.shape.m, i) ∈ R.bits 3 <;> simp [h, tailInc]

theorem card_copies (ha : a < 4) (hf : R.InShape a) (hi : R.ZeroCol a i) (he : R.edges a) :
    (copies R.shape.k i (R.bits a)).card = R.shape.m * 2 + tailInc a := by
  have hg : ∀ z ∈ copies R.shape.k i (R.bits a), z.1 / 2 ∈ range (R.shape.m + 1) := by
    rintro ⟨r, x⟩ h
    have hr := hf.rows (mem_filter.mp h).1
    unfold Layout.longRows at hr
    apply mem_range.mpr
    change r / 2 < R.shape.m + 1
    split at hr <;> omega
  rw [card_eq_sum_ones, ← sum_fiberwise_of_maps_to (g := fun z ↦ z.1 / 2) hg,
    sum_range_succ]
  simp only [sum_const, smul_eq_mul, mul_one, copies_tail ha hf hi he]
  rw [sum_const_nat (m := 2) (fun j hj ↦ copies_pair hi he (mem_range.mp hj)), card_range]

theorem capacity_stretch (a i : ℕ) (R : Rep) :
    (R.stretch i).shape.capacity a = R.shape.capacity a + R.shape.m * 2 + tailInc a := by
  simp only [Layout.capacity, Layout.width, stretch, tailInc]
  split_ifs <;> ring

theorem card_bits_stretch (ha : a < 4) (hf : R.InShape a) (hi : R.ZeroCol a i)
    (he : R.edges a) : ((R.stretch i).bits a).card =
      (R.bits a).card + (R.shape.m * 2 + tailInc a) := by
  rw [bits_stretch hi.1, card_expand hi.1, card_copies ha hf hi he]

/-- Exactly two new occupied bits occur in each ordinary pair, even for a full pair. -/
theorem card_pair_stretch (hi : R.ZeroCol a i) (he : R.edges a) {t : ℕ} (ht : t < R.shape.m) :
    (((R.stretch i).bits a).filter fun z ↦ z.1 / 2 = t).card =
      ((R.bits a).filter fun z ↦ z.1 / 2 = t).card + 2 := by
  have heq : ((R.stretch i).bits a).filter (fun z ↦ z.1 / 2 = t) =
      expand R.shape.k i ((R.bits a).filter fun z ↦ z.1 / 2 = t) := by
    ext ⟨j, x⟩
    rw [mem_filter, mem_stretch hi.1, mem_expand hi.1, mem_filter]
  rw [heq, card_expand hi.1]
  congr 1
  refine Eq.trans ?_ (copies_pair hi he ht)
  apply congrArg Finset.card
  ext ⟨j, x⟩
  simp only [copies, mem_filter, and_right_comm]

/-- The deficit predicate is unchanged for any specified d, including before the tail. -/
theorem deficits_stretch_iff (ha : a < 4) (hf : R.InShape a) (hi : R.ZeroCol a i)
    (he : R.edges a) (d : ℕ) : (R.stretch i).deficits d a ↔ R.deficits d a := by
  unfold deficits
  rw [card_bits_stretch ha hf hi he, capacity_stretch]
  refine and_congr (by omega) ?_
  change (∀ t ∈ range R.shape.m, R.shape.isX t → _) ↔ _
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  apply forall_congr'
  intro _
  rw [card_pair_stretch hi he (mem_range.mp ht)]
  simp only [stretch, Layout.width]
  omega

/-- A stretched rectangle is an expanded object. Its raw u counts zero columns
before contraction, hence grows by one. Its other three indices are unchanged. -/
theorem key_stretch (hi : R.ZeroCol a i) :
    (R.stretch i).key a = { R.key a with u := (R.key a).u + 1 } := by
  have hk := hi.1
  have hle : (R.marks a).card ≤ R.shape.k - 1 := by
    unfold marks
    exact (card_le_card (filter_subset _ _)).trans (by rw [card_range])
  unfold key
  rw [marks_stretch hi, card_image_of_injective _ (shift_strict i).injective]
  simp only [stretch, Layout.numX, Term.mk.injEq]
  refine ⟨trivial, trivial, trivial, ?_⟩
  omega

end Rep
end P66

#print axioms P66.Rep.adjacent_zero_same
#print axioms P66.Rep.stretch_free
#print axioms P66.Rep.stretch_edges
#print axioms P66.Rep.stretch_zero
#print axioms P66.Rep.marks_stretch
#print axioms P66.Rep.deficits_stretch_iff
#print axioms P66.Rep.key_stretch

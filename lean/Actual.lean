import Arc
import Representative

/-! Identify the uncompressed rectangle with the labelled graph. -/
namespace P66
open Finset

def actualLayout (n : ℕ) : Layout :=
  ⟨n / 4 - (if n % 4 = 0 then 1 else 0), n / 2, ∅⟩

local instance actualDecidable (n d : ℕ) : DecidablePred (fun S : Finset (ℕ × ℕ) ↦
    (Rep.mk (actualLayout n) S).edges (n % 4) ∧ S.card + d = alpha n) :=
  fun S ↦ @instDecidableAnd _ _ (Rep.decidableEdges (n % 4) ⟨actualLayout n, S⟩) (by infer_instance)

def actual (n d : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  ((actualLayout n).cells (n % 4)).powerset.filter fun S ↦
    (Rep.mk (actualLayout n) S).edges (n % 4) ∧ S.card + d = alpha n

variable {n : ℕ}

theorem actual_width (n : ℕ) : (actualLayout n).width (n % 4) = n := by
  simp only [Layout.width, actualLayout]
  omega

theorem actual_longRows (hn : 3 ≤ n) : (actualLayout n).longRows (n % 4) = (n - 1) / 2 := by
  simp only [Layout.longRows, actualLayout]
  split_ifs <;> omega

theorem actual_capacity (hn : 3 ≤ n) : (actualLayout n).capacity (n % 4) = alpha n := by
  rw [Layout.capacity, actual_width, alpha]
  simp only [actualLayout]
  by_cases h : n % 4 < 2
  · have hq : n / 2 = 2 * (n / 4) := by omega
    have hm : n * (n / 2) = 2 * (n / 4 * n) := by rw [hq]; ring
    rw [hm]
    split_ifs <;> try simp only [Nat.sub_zero]
    · have e : (n / 4 - 1) * n + n = n / 4 * n := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, show n / 4 - 1 + 1 = n / 4 by omega]
      omega
    · omega
    · omega
  · have hq : n / 2 = 2 * (n / 4) + 1 := by omega
    have hm : n * (n / 2) = 2 * (n / 4 * n) + n := by rw [hq]; ring
    rw [hm]
    split_ifs <;> (try simp only [Nat.sub_zero]) <;> omega

theorem actual_bits (n : ℕ) (S : Finset (ℕ × ℕ)) :
    (Rep.mk (actualLayout n) S).bits (n % 4) = S := by simp [Rep.bits, actualLayout]

theorem actual_cell (hn : 3 ≤ n) (j x : ℕ) :
    (j, x) ∈ (actualLayout n).cells (n % 4) ↔
      j + 1 ≤ n / 2 ∧ x < n ∧ (2 * (j + 1) = n → x < j + 1) := by
  rw [Layout.cells, actual_width, actual_longRows hn]
  split <;> simp [actualLayout] <;> omega

def Arc.cell (a : Arc n) : ℕ × ℕ := (a.j - 1, a.x)

theorem Arc.cell_injective : Function.Injective (@Arc.cell n) := by
  intro a b h
  simp only [Arc.cell, Prod.mk.injEq] at h
  have := a.pos
  have := b.pos
  exact Arc.ext (by omega) h.2

def packed (s : Finset (Arc n)) := s.map ⟨Arc.cell, Arc.cell_injective⟩

theorem packed_injective : Function.Injective (@packed n) := Finset.map_injective _

theorem packed_card (s : Finset (Arc n)) : (packed s).card = s.card := card_map _

theorem mem_packed {s : Finset (Arc n)} {j x : ℕ} :
    (j, x) ∈ packed s ↔ ∃ a ∈ s, a.j = j + 1 ∧ a.x = x := by
  rw [packed, mem_map]
  constructor
  · rintro ⟨a, ha, he⟩
    change a.cell = (j, x) at he
    simp only [Arc.cell, Prod.mk.injEq] at he
    have := a.pos
    exact ⟨a, ha, by omega, he.2⟩
  · rintro ⟨a, ha, hj, hx⟩
    exact ⟨a, ha, show a.cell = (j, x) by simp [Arc.cell, hj, hx]⟩

theorem packed_subset (hn : 3 ≤ n) (s : Finset (Arc n)) :
    packed s ⊆ (actualLayout n).cells (n % 4) := by
  rintro ⟨j, x⟩ h
  obtain ⟨a, _, hj, rfl⟩ := mem_packed.mp h
  rw [actual_cell hn, ← hj]
  exact ⟨a.short, a.bound, a.fold⟩

theorem packed_exists (hn : 3 ≤ n) {S : Finset (ℕ × ℕ)}
    (h : S ⊆ (actualLayout n).cells (n % 4)) :
    ∃ s : Finset (Arc n), packed s = S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, map_empty _⟩
  | @insert z S _ ih =>
    obtain ⟨j, x⟩ := z
    obtain ⟨h, hS⟩ := insert_subset_iff.mp h
    obtain ⟨hj, hx, hf⟩ := (actual_cell hn _ _).mp h
    let a : Arc n := ⟨j + 1, x, Nat.succ_pos _, hj, hx, hf⟩
    obtain ⟨s, hs⟩ := ih hS
    refine ⟨insert a s, ?_⟩
    unfold packed at *
    rw [map_insert, hs]
    rfl

private def longClear (n : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ j < (n - 1) / 2 - 1, ∀ x < n, (j + 1, x) ∈ S →
    (j, x) ∉ S ∧ (j, (x + 1) % n) ∉ S

private def diamClear (n : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  let k := n / 2
  let L := (n - 1) / 2
  n % 2 = 0 ∧ 0 < L → ∀ i < k, (L, i) ∈ S →
    (L - 1, i) ∉ S ∧ (L - 1, k + i) ∉ S ∧
    (L - 1, (i + 1) % k) ∉ S ∧ (L - 1, k + (i + 1) % k) ∉ S

private def topClear (n : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  let L := (n - 1) / 2
  n % 2 = 1 → ∀ x < n, (L - 1, x) ∈ S → (L - 1, (x + n / 2) % n) ∉ S

private theorem checks (hn : 3 ≤ n) (S : Finset (ℕ × ℕ)) :
    (Rep.mk (actualLayout n) S).edges (n % 4) ↔
      longClear n S ∧ diamClear n S ∧ topClear n S := by
  simp only [Rep.edges, actual_bits, actual_width, actual_longRows hn, mem_range,
    show n % 4 % 2 = n % 2 by omega]
  rfl

private theorem clear_long (hn : 3 ≤ n) {s : Finset (Arc n)} (h : arcIndependent s) :
    longClear n (packed s) := by
  intro j hj x hx hm
  obtain ⟨b, hb, hbj, hbx⟩ := mem_packed.mp hm
  constructor
  · intro hl
    obtain ⟨a, ha, haj, hax⟩ := mem_packed.mp hl
    exact (h a ha b hb).1 ⟨by omega, .inl (hax.trans hbx.symm)⟩
  · intro hl
    obtain ⟨a, ha, haj, hax⟩ := mem_packed.mp hl
    apply (h a ha b hb).1
    refine ⟨by omega, .inr (.inl ?_)⟩
    rw [wrap_mod b.bound (by omega) a.bound, hbx, hax]

private theorem clear_diam (hn : 3 ≤ n) {s : Finset (Arc n)} (h : arcIndependent s) :
    diamClear n (packed s) := by
  rintro ⟨he, hL⟩ i hi hm
  obtain ⟨b, hb, hbj, hbx⟩ := mem_packed.mp hm
  have hbk : b.j = n / 2 := by omega
  have bad (x : ℕ) (hx : x % b.j = i ∨ x % b.j = (i + 1) % b.j) :
      ((n - 1) / 2 - 1, x) ∉ packed s := by
    intro ht
    obtain ⟨a, ha, haj, hax⟩ := mem_packed.mp ht
    have hstep : b.j = a.j + 1 := by omega
    have hAdj : delta a.pair b.pair ∈ edges n := by
      rw [diameter_cycle hn a b hstep (by omega), hax, hbx]
      rcases hx with hx0 | hy
      · exact .inl hx0
      · exact .inr ((wrap_mod (by omega) (by omega) (Nat.mod_lt _ b.pos)).mpr hy.symm)
    have := (arc_adj_ordered hn a b (by omega)).mp hAdj
    exact this.elim (h a ha b hb).1 (h a ha b hb).2
  have h₀ := Nat.mod_eq_of_lt hi
  have h₁ := Nat.mod_lt (i + 1) (by omega : 0 < n / 2)
  exact ⟨bad _ (.inl (by rw [hbk, h₀])),
    bad _ (.inl (by rw [hbk, Nat.add_mod_left, h₀])),
    bad _ (.inr (by rw [hbk, Nat.mod_eq_of_lt h₁])),
    bad _ (.inr (by rw [hbk, Nat.add_mod_left, Nat.mod_eq_of_lt h₁]))⟩

private theorem clear_top (hn : 3 ≤ n) {s : Finset (Arc n)} (h : arcIndependent s) :
    topClear n (packed s) := by
  intro ho x hx hm ht
  obtain ⟨a, ha, haj, hax⟩ := mem_packed.mp hm
  obtain ⟨b, hb, hbj, hbx⟩ := mem_packed.mp ht
  apply (h a ha b hb).2
  refine ⟨by omega, by omega, .inl ?_⟩
  rw [wrap_mod a.bound (by omega) b.bound, hax, hbx, show a.j = n / 2 by omega]

private theorem no_long_up (hn : 3 ≤ n) {s : Finset (Arc n)} (h : longClear n (packed s))
    {a b : Arc n} (ha : a ∈ s) (hb : b ∈ s) (ho : 2 * b.j < n) : ¬Up a b := by
  rintro ⟨hj, he⟩
  have := a.pos
  have hm := h (a.j - 1) (by omega) b.x b.bound (mem_packed.mpr ⟨b, hb, by omega, rfl⟩)
  rcases he with hx | hw | hd
  · exact hm.1 (mem_packed.mpr ⟨a, ha, by omega, hx⟩)
  · have hx := (wrap_mod b.bound (by omega) a.bound).mp hw
    exact hm.2 (mem_packed.mpr ⟨a, ha, by omega, hx.symm⟩)
  · have := hd.1
    omega

private theorem no_diam_up (hn : 3 ≤ n) {s : Finset (Arc n)} (h : diamClear n (packed s))
    {a b : Arc n} (ha : a ∈ s) (hb : b ∈ s) (he : 2 * b.j = n) : ¬Up a b := by
  intro hu
  have hj := hu.1
  have hbk : b.j = n / 2 := by omega
  have hbi := b.fold he
  have hpos := a.pos
  have hm := h ⟨by omega, by omega⟩ b.x (by omega) (mem_packed.mpr ⟨b, hb, by omega, rfl⟩)
  have hAdj := (arc_adj_ordered hn a b (by omega)).mpr (.inl hu)
  have hm' := (diameter_cycle hn a b hj he).mp hAdj
  rw [wrap_mod hbi (by omega) (Nat.mod_lt _ b.pos), hbk] at hm'
  have hax := a.bound
  have hx : a.x = a.x % (n / 2) ∨ a.x = n / 2 + a.x % (n / 2) := by
    by_cases hlt : a.x < n / 2
    · exact .inl (Nat.mod_eq_of_lt hlt).symm
    rw [Nat.mod_eq_sub_mod (by omega : a.x ≥ n / 2),
      Nat.mod_eq_of_lt (by omega : a.x - n / 2 < n / 2)]
    omega
  have hy : a.j = (n - 1) / 2 - 1 + 1 := by omega
  rcases hm' with hi | hi <;> rcases hx with hx | hx
  · exact hm.1 (mem_packed.mpr ⟨a, ha, hy, hx.trans hi⟩)
  · exact hm.2.1 (mem_packed.mpr ⟨a, ha, hy, by rw [hi] at hx; exact hx⟩)
  · exact hm.2.2.1 (mem_packed.mpr ⟨a, ha, hy, hx.trans hi.symm⟩)
  · exact hm.2.2.2 (mem_packed.mpr ⟨a, ha, hy, by rw [← hi] at hx; exact hx⟩)

private theorem no_top (hn : 3 ≤ n) {s : Finset (Arc n)} (h : topClear n (packed s))
    {a b : Arc n} (ha : a ∈ s) (hb : b ∈ s) : ¬OddTop a b := by
  rintro ⟨hj, ho, he⟩
  have bad {u v : Arc n} (hu : u ∈ s) (hv : v ∈ s) (huj : u.j = n / 2)
      (hvj : v.j = n / 2) (hw : Wrap n u.x u.j v.x) : False := by
    have hx := (wrap_mod u.bound (by omega) v.bound).mp hw
    rw [huj] at hx
    exact h (by omega) u.x u.bound (mem_packed.mpr ⟨u, hu, by omega, rfl⟩)
      (mem_packed.mpr ⟨v, hv, by omega, hx.symm⟩)
  rcases he with hw | hw
  · exact bad ha hb (by omega) (by omega) hw
  · exact bad hb ha (by omega) (by omega) hw

/-- The three rectangle checks are jointly necessary and sufficient. -/
theorem actual_edges (hn : 3 ≤ n) (s : Finset (Arc n)) :
    (Rep.mk (actualLayout n) (packed s)).edges (n % 4) ↔ arcIndependent s := by
  rw [checks hn]
  constructor
  · rintro ⟨hl, hd, ht⟩ a ha b hb
    refine ⟨?_, no_top hn ht ha hb⟩
    have := b.short
    by_cases he : 2 * b.j = n
    · exact no_diam_up hn hd ha hb he
    · exact no_long_up hn hl ha hb (by omega)
  · intro h
    exact ⟨clear_long hn h, clear_diam hn h, clear_top hn h⟩

theorem packed_mem_actual (hn : 3 ≤ n) (d : ℕ) (s : Finset (Arc n)) :
    packed s ∈ actual n d ↔ arcIndependent s ∧ s.card + d = alpha n := by
  rw [actual, mem_filter, mem_powerset, and_iff_right (packed_subset hn s),
    actual_edges hn, packed_card]

noncomputable def actualEquiv (hn : 3 ≤ n) (d : ℕ) :
    {s : Finset (Arc n) // arcIndependent s ∧ s.card + d = alpha n} ≃
      {S // S ∈ actual n d} :=
  Equiv.ofBijective
    (fun s ↦ ⟨packed s.val, (packed_mem_actual hn d _).mpr s.property⟩) ⟨
      fun _ _ h ↦ Subtype.ext (packed_injective (congrArg Subtype.val h)), by
      rintro ⟨S, hS⟩
      have hsub := mem_powerset.mp (mem_filter.mp hS).1
      obtain ⟨s, rfl⟩ := packed_exists hn hsub
      exact ⟨⟨s, (packed_mem_actual hn d _).mp hS⟩, rfl⟩⟩

/-- No quotienting or multiplicities: the actual rectangle counts the labelled family. -/
theorem actual_count (hn : 3 ≤ n) (d : ℕ) : (actual n d).card = count n d := by
  let f := (actualEquiv hn d).symm.trans (arcFamilyEquiv hn d)
  exact card_bij' (fun S hS ↦ (f ⟨S, hS⟩).val) (fun t ht ↦ (f.symm ⟨t, ht⟩).val)
    (fun S hS ↦ (f ⟨S, hS⟩).property) (fun t ht ↦ (f.symm ⟨t, ht⟩).property)
    (fun S hS ↦ congrArg Subtype.val (f.symm_apply_apply ⟨S, hS⟩))
    (fun t ht ↦ congrArg Subtype.val (f.apply_symm_apply ⟨t, ht⟩))

end P66

#print axioms P66.actual_capacity
#print axioms P66.actual_edges
#print axioms P66.actualEquiv
#print axioms P66.actual_count

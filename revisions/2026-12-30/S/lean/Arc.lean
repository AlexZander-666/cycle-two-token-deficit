import Original

/-! Short arcs in the labelled two-token graph. -/

namespace P66

/-- Canonical start of a shortest arc. Diameters start at the smaller label. -/
@[ext] structure Arc (n : ℕ) where
  j : ℕ
  x : ℕ
  pos : 0 < j
  short : j ≤ n / 2
  bound : x < n
  fold : 2 * j = n → x < j

variable {n : ℕ}

/-- Graph of cyclic addition when the summands are in range. -/
def Wrap (n x j y : ℕ) : Prop := x + j = y ∨ x + j = y + n

theorem wrap_mod {x j y : ℕ} (hx : x < n) (hj : j < n) (hy : y < n) :
    Wrap n x j y ↔ (x + j) % n = y := by
  unfold Wrap
  by_cases h : x + j < n
  · rw [Nat.mod_eq_of_lt h]
    omega
  rw [Nat.mod_eq_sub_mod (by omega : x + j ≥ n),
    Nat.mod_eq_of_lt (by omega : x + j - n < n)]
  omega

/-- End label of the directed short arc. -/
def Arc.last (a : Arc n) : ℕ := (a.x + a.j) % n

theorem Arc.lt (a : Arc n) : a.last < n :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt a.bound)

theorem Arc.wrap (a : Arc n) : Wrap n a.x a.j a.last :=
  (wrap_mod a.bound (by have := a.short; have := a.bound; omega) a.lt).mpr rfl

theorem Arc.ne (a : Arc n) : a.x ≠ a.last := by
  have h := a.wrap
  unfold Wrap at h
  have := a.short
  have := a.pos
  omega

/-- The unordered pair as it occurs in the original definition. -/
def Arc.pair (a : Arc n) : Finset ℕ := {a.x, a.last}

theorem Arc.mem (a : Arc n) : a.pair ∈ vertices n := by
  rw [vertices, Finset.mem_powersetCard]
  exact ⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr a.bound,
    Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr a.lt)⟩, Finset.card_pair a.ne⟩

private theorem pair_cases {a b c d : ℕ} (hab : a ≠ b)
    (he : ({a, b} : Finset ℕ) = {c, d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ ({c, d} : Finset ℕ) := he ▸ Finset.mem_insert_self _ _
  have hb : b ∈ ({c, d} : Finset ℕ) := he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  omega

theorem Arc.pair_injective : Function.Injective (@Arc.pair n) := by
  intro a b h
  have ha := a.wrap
  have hb := b.wrap
  unfold Wrap at ha hb
  have := a.short
  have := b.short
  have := a.pos
  have := b.pos
  rcases pair_cases a.ne h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Arc.ext (by omega) hx
  · have := a.fold (by omega)
    have := b.fold (by omega)
    omega

private theorem pair_exists {x y : ℕ} (hxy : x < y) (hy : y < n) :
    ∃ a : Arc n, a.pair = {x, y} := by
  by_cases h : y - x ≤ n / 2
  · let a : Arc n := ⟨y - x, x, by omega, h, by omega, by omega⟩
    have he : a.last = y := (wrap_mod a.bound (by dsimp [a]; omega) hy).mp
      (Or.inl (by dsimp [a]; omega))
    exact ⟨a, by rw [Arc.pair, he]⟩
  · let a : Arc n := ⟨n - (y - x), y, by omega, by omega, hy, by omega⟩
    have he : a.last = x := (wrap_mod a.bound (by dsimp [a]; omega) (hxy.trans hy)).mp
      (Or.inr (by dsimp [a]; omega))
    exact ⟨a, by rw [Arc.pair, he]; exact Finset.pair_comm _ _⟩

theorem mem_vertices_iff_arc {s : Finset ℕ} :
    s ∈ vertices n ↔ ∃! a : Arc n, a.pair = s := by
  constructor
  · intro h
    obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp h
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_range] at hs
    have hex : ∃ a : Arc n, a.pair = {x, y} := by
      rcases lt_or_gt_of_ne hxy with hl | hg
      · exact pair_exists hl hs.2
      · rw [Finset.pair_comm]
        exact pair_exists hg hs.1
    obtain ⟨a, ha⟩ := hex
    exact ⟨a, ha, fun b hb ↦ Arc.pair_injective (hb.trans ha.symm)⟩
  · rintro ⟨a, rfl, _⟩
    exact a.mem

/-- Canonical short arcs give exactly the original vertices with their labels. -/
noncomputable def arcEquiv (n : ℕ) : Arc n ≃ {s // s ∈ vertices n} :=
  Equiv.ofBijective (fun a ↦ ⟨a.pair, a.mem⟩) ⟨
    fun _ _ h ↦ Arc.pair_injective (congrArg Subtype.val h), by
    rintro ⟨s, hs⟩
    obtain ⟨a, ha, _⟩ := mem_vertices_iff_arc.mp hs
    exact ⟨a, Subtype.ext ha⟩⟩

/-- A single step in the undirected labelled cycle. -/
def CycleStep (n x y : ℕ) : Prop := Wrap n x 1 y ∨ Wrap n y 1 x

theorem pair_mem_edges {x y : ℕ} (hn : 3 ≤ n) (hx : x < n) (hy : y < n) :
    ({x, y} : Finset ℕ) ∈ edges n ↔ CycleStep n x y := by
  rw [edges, Finset.mem_image, CycleStep, wrap_mod hx (by omega) hy, wrap_mod hy (by omega) hx]
  constructor
  · rintro ⟨i, hi, h⟩
    have hi' := Finset.mem_range.mp hi
    have hne : i ≠ (i + 1) % n := by
      intro he
      have := (wrap_mod hi' (by omega) hi').mpr he.symm
      unfold Wrap at this
      omega
    rcases pair_cases hne h with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
    · exact .inl h1
    · exact .inr h1
  · rintro (h | h)
    · exact ⟨x, Finset.mem_range.mpr hx, by rw [h]⟩
    · exact ⟨y, Finset.mem_range.mpr hy, by rw [h, Finset.pair_comm]⟩

private theorem shared_pair {a b d : ℕ} (hn : 3 ≤ n) (hab : a ≠ b) (had : a ≠ d)
    (hb : b < n) (hd : d < n) :
    delta {a, b} {a, d} ∈ edges n ↔ CycleStep n b d := by
  by_cases h : b = d
  · subst d
    have he : delta {a, b} {a, b} = ∅ := by simp [delta]
    rw [he]
    have h0 : ∅ ∉ edges n := by
      intro h'
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h'
      exact Finset.insert_ne_empty _ _ hi
    have h1 : ¬CycleStep n b b := by unfold CycleStep Wrap; omega
    exact iff_of_false h0 h1
  have he : delta {a, b} {a, d} = {b, d} := by
    ext t
    by_cases ht : t = a
    · subst t; simp [delta, hab, had]
    by_cases hu : t = b
    · subst t; simp [delta, ht, h]
    simp [delta, ht, hu]
  rw [he, pair_mem_edges hn hb hd]

theorem arc_one_move (hn : 3 ≤ n) (a b : Arc n) :
    delta a.pair b.pair ∈ edges n ↔
      (a.x = b.x ∧ CycleStep n a.last b.last) ∨
      (a.last = b.last ∧ CycleStep n a.x b.x) ∨
      (a.x = b.last ∧ CycleStep n a.last b.x) ∨
      (a.last = b.x ∧ CycleStep n a.x b.last) := by
  have ha := a.ne
  have hb := b.ne
  have h1 (h : a.x = b.x) :
      delta a.pair b.pair ∈ edges n ↔ CycleStep n a.last b.last := by
    rw [Arc.pair, Arc.pair, h]
    exact shared_pair hn (h ▸ ha) hb a.lt b.lt
  have h2 (h : a.last = b.last) :
      delta a.pair b.pair ∈ edges n ↔ CycleStep n a.x b.x := by
    rw [Arc.pair, Arc.pair, Finset.pair_comm a.x, Finset.pair_comm b.x, h]
    exact shared_pair hn (h ▸ ha.symm) hb.symm a.bound b.bound
  have h3 (h : a.x = b.last) :
      delta a.pair b.pair ∈ edges n ↔ CycleStep n a.last b.x := by
    rw [Arc.pair, Arc.pair, Finset.pair_comm b.x, h]
    exact shared_pair hn (h ▸ ha) hb.symm a.lt b.bound
  have h4 (h : a.last = b.x) :
      delta a.pair b.pair ∈ edges n ↔ CycleStep n a.x b.last := by
    rw [Arc.pair, Arc.pair, Finset.pair_comm a.x, h]
    exact shared_pair hn (h ▸ ha.symm) hb a.bound b.lt
  constructor
  · intro h
    by_cases hx : a.x = b.x
    · exact .inl ⟨hx, (h1 hx).mp h⟩
    by_cases hy : a.last = b.last
    · exact .inr (.inl ⟨hy, (h2 hy).mp h⟩)
    by_cases hz : a.x = b.last
    · exact .inr (.inr (.inl ⟨hz, (h3 hz).mp h⟩))
    by_cases ht : a.last = b.x
    · exact .inr (.inr (.inr ⟨ht, (h4 ht).mp h⟩))
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    have hs : ∀ t ∈ delta a.pair b.pair, t = i ∨ t = (i + 1) % n := by
      rw [← hi]
      simp
    have hax := hs a.x (by simp [delta, Arc.pair, hx, hz])
    have hay := hs a.last (by simp [delta, Arc.pair, ht, hy])
    have hbx := hs b.x (by simp [delta, Arc.pair, Ne.symm hx, Ne.symm ht])
    rcases hax with hax | hax <;> rcases hay with hay | hay <;> rcases hbx with hbx | hbx
    all_goals first
      | exact (ha (hax.trans hay.symm)).elim
      | exact (hx (hax.trans hbx.symm)).elim
      | exact (ht (hay.trans hbx.symm)).elim
  · rintro (⟨h, hh⟩ | ⟨h, hh⟩ | ⟨h, hh⟩ | ⟨h, hh⟩)
    · exact (h1 h).mpr hh
    · exact (h2 h).mpr hh
    · exact (h3 h).mpr hh
    · exact (h4 h).mpr hh

private theorem common_start (hn : 3 ≤ n) (a b : Arc n) (hle : a.j ≤ b.j)
    (he : a.x = b.x) :
    CycleStep n a.last b.last ↔ b.j = a.j + 1 := by
  have wa := a.wrap
  have wb := b.wrap
  have := a.pos
  have := b.short
  have := a.lt
  have := b.lt
  unfold CycleStep Wrap
  unfold Wrap at wa wb
  omega

private theorem common_end (hn : 3 ≤ n) (a b : Arc n) (hle : a.j ≤ b.j) :
    a.last = b.last ∧ CycleStep n a.x b.x ↔
      b.j = a.j + 1 ∧ Wrap n b.x 1 a.x := by
  have wa := a.wrap
  have wb := b.wrap
  have := a.pos
  have := b.short
  have := a.lt
  have := b.lt
  have := a.bound
  have := b.bound
  unfold CycleStep Wrap
  unfold Wrap at wa wb
  omega

private theorem common_flip (a b : Arc n) :
    a.x = b.last ∧ CycleStep n a.last b.x ↔
      a.j + b.j + 1 = n ∧ Wrap n b.x b.j a.x := by
  have wa := a.wrap
  have wb := b.wrap
  have := a.pos
  have := b.pos
  have := a.short
  have := b.short
  have := a.lt
  have := b.lt
  have := a.bound
  have := b.bound
  unfold CycleStep Wrap
  unfold Wrap at wa wb
  omega

/-- Moving up one layer. The last two starts occur only at a diameter. -/
def Up (a b : Arc n) : Prop :=
  b.j = a.j + 1 ∧
    (a.x = b.x ∨ Wrap n b.x 1 a.x ∨
      (2 * b.j = n ∧ (a.x = b.x + b.j ∨ Wrap n (b.x + b.j) 1 a.x)))

/-- The extra edges at the top of an odd cycle. -/
def OddTop (a b : Arc n) : Prop :=
  a.j = b.j ∧ 2 * a.j + 1 = n ∧
    (Wrap n a.x a.j b.x ∨ Wrap n b.x b.j a.x)

private theorem flip_layer (a b : Arc n) (hle : a.j ≤ b.j) :
    a.j + b.j + 1 = n ∧ (Wrap n b.x b.j a.x ∨ Wrap n a.x a.j b.x) ↔
      (b.j = a.j + 1 ∧ 2 * b.j = n ∧
        (a.x = b.x + b.j ∨ Wrap n (b.x + b.j) 1 a.x)) ∨ OddTop a b := by
  by_cases he : 2 * b.j = n
  · have := b.fold he
    have := a.bound
    unfold OddTop Wrap
    omega
  · have := b.short
    unfold OddTop
    have hd : a.j + b.j + 1 = n ↔ a.j = b.j ∧ 2 * a.j + 1 = n := by omega
    rw [hd]
    tauto

theorem arc_adj_ordered (hn : 3 ≤ n) (a b : Arc n) (hle : a.j ≤ b.j) :
    delta a.pair b.pair ∈ edges n ↔ Up a b ∨ OddTop a b := by
  have h4 : a.last = b.x ∧ CycleStep n a.x b.last ↔
      a.j + b.j + 1 = n ∧ Wrap n a.x a.j b.x := by
    rw [Nat.add_comm a.j b.j, ← common_flip b a, eq_comm, CycleStep, CycleStep]
    tauto
  rw [arc_one_move hn, and_congr_right (common_start hn a b hle), common_end hn a b hle,
    common_flip a b, h4, ← and_or_left, flip_layer a b hle, Up]
  tauto

theorem arc_adj (hn : 3 ≤ n) (a b : Arc n) :
    delta a.pair b.pair ∈ edges n ↔ Up a b ∨ Up b a ∨ OddTop a b := by
  rcases le_total a.j b.j with h | h
  · have hh : ¬Up b a := fun e ↦ by have := e.1; omega
    rw [arc_adj_ordered hn a b h, or_iff_right hh]
  · have hh : ¬Up a b := fun e ↦ by have := e.1; omega
    have hs : delta a.pair b.pair = delta b.pair a.pair := Finset.union_comm _ _
    rw [hs, arc_adj_ordered hn b a h, or_iff_right hh]
    apply or_congr_right
    unfold OddTop
    constructor
    · rintro ⟨he, hj, hw⟩
      exact ⟨he.symm, he ▸ hj, hw.symm⟩
    · rintro ⟨he, hj, hw⟩
      exact ⟨he.symm, he ▸ hj, hw.symm⟩

/-- Every ordinary row has length n, while a diameter row has length n/2. -/
def rowWidth (n j : ℕ) : ℕ := if 2 * j = n then j else n

/-- Direct access to each labelled vertex of a layer. -/
def rowArc {j : ℕ} (hp : 0 < j) (hj : j ≤ n / 2) (x : Fin (rowWidth n j)) : Arc n :=
  ⟨j, x.val, hp, hj, by
    have h := x.isLt
    unfold rowWidth at h
    split at h <;> omega, by
    intro he
    have h := x.isLt
    simpa [rowWidth, he] using h⟩

theorem Arc.width (a : Arc n) : a.x < rowWidth n a.j := by
  unfold rowWidth
  split
  · exact a.fold ‹_›
  · exact a.bound

def rowEquiv {j : ℕ} (hp : 0 < j) (hj : j ≤ n / 2) :
    Fin (rowWidth n j) ≃ {a : Arc n // a.j = j} where
  toFun x := ⟨rowArc hp hj x, rfl⟩
  invFun a := ⟨a.val.x, by have hw := a.val.width; rw [a.property] at hw; exact hw⟩
  left_inv _ := rfl
  right_inv a := Subtype.ext (Arc.ext a.property.symm rfl)

theorem adjacent_layers (hn : 3 ≤ n) (a b : Arc n) (hj : b.j = a.j + 1) :
    delta a.pair b.pair ∈ edges n ↔
      a.x = b.x ∨ Wrap n b.x 1 a.x ∨
        (2 * b.j = n ∧ (a.x = b.x + b.j ∨ Wrap n (b.x + b.j) 1 a.x)) := by
  have hh : ¬OddTop a b := fun e ↦ by have := e.1; omega
  rw [arc_adj_ordered hn a b (by omega), or_iff_left hh, Up, and_iff_right hj]

/-- The bipartite edges between two ordinary rows are those of the interlaced 2n-cycle. -/
theorem ordinary_cycle (hn : 3 ≤ n) (a b : Arc n) (hj : b.j = a.j + 1)
    (ho : 2 * b.j < n) :
    delta a.pair b.pair ∈ edges n ↔ CycleStep (2 * n) (2 * a.x) (2 * b.x + 1) := by
  rw [adjacent_layers hn a b hj]
  have := a.bound
  have := b.bound
  unfold CycleStep Wrap
  omega

/-- Folding the lower labels modulo k preserves both forward and seam edges. -/
theorem diameter_cycle (hn : 3 ≤ n) (a b : Arc n) (hj : b.j = a.j + 1)
    (he : 2 * b.j = n) :
    delta a.pair b.pair ∈ edges n ↔
      a.x % b.j = b.x ∨ Wrap b.j b.x 1 (a.x % b.j) := by
  rw [adjacent_layers hn a b hj, and_iff_right he]
  have := a.bound
  have := b.fold he
  unfold Wrap
  by_cases h : a.x < b.j
  · rw [Nat.mod_eq_of_lt h]
    omega
  rw [Nat.mod_eq_sub_mod (by omega : a.x ≥ b.j),
    Nat.mod_eq_of_lt (by omega : a.x - b.j < b.j)]
  omega

/-- No other equal-layer edges occur. -/
theorem within_layer (hn : 3 ≤ n) (a b : Arc n) (hj : a.j = b.j) :
    delta a.pair b.pair ∈ edges n ↔
      2 * a.j + 1 = n ∧ (Wrap n a.x a.j b.x ∨ Wrap n b.x b.j a.x) := by
  have hu : ¬Up a b := fun e ↦ by have := e.1; omega
  rw [arc_adj_ordered hn a b hj.le, or_iff_right hu, OddTop, and_iff_right hj]

/-- Label reached after t steps of size n/2 on an odd cycle. -/
def oddLabel (t : Fin n) : Fin n :=
  ⟨if t.val = 0 then 0 else if t.val % 2 = 0 then n - t.val / 2 else n / 2 - t.val / 2,
    by have := t.isLt; split_ifs <;> omega⟩

/-- Time coordinate of a physical label, written without variable products. -/
def oddTime (x : Fin n) : Fin n :=
  ⟨if x.val = 0 then 0 else if x.val ≤ n / 2 then n - 2 * x.val else 2 * n - 2 * x.val,
    by have := x.isLt; split_ifs <;> omega⟩

/-- Time t on the odd upper ring represents the unique label x with t + 2*x = 0 mod n. -/
theorem oddLabel_iff (ho : 2 * (n / 2) + 1 = n) (t x : Fin n) :
    oddLabel t = x ↔
      t.val + 2 * x.val = 0 ∨ t.val + 2 * x.val = n ∨ t.val + 2 * x.val = 2 * n := by
  rw [Fin.ext_iff]
  simp only [oddLabel]
  split_ifs <;> omega

theorem oddTime_iff (ho : 2 * (n / 2) + 1 = n) (t x : Fin n) :
    oddTime x = t ↔
      t.val + 2 * x.val = 0 ∨ t.val + 2 * x.val = n ∨ t.val + 2 * x.val = 2 * n := by
  rw [Fin.ext_iff]
  simp only [oddTime]
  split_ifs <;> omega

/-- The physical and step coordinates are mutually inverse. -/
def oddOrder (ho : 2 * (n / 2) + 1 = n) : Fin n ≃ Fin n where
  toFun := oddLabel
  invFun := oddTime
  left_inv _ := (oddTime_iff ho _ _).mpr ((oddLabel_iff ho _ _).mp rfl)
  right_inv _ := (oddLabel_iff ho _ _).mpr ((oddTime_iff ho _ _).mp rfl)

theorem oddOrder_step (ho : 2 * (n / 2) + 1 = n) (t u : Fin n) :
    Wrap n t.val 1 u.val ↔ Wrap n (oddLabel t).val (n / 2) (oddLabel u).val := by
  have ht := (oddLabel_iff ho t _).mp rfl
  have hu := (oddLabel_iff ho u _).mp rfl
  have := (oddLabel t).isLt
  have := (oddLabel u).isLt
  unfold Wrap
  omega

theorem oddOrder_adj (ho : 2 * (n / 2) + 1 = n) (x y : Fin n) :
    CycleStep n (oddTime x).val (oddTime y).val ↔
      Wrap n x.val (n / 2) y.val ∨ Wrap n y.val (n / 2) x.val := by
  have hx : oddLabel (oddTime x) = x := (oddOrder ho).right_inv x
  have hy : oddLabel (oddTime y) = y := (oddOrder ho).right_inv y
  rw [CycleStep, oddOrder_step ho, oddOrder_step ho, hx, hy]

theorem oddTop_cycle (hn : 3 ≤ n) (a b : Arc n) (hj : a.j = b.j) (ho : 2 * a.j + 1 = n) :
    delta a.pair b.pair ∈ edges n ↔
      CycleStep n (oddTime ⟨a.x, a.bound⟩).val (oddTime ⟨b.x, b.bound⟩).val := by
  have h : 2 * (n / 2) + 1 = n := by omega
  have h1 : ¬Up a b := fun e ↦ by have := e.1; omega
  rw [arc_adj_ordered hn a b hj.le, or_iff_right h1, OddTop, and_iff_right hj,
    and_iff_right ho, oddOrder_adj h, ← hj, show a.j = n / 2 by omega]

/-- Select the original vertices at the given coordinates. -/
def arcSelection (s : Finset (Arc n)) : Finset (Finset ℕ) :=
  s.map ⟨Arc.pair, Arc.pair_injective⟩

theorem arcSelection_injective : Function.Injective (@arcSelection n) :=
  Finset.map_injective _

theorem arcSelection_card (s : Finset (Arc n)) : (arcSelection s).card = s.card :=
  Finset.card_map _

theorem mem_arcSelection {s : Finset (Arc n)} {x : Finset ℕ} :
    x ∈ arcSelection s ↔ ∃ a ∈ s, a.pair = x :=
  Finset.mem_map

theorem arcSelection_exists {t : Finset (Finset ℕ)} (h : t ⊆ vertices n) :
    ∃ s : Finset (Arc n), arcSelection s = t := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨∅, Finset.map_empty _⟩
  | @insert x t _ ih =>
    obtain ⟨hx, ht⟩ := Finset.insert_subset_iff.mp h
    obtain ⟨a, ha, _⟩ := mem_vertices_iff_arc.mp hx
    obtain ⟨s, hs⟩ := ih ht
    refine ⟨insert a s, ?_⟩
    unfold arcSelection at *
    rw [Finset.map_insert, hs]
    exact congrArg (fun z ↦ insert z t) ha

/-- Local independence, tested entirely in start and distance coordinates. -/
def arcIndependent (s : Finset (Arc n)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ¬Up a b ∧ ¬OddTop a b

theorem independent_arcSelection (hn : 3 ≤ n) (s : Finset (Arc n)) :
    independent n (arcSelection s) ↔ arcIndependent s := by
  constructor
  · intro h a ha b hb
    have hh := h _ (mem_arcSelection.mpr ⟨a, ha, rfl⟩) _ (mem_arcSelection.mpr ⟨b, hb, rfl⟩)
    rw [arc_adj hn] at hh
    exact ⟨fun hu ↦ hh (.inl hu), fun ho ↦ hh (.inr (.inr ho))⟩
  · intro h x hx y hy
    obtain ⟨a, ha, rfl⟩ := mem_arcSelection.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_arcSelection.mp hy
    rw [arc_adj hn]
    exact fun he ↦ he.elim (h a ha b hb).1
      (fun he' ↦ he'.elim (h b hb a ha).1 (h a ha b hb).2)

theorem arcSelection_mem_family (hn : 3 ≤ n) (s : Finset (Arc n)) (d : ℕ) :
    arcSelection s ∈ family n d ↔ arcIndependent s ∧ s.card + d = alpha n := by
  rw [family, Finset.mem_filter, Finset.mem_powerset, independent_arcSelection hn,
    arcSelection_card, and_iff_right]
  intro x hx
  obtain ⟨a, _, rfl⟩ := mem_arcSelection.mp hx
  exact a.mem

/-- Size-preserving correspondence at the exact deficit, including empty families. -/
noncomputable def arcFamilyEquiv (hn : 3 ≤ n) (d : ℕ) :
    {s : Finset (Arc n) // arcIndependent s ∧ s.card + d = alpha n} ≃
    {t // t ∈ family n d} :=
  Equiv.ofBijective
    (fun s ↦ ⟨arcSelection s.val, (arcSelection_mem_family hn _ d).mpr s.property⟩) ⟨
      fun _ _ h ↦ Subtype.ext (arcSelection_injective (congrArg Subtype.val h)), by
      rintro ⟨t, ht⟩
      have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
      obtain ⟨s, rfl⟩ := arcSelection_exists hsub
      exact ⟨⟨s, (arcSelection_mem_family hn _ d).mp ht⟩, rfl⟩⟩

end P66

#print axioms P66.arcEquiv
#print axioms P66.rowEquiv
#print axioms P66.arc_adj
#print axioms P66.ordinary_cycle
#print axioms P66.diameter_cycle
#print axioms P66.oddOrder
#print axioms P66.oddTop_cycle
#print axioms P66.arcFamilyEquiv

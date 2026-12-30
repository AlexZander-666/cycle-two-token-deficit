import P66Boundary

/-! Label-preserving checks for the worked examples. Rows in the rectangle are
zero-based. Only explicitly constructed witnesses are evaluated. -/
namespace P66.Cases
open Finset Revision

abbrev Board := Finset (ℕ × ℕ)
abbrev Selection := Finset (Finset ℕ)
variable {n d : ℕ} {S T : Board}

def decode (n : ℕ) (B : Board) : Selection :=
  B.image fun z => {z.2, (z.2 + (z.1 + 1)) % n}

theorem actual_iff :
    S ∈ actual n d ↔ S ⊆ (actualLayout n).cells (n % 4) ∧
    (Rep.mk (actualLayout n) S).edges (n % 4) ∧ S.card + d = alpha n := by
  let := Rep.decidableEdges (n % 4)
  rw [actual, mem_filter, mem_powerset]

theorem decode_packed (s : Finset (Arc n)) : decode n (packed s) = arcSelection s := by
  ext v
  simp only [decode, mem_image, packed, mem_map, mem_arcSelection]

  have e (a : Arc n) : ({a.cell.2, (a.cell.2 + (a.cell.1 + 1)) % n} : Finset ℕ) = a.pair := by
    simp [Arc.cell, Nat.sub_add_cancel a.pos, Arc.pair, Arc.last]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, (e a).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, e a⟩

theorem decode_eq (hn : 3 ≤ n) (A : ↥(actual n d)) :
    decode n A.val = (labelled hn d A).val := by
  obtain ⟨s, rfl⟩ := (actualEquiv hn d).surjective A
  change decode n (packed s.val) =
    (arcFamilyEquiv hn d ((actualEquiv hn d).symm ((actualEquiv hn d) s))).val
  rw [Equiv.symm_apply_apply, decode_packed]
  rfl

theorem decode_mem (hn : 3 ≤ n) (h : S ∈ actual n d) : decode n S ∈ family n d :=
  (decode_eq hn ⟨S,h⟩).symm ▸ (labelled hn d ⟨S,h⟩).property

theorem position (hn : 3 ≤ n) (h : S ∈ actual n d) (a : Arc n) :
    a.pair ∈ decode n S ↔ a.cell ∈ S := by
  rw [show decode n S = _ from decode_eq hn ⟨S,h⟩]
  exact (label_iff hn ⟨S,h⟩ a).symm

theorem decode_inj (hn : 3 ≤ n) (h : S ∈ actual n d) (g : T ∈ actual n d)
    (e : decode n S = decode n T) : S = T :=
  congrArg Subtype.val ((labelled hn d).injective (Subtype.ext
    ((decode_eq hn ⟨S,h⟩).symm.trans (e.trans (decode_eq hn ⟨T,g⟩)))))

theorem decode_all (hn : 3 ≤ n) (d : ℕ) : family n d = (actual n d).image (decode n) := by
  ext s
  rw [mem_image]
  constructor
  · intro h
    obtain ⟨A, e⟩ := (labelled hn d).surjective ⟨s,h⟩
    exact ⟨A.val, A.property, (decode_eq hn A).trans (congrArg Subtype.val e)⟩
  · rintro ⟨B, h, rfl⟩
    exact decode_mem hn h

theorem hereditary (sub : S ⊆ T) (h : (Rep.mk (actualLayout n) T).edges (n % 4)) :
    (Rep.mk (actualLayout n) S).edges (n % 4) := by
  simp only [Rep.edges, actual_bits] at h ⊢
  exact ⟨fun j hj x hx hx' =>
    let e := h.1 j hj x hx (sub hx')
    ⟨fun z => e.1 (sub z), fun z => e.2 (sub z)⟩,
    fun g i hi hi' =>
    let e := h.2.1 g i hi (sub hi')
    ⟨fun z => e.1 (sub z), fun z => e.2.1 (sub z), fun z => e.2.2.1 (sub z),
      fun z => e.2.2.2 (sub z)⟩,
    fun g x hx hx' z => h.2.2 g x hx (sub hx') (sub z)⟩

theorem one_deletion {A B : Board} (h : A ⊆ B) (hc : A.card + 1 = B.card) :
    A ∈ B.image B.erase := by
  obtain ⟨a,ha,rfl⟩ := exists_eq_insert_iff.mpr ⟨h,hc⟩
  exact mem_image.mpr ⟨a,mem_insert_self _ _,erase_insert ha⟩

theorem deletion_legal (h : S ∈ actual n 0) (a : ℕ × ℕ) (ha : a ∈ S) :
    S.erase a ∈ actual n 1 := by
  obtain ⟨sub,e,c⟩ := actual_iff.mp h
  rw [actual_iff, card_erase_of_mem ha]
  have := card_pos.mpr ⟨a,ha⟩
  exact ⟨(erase_subset _ _).trans sub, hereditary (erase_subset _ _) e, by omega⟩

/-! Pentagon. A chosen diagonal rules out two sides and its two neighbours
in the step-two cycle. Anchor the argument at one diagonal, not one subset. -/
def sides : Board := {0} ×ˢ range 5

def solo (x : ℕ) : Board :=
  insert (1,x) ((sides.erase (0,x)).erase (0,(x+1)%5))

def duo (x : ℕ) : Board :=
  insert (1,(x+1)%5) ((solo x).erase (0,(x+2)%5))

theorem side_mem (j y : ℕ) : (j,y) ∈ sides ↔ j = 0 ∧ y < 5 := by
  simp [sides, eq_comm, and_comm]

theorem pentagon_edges (h : S ∈ actual 5 d) :
    (∀ j y, (j,y) ∈ S → j ≤ 1 ∧ y < 5) ∧
    ∀ x, x < 5 → (1,x) ∈ S →
      (0,x) ∉ S ∧ (0,(x+1)%5) ∉ S ∧ (1,(x+2)%5) ∉ S := by
  obtain ⟨sub, e, _⟩ := actual_iff.mp h
  simp only [Rep.edges, actual_bits] at e
  refine ⟨fun j y hy => ?_, fun x hx hx' => ?_⟩
  · have q := (actual_cell (n := 5) (by decide) j y).mp (sub hy)
    omega
  · have a := e.1 0 (by decide) x (mem_range.mpr hx) hx'
    exact ⟨a.1,a.2,e.2.2 trivial x (mem_range.mpr hx) hx'⟩

theorem diag_pair {x y : ℕ} (h : S ∈ actual 5 d)
    (hx : (1,x) ∈ S) (hy : (1,y) ∈ S) :
    x = y ∨ y = (x+1)%5 ∨ x = (y+1)%5 := by
  obtain ⟨b,e⟩ := pentagon_edges h
  have bx := (b _ _ hx).2
  have by' := (b _ _ hy).2
  have ex : y ≠ (x+2)%5 := fun c => (e x bx hx).2.2 (c ▸ hy)
  have ey : x ≠ (y+2)%5 := fun c => (e y by' hy).2.2 (c ▸ hx)
  omega

theorem duo_subset {x : ℕ} (h : S ∈ actual 5 d)
    (hx : (1,x) ∈ S) (hn : (1,(x+1)%5) ∈ S) : S ⊆ duo x := by
  obtain ⟨b,e⟩ := pentagon_edges h
  have bx := (b _ _ hx).2
  have ex := e x bx hx
  have en := e _ (b _ _ hn).2 hn
  rintro ⟨j,y⟩ hy
  obtain ⟨bj,by'⟩ := b _ _ hy
  simp only [duo, solo, mem_insert, mem_erase, side_mem, Ne, Prod.mk.injEq]
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · have h₀ : y ≠ x := fun c => ex.1 (c ▸ hy)
    have h₁ : y ≠ (x+1)%5 := fun c => ex.2.1 (c ▸ hy)
    have h₂ : y ≠ ((x+1)%5+1)%5 := fun c => en.2.1 (c ▸ hy)
    omega
  · have h₀ := diag_pair h hx hy
    have h₁ := diag_pair h hn hy
    omega

def singles := (range 5).image solo
def doubles := (range 5).image duo
def deleted := sides.image sides.erase

theorem cover_five (h : S ∈ actual 5 d) :
    S ⊆ sides ∨ ∃ U ∈ singles ∪ doubles, S ⊆ U := by
  obtain ⟨b,e⟩ := pentagon_edges h
  by_cases has : ∃ x, (1,x) ∈ S
  · obtain ⟨x,hx⟩ := has
    have bx := (b _ _ hx).2
    right
    by_cases more : ∃ y, (1,y) ∈ S ∧ y ≠ x
    · obtain ⟨y,hy,ne⟩ := more
      rcases diag_pair h hx hy with eq | eq | eq
      · exact (ne eq.symm).elim
      · exact ⟨duo x, mem_union_right _ (mem_image.mpr ⟨x,mem_range.mpr bx,rfl⟩),
          duo_subset h hx (eq ▸ hy)⟩
      · exact ⟨duo y, mem_union_right _ (mem_image.mpr ⟨y,mem_range.mpr (b _ _ hy).2,rfl⟩),
          duo_subset h hy (eq ▸ hx)⟩
    · refine ⟨solo x, mem_union_left _ (mem_image.mpr ⟨x,mem_range.mpr bx,rfl⟩), ?_⟩
      rintro ⟨j,y⟩ hy
      obtain ⟨bj,by'⟩ := b _ _ hy
      simp only [solo, mem_insert, mem_erase, side_mem, Ne, Prod.mk.injEq]
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · have h₀ : y ≠ x := fun c => (e x bx hx).1 (c ▸ hy)
        have h₁ : y ≠ (x+1)%5 := fun c => (e x bx hx).2.1 (c ▸ hy)
        omega
      · have : y = x := Classical.byContradiction fun ne => more ⟨y,hy,ne⟩
        omega
  · left
    rintro ⟨j,y⟩ hy
    obtain ⟨bj,by'⟩ := b _ _ hy
    have neq : j ≠ 1 := fun c => has ⟨y,c ▸ hy⟩
    exact (side_mem j y).mpr ⟨by omega,by'⟩

theorem all_sides : sides ∈ actual 5 0 := by
  rw [actual_iff]
  exact ⟨by decide, of_decide_eq_true (inst := Rep.decidableEdges _ _) rfl, by decide⟩

theorem template_legal {B : Board} (h : B ∈ singles ∪ doubles) : B ∈ actual 5 1 := by
  let := Rep.decidableEdges (5%4)
  rw [actual_iff]
  revert B
  decide

theorem pentagon_max : actual 5 0 = {sides} := by
  ext B
  rw [mem_singleton]
  constructor
  · intro h
    have c : B.card = 5 := (actual_iff.mp h).2.2
    rcases cover_five h with sub | ⟨T,ht,sub⟩
    · exact eq_of_subset_of_card_le sub (by rw [c]; decide)
    · have b := card_le_card sub
      have t : T.card + 1 = 5 := (actual_iff.mp (template_legal ht)).2.2
      omega
  · rintro rfl
    exact all_sides

theorem pentagon_four : actual 5 1 = deleted ∪ (singles ∪ doubles) := by
  ext B
  rw [mem_union]
  constructor
  · intro h
    have c : B.card + 1 = 5 := (actual_iff.mp h).2.2
    rcases cover_five h with sub | ⟨T,ht,sub⟩
    · exact Or.inl (one_deletion sub (c.trans (by decide)))
    · have t : T.card + 1 = 5 := (actual_iff.mp (template_legal ht)).2.2
      have e := eq_of_subset_of_card_le sub (by omega)
      exact Or.inr (e.symm ▸ ht)
  · rintro (h|h)
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact deletion_legal all_sides a ha
    · exact template_legal h

theorem five_graph :
    family 5 0 = {decode 5 sides} ∧
    family 5 1 = (deleted ∪ (singles ∪ doubles)).image (decode 5) ∧
    count 5 0 = 1 ∧ count 5 1 = 15 := by
  rw [decode_all (n := 5) (by decide) 0, decode_all (n := 5) (by decide) 1,
    ← actual_count (n := 5) (by decide) 0, ← actual_count (n := 5) (by decide) 1,
    pentagon_max, pentagon_four, image_singleton, card_singleton]
  exact ⟨rfl, rfl, rfl, by decide⟩

theorem decode_card (hn : 3 ≤ n) (B : Finset Board) (h : B ⊆ actual n d) :
    (B.image (decode n)).card = B.card :=
  card_image_of_injOn (fun _ ha _ hb e => decode_inj hn (h ha) (h hb) e)

theorem five_classes :
    (deleted.image (decode 5)).card = 5 ∧ (singles.image (decode 5)).card = 5 ∧
    (doubles.image (decode 5)).card = 5 ∧ ((singles ∪ doubles).image (decode 5)).card = 10 := by
  have h := pentagon_four.symm.le
  have hd : deleted ⊆ actual 5 1 := subset_union_left.trans h
  have hm : singles ∪ doubles ⊆ actual 5 1 := subset_union_right.trans h
  rw [decode_card (by decide) deleted hd, decode_card (by decide) singles (subset_union_left.trans hm),
    decode_card (by decide) doubles (subset_union_right.trans hm),
    decode_card (by decide) (singles ∪ doubles) hm]
  decide

theorem five_unextendible {s : Selection} (hs : s ∈ (singles ∪ doubles).image (decode 5)) :
    s ∈ family 5 1 ∧ ∀ t ∈ family 5 0, ¬ s ⊆ t := by
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hs
  have hb := template_legal hB
  refine ⟨decode_mem (by decide) hb, ?_⟩
  intro t ht sub
  rw [five_graph.1, mem_singleton] at ht
  obtain rfl := ht
  have q : ∃ x < 5, (1,x) ∈ B := by
    rcases mem_union.mp hB with h|h
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact ⟨x,mem_range.mp hx,mem_insert_self _ _⟩
    · obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact ⟨(x+1)%5, Nat.mod_lt _ (by decide),mem_insert_self _ _⟩
  obtain ⟨x,hx,hx'⟩ := q
  let a : Arc 5 := ⟨2,x,by decide,by decide,hx,by omega⟩
  have g := (position (by decide) all_sides a).mp (sub ((position (by decide) hb a).mpr hx'))
  exact (show (1,x) ∉ sides by simp [sides]) g

theorem five_slides (a b : Arc 5) (ha : a.j = 1) (hb : b.j = 2) :
    delta a.pair b.pair ∈ edges 5 ↔ a.x = b.x ∨ a.x = (b.x + 1)%5 := by
  rw [long_interface (by decide) a b (by omega) (by omega), eq_comm (a := (b.x + 1)%5)]

theorem five_diagonals (a b : Arc 5) (ha : a.j = 2) (hb : b.j = 2) :
    delta a.pair b.pair ∈ edges 5 ↔ b.x = (a.x + 2)%5 ∨ b.x = (a.x + 3)%5 := by
  rw [within_layer (by decide) a b (by omega), ha, hb, Wrap, Wrap]
  have := a.bound
  have := b.bound
  omega

/-- Recover a row using unordered pairs on the original five labels. -/
def starts (j : ℕ) (s : Selection) :=
  (range 5).filter fun x => ({x,(x+j)%5} : Finset ℕ) ∈ s

theorem starts_decode (h : S ∈ actual 5 d) {j x : ℕ} (hj : 1 ≤ j) (h2 : j ≤ 2) :
    x ∈ starts j (decode 5 S) ↔ (j-1,x) ∈ S := by
  rw [starts, mem_filter, mem_range]
  have f (hx : x < 5) : ({x,(x+j)%5} : Finset ℕ) ∈ decode 5 S ↔ (j-1,x) ∈ S :=
    position (by decide) h ⟨j,x,hj,h2,hx,by omega⟩
  exact ⟨fun e => (f e.1).mp e.2,fun e =>
    let hx := ((pentagon_edges h).1 _ _ e).2
    ⟨hx,(f hx).mpr e⟩⟩

theorem five_possible {s : Selection} (hs : s ∈ family 5 d) :
    (starts 2 s).card ≤ 2 ∧
    (starts 2 s = ∅ ∨ ∃ x < 5, starts 2 s = {x} ∨ starts 2 s = {x,(x+1)%5}) := by
  rw [decode_all (by decide) d, mem_image] at hs
  obtain ⟨B,h,rfl⟩ := hs
  have mem (x : ℕ) : x ∈ starts 2 (decode 5 B) ↔ (1,x) ∈ B :=
    starts_decode h (by decide) (by decide)
  by_cases empty : starts 2 (decode 5 B) = ∅
  · exact ⟨by rw [empty]; decide, .inl empty⟩
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr empty
  have bx := (pentagon_edges h).1 _ _ ((mem x).mp hx)
  by_cases one : starts 2 (decode 5 B) = {x}
  · exact ⟨by rw [one, card_singleton]; decide, .inr ⟨x,bx.2,.inl one⟩⟩
  have ex : ∃ y ∈ starts 2 (decode 5 B), y ≠ x := by
    by_contra! g
    exact one (eq_singleton_iff_unique_mem.mpr ⟨hx,g⟩)
  obtain ⟨y,hy,ne⟩ := ex
  have pair {u : ℕ} (hu : u ∈ starts 2 (decode 5 B))
      (hv : (u+1)%5 ∈ starts 2 (decode 5 B)) :
      starts 2 (decode 5 B) = {u,(u+1)%5} := by
    have sub := duo_subset h ((mem _).mp hu) ((mem _).mp hv)
    apply Subset.antisymm _ (insert_subset_iff.mpr ⟨hu,singleton_subset_iff.mpr hv⟩)
    intro z hz
    have hz' := sub ((mem z).mp hz)
    simp [duo,solo,sides] at hz'
    simpa only [mem_insert, mem_singleton] using hz'.symm
  have existsPair : ∃ u < 5, starts 2 (decode 5 B) = {u,(u+1)%5} := by
    rcases diag_pair h ((mem _).mp hx) ((mem _).mp hy) with e|e|e
    · exact (ne e.symm).elim
    · exact ⟨x,bx.2,pair hx (e ▸ hy)⟩
    · exact ⟨y,((pentagon_edges h).1 _ _ ((mem _).mp hy)).2,pair hy (e ▸ hx)⟩
  obtain ⟨u,bu,e⟩ := existsPair
  exact ⟨by rw [e, card_pair (by omega)], .inr ⟨u,bu,.inr e⟩⟩

def available (D : Finset ℕ) :=
  (range 5) \ (D ∪ D.image (fun x => (x+1)%5))

theorem available_bound (h : S ∈ actual 5 d) :
    starts 1 (decode 5 S) ⊆ available (starts 2 (decode 5 S)) := by
  intro z hz
  have hz' : (0,z) ∈ S := (starts_decode h (by decide) (by decide)).mp hz
  refine mem_sdiff.mpr ⟨(mem_filter.mp hz).1, ?_⟩
  have e (x : ℕ) (hx : x ∈ starts 2 (decode 5 S)) :=
    (pentagon_edges h).2 x (mem_range.mp (mem_filter.mp hx).1)
      ((starts_decode h (by decide) (by decide)).mp hx)
  intro hm
  rcases mem_union.mp hm with a|a
  · exact (e z a).1 hz'
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp a
    exact (e x hx).2.1 hz'

theorem five_template_rows {x : ℕ} (hx : x < 5) :
    starts 2 (decode 5 (solo x)) = {x} ∧
    starts 1 (decode 5 (solo x)) = available {x} ∧ (available {x}).card = 3 ∧
    starts 2 (decode 5 (duo x)) = {x,(x+1)%5} ∧
    starts 1 (decode 5 (duo x)) = available {x,(x+1)%5} ∧
    (available {x,(x+1)%5}).card = 2 := by
  have c : ∀ z ∈ range 5, (available {z}).card = 3 ∧ (available {z,(z+1)%5}).card = 2 := by
    decide
  have s := template_legal (B := solo x)
    (mem_union_left _ (mem_image.mpr ⟨x,mem_range.mpr hx,rfl⟩))
  have t := template_legal (B := duo x)
    (mem_union_right _ (mem_image.mpr ⟨x,mem_range.mpr hx,rfl⟩))
  refine ⟨?_,?_,(c x (mem_range.mpr hx)).1,?_,?_,(c x (mem_range.mpr hx)).2⟩
  · ext y
    rw [starts_decode s (by decide) (by decide)]
    simp [solo,sides]
  · ext y
    rw [starts_decode s (by decide) (by decide)]
    simp [solo,available,sides]
    omega
  · ext y
    rw [starts_decode t (by decide) (by decide)]
    simp [duo,solo,sides,or_comm]
  · ext y
    rw [starts_decode t (by decide) (by decide)]
    simp [duo,solo,available,sides]
    omega

theorem unique_when_filled (h : T ∈ actual 5 1) (D : Finset ℕ)
    (diag : starts 2 (decode 5 T) = D) (fill : starts 1 (decode 5 T) = available D) :
    ∃! s, s ∈ family 5 1 ∧ starts 2 s = D := by
  refine ⟨decode 5 T, ⟨decode_mem (by decide) h,diag⟩, ?_⟩
  rintro s ⟨hs,eq⟩
  rw [decode_all (by decide) 1,mem_image] at hs
  obtain ⟨B,hb,rfl⟩ := hs
  have inc : starts 1 (decode 5 B) ⊆ starts 1 (decode 5 T) := by
    rw [fill, ← eq]
    exact available_bound hb
  have sub : B ⊆ T := by
    rintro ⟨j,y⟩ hy
    have bj := ((pentagon_edges hb).1 _ _ hy).1
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact (starts_decode h (j := 1) (by decide) (by decide)).mp
        (inc ((starts_decode hb (by decide) (by decide)).mpr hy))
    · have m : y ∈ starts 2 (decode 5 B) :=
        (starts_decode hb (by decide) (by decide)).mpr hy
      rw [eq,← diag] at m
      exact (starts_decode h (j := 2) (by decide) (by decide)).mp m
  exact congrArg (decode 5) (eq_of_subset_of_card_le sub
    (Nat.add_right_cancel ((actual_iff.mp h).2.2.trans (actual_iff.mp hb).2.2.symm)).le)

theorem five_unique {x : ℕ} (hx : x < 5) :
    (∃! s, s ∈ family 5 1 ∧ starts 2 s = {x}) ∧
    (∃! s, s ∈ family 5 1 ∧ starts 2 s = {x,(x+1)%5}) := by
  obtain ⟨a,b,_,c,e,_⟩ := five_template_rows hx
  exact ⟨unique_when_filled (template_legal (B := solo x)
    (mem_union_left _ (mem_image.mpr ⟨x,mem_range.mpr hx,rfl⟩))) _ a b,
    unique_when_filled (template_legal (B := duo x)
    (mem_union_right _ (mem_image.mpr ⟨x,mem_range.mpr hx,rfl⟩))) _ c e⟩

/-! The directions at the wrap and the two smallest orders. -/
theorem nine_direction (x : ℕ) (hx : x < 9) :
    delta {0,2} {x,(x+3)%9} ∈ edges 9 ↔ x = 0 ∨ x = 8 := by
  let a : Arc 9 := ⟨2,0,by decide,by decide,by decide,by decide⟩
  let b : Arc 9 := ⟨3,x,by decide,by decide,hx,by omega⟩
  change delta a.pair b.pair ∈ edges 9 ↔ _
  rw [long_interface (by decide) a b rfl (show 2 * 3 < 9 by decide)]
  dsimp only [a,b]
  omega

theorem nine_witness :
    (∀ s : Selection, independent 9 s → {0,2} ∈ s → {8,2} ∉ s) ∧
    ({(1,0),(2,1)} : Board) ∈ actual 9 16 ∧
    decode 9 {(1,0),(2,1)} = {{0,2},{1,4}} ∧
    ({{0,2},{1,4}} : Selection) ∈ family 9 16 ∧
    (∀ d, ({(1,0),(2,8)} : Board) ∉ actual 9 d) := by
  obtain ⟨bad,_,no,yes⟩ := orientation_nine
  have m : ({(1,0),(2,1)} : Board) ∈ actual 9 16 :=
    actual_iff.mpr ⟨by decide, yes, by decide⟩
  have e : decode 9 {(1,0),(2,1)} = {{0,2},{1,4}} := by decide
  exact ⟨fun _ h h₁ h₂ => h _ h₁ _ h₂ bad, m, e, e ▸ decode_mem (by decide) m,
    fun _ h => no (actual_iff.mp h).2.1⟩

theorem triangle_slides (a b : Arc 3) : delta a.pair b.pair ∈ edges 3 ↔ a ≠ b := by
  have ha : a.j = 1 := by have := a.pos; have := a.short; omega
  have hb : b.j = 1 := by have := b.pos; have := b.short; omega
  rw [within_layer (by decide) a b (by omega), ha, hb, Wrap, Wrap]
  have := a.bound
  have := b.bound
  constructor
  · rintro h rfl
    omega
  · intro h
    have : a.x ≠ b.x := fun e => h (Arc.ext (by omega) e)
    omega

theorem triangle_counts : count 3 0 = 3 ∧ count 3 1 = 1 ∧ count 3 2 = 0 := by
  have e : family 3 0 = (vertices 3).powersetCard 1 := by
    ext s
    rw [family, mem_filter, mem_powerset, mem_powersetCard]
    constructor
    · exact fun h => ⟨h.1,h.2.2⟩
    · rintro ⟨sub, c⟩
      refine ⟨sub, ?_, c⟩
      obtain ⟨v,rfl⟩ := card_eq_one.mp c
      intro x hx y hy
      rw [mem_singleton] at hx hy
      rw [hx, hy, delta, sdiff_self]
      decide
  refine ⟨?_, empty_once 3, below_zero (by decide)⟩
  rw [count, e, card_powersetCard, vertices, card_powersetCard, card_range]
  decide

theorem four_cross (a b : Arc 4) (ha : a.j = 1) (hb : b.j = 2) :
    delta a.pair b.pair ∈ edges 4 := by
  rw [diameter_cycle (by decide) a b (by omega) (by omega), Wrap]
  have := b.fold (by omega)
  rw [hb]
  omega

theorem four_graph :
    ((actualLayout 4).cells 0 = ({0} ×ˢ range 4) ∪ ({1} ×ˢ range 2)) ∧
    (∀ a b : Arc 4, delta a.pair b.pair ∈ edges 4 ↔ a.j ≠ b.j) ∧
    delta {1,2} {0,2} ∈ edges 4 ∧ delta {3,0} {0,2} ∈ edges 4 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro a b
  have := a.pos
  have := b.pos
  have := a.short
  have := b.short
  by_cases e : a.j = b.j
  · rw [within_layer (by decide) a b e]
    omega
  · refine iff_of_true ?_ e
    rcases lt_or_gt_of_ne e with h|h
    · exact four_cross a b (by omega) (by omega)
    · rw [delta, union_comm]
      exact four_cross b a (by omega) (by omega)

/-! Folded pair at order eight. Deficit, rather than the number of
unoccupied positions alone, is what is bounded. -/
def eight (S : Board) := Rep.mk (actualLayout 8) S

theorem eight_bits : (eight S).bits 0 = S := actual_bits 8 S

theorem missing_eight (x : ℕ) :
    x ∈ (eight S).missingLow ↔ x < 8 ∧ (2,x) ∉ S := by
  rw [Rep.missingLow, mem_sdiff, mem_range, Rep.mem_rowSet, eight_bits]
  rfl

theorem eight_budget (h : S ∈ actual 8 d) :
    (eight S).tailLoss 0 ≤ d ∧
    (eight S).missingLow.card = (eight S).tailLoss 0 + (eight S).diameters.card ∧
    (eight S).missingLow.card ≤ 2 * (eight S).tailLoss 0 := by
  obtain ⟨sub,e,c⟩ := actual_iff.mp h
  have hc : (eight S).bits 0 ⊆ (eight S).shape.cells 0 := eight_bits.symm ▸ sub
  have he : (eight S).edges 0 := e
  have hsize : ((eight S).bits 0).card + d = (eight S).shape.capacity 0 := by
    rw [eight_bits]
    exact c
  have l := (Rep.loss_iff (R := eight S) (a := 0) (by decide) (show 1 ≤ 4 by decide) hc he d).mp hsize
  obtain ⟨b,eq⟩ := Rep.zero_defect hc he
  have cap : ((eight S).tailBits 0).card + (eight S).tailLoss 0 = (eight S).shape.width 0 :=
    Nat.add_sub_of_le b
  exact ⟨by omega, (eq _ cap).1, (eq _ cap).2.2⟩

theorem eight_diameter {x : ℕ} (h : S ∈ actual 8 d) (hx : (3,x) ∈ S) :
    {x,4+x,(x+1)%4,4+(x+1)%4} ⊆ (eight S).missingLow ∧
    2 ≤ (eight S).tailLoss 0 ∧ 2 ≤ d := by
  obtain ⟨sub,e,_⟩ := actual_iff.mp h
  have bound := (actual_cell (n := 8) (by decide) 3 x).mp (sub hx)
  have bx : x < 4 := by omega
  simp only [Rep.edges, actual_bits] at e
  have a := e.2.1 ⟨trivial,by decide⟩ x (mem_range.mpr bx) hx
  change (2,x) ∉ S ∧ (2,4+x) ∉ S ∧ (2,(x+1)%4) ∉ S ∧ (2,4+(x+1)%4) ∉ S at a
  have f : {x,4+x,(x+1)%4,4+(x+1)%4} ⊆ (eight S).missingLow := by
    simp only [insert_subset_iff, singleton_subset_iff, missing_eight]
    exact ⟨⟨by omega,a.1⟩,⟨by omega,a.2.1⟩,⟨by omega,a.2.2.1⟩,⟨by omega,a.2.2.2⟩⟩
  have c : ({x,4+x,(x+1)%4,4+(x+1)%4} : Finset ℕ).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair] <;>
      (try simp only [mem_insert, mem_singleton]) <;> omega
  have := card_le_card f
  obtain ⟨l,_,g⟩ := eight_budget h
  exact ⟨f,by omega,by omega⟩

theorem eight_missing (h : S ∈ actual 8 1) : (eight S).missingLow.card ≤ 1 := by
  have dm : (eight S).diameters = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    rw [Rep.diameters, Rep.mem_rowSet, eight_bits] at hx
    have := (eight_diameter h hx).2.2
    omega
  obtain ⟨l,e,_⟩ := eight_budget h
  rw [e, dm, card_empty, Nat.add_zero]
  exact l

theorem eight_upper (h : S ∈ actual 8 d) {x : ℕ} (hx : (1,x) ∈ S) :
    x ∈ (eight S).missingLow ∧ (x+7)%8 ∈ (eight S).missingLow := by
  obtain ⟨sub,e,_⟩ := actual_iff.mp h
  have bx := ((actual_cell (n := 8) (by decide) 1 x).mp (sub hx)).2.1
  simp only [Rep.edges, actual_bits] at e
  have b : (x+7)%8 < 8 := by omega
  have eq : ((x+7)%8 + 1)%8 = x := by omega
  rw [missing_eight, missing_eight]
  exact ⟨⟨bx, fun h' => (e.1 1 (by decide) x (mem_range.mpr bx) h').1 hx⟩,
    ⟨b, fun h' => (e.1 1 (by decide) _ (mem_range.mpr b) h').2 (eq.symm ▸ hx)⟩⟩

theorem eight_full_excludes (h : S ∈ actual 8 d) (u : ∀ x < 8, (1,x) ∈ S) :
    (eight S).missingLow = range 8 ∧ (eight S).missingLow.card = 8 := by
  have e : (eight S).missingLow = range 8 := by
    ext x
    exact ⟨fun hx => mem_range.mpr ((missing_eight x).mp hx).1,
      fun hx => (eight_upper h (u x (mem_range.mp hx))).1⟩
  exact ⟨e,e.symm ▸ card_range 8⟩

theorem eight_subset (h : S ∈ actual 8 1) : S ⊆ lowWitness 8 := by
  rintro ⟨j,x⟩ hx
  have b := (actual_cell (n := 8) (by decide) j x).mp ((actual_iff.mp h).1 hx)
  have notD : j ≠ 3 := by
    rintro rfl
    have := (eight_diameter h hx).2.2
    omega
  have notU : j ≠ 1 := by
    rintro rfl
    obtain ⟨a,c⟩ := eight_upper h hx
    have := card_le_one.mp (eight_missing h) _ a _ c
    omega
  rw [mem_lowWitness]
  rcases (show j = 0 ∨ j = 2 by omega) with rfl|rfl
  · exact .inl ⟨⟨0,by decide,rfl⟩, b.2.1⟩
  · exact .inr ⟨rfl,b.2.1⟩

theorem eight_maximum : lowWitness 8 ∈ actual 8 0 :=
  actual_iff.mpr ⟨lowWitness_subset (by decide),lowWitness_edges (by decide),
    lowWitness_card (n := 8) (by decide)⟩

theorem eight_actual :
    actual 8 1 = (lowWitness 8).image (lowWitness 8).erase := by
  ext B
  constructor
  · intro h
    exact one_deletion (eight_subset h)
      ((actual_iff.mp h).2.2.trans (lowWitness_card (n := 8) (by decide)).symm)
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact deletion_legal eight_maximum x hx

theorem eight_count : count 8 1 = 16 := by
  rw [← actual_count (n := 8) (by decide), eight_actual, card_image_of_injOn, lowWitness_card (n := 8) (by decide)]
  · rfl
  · exact fun _ hx _ _ eq => (erase_inj _ hx).mp eq

theorem eight_labels (a : Arc 8) :
    a.pair ∈ decode 8 (lowWitness 8) ↔ a.j = 1 ∨ a.j = 3 := by
  rw [position (by decide) eight_maximum, Arc.cell, mem_lowWitness]
  have := a.pos
  have bx := a.bound
  change ((∃ i < 1, 2*i = a.j - 1) ∧ a.x < 8 ∨ a.j - 1 = 2 ∧ a.x < 8) ↔ _
  constructor
  · rintro (⟨⟨i, hi, eq⟩, _⟩|⟨eq,_⟩) <;> omega
  · rintro (h|h)
    · exact .inl ⟨⟨0,by decide,by omega⟩,bx⟩
    · exact .inr ⟨by omega,bx⟩

theorem eight_graph :
    family 8 1 = (decode 8 (lowWitness 8)).image (decode 8 (lowWitness 8)).erase := by
  have m := decode_mem (by decide) eight_maximum
  have c : (decode 8 (lowWitness 8)).card = 16 := ((mem_family _ _ _).mp m).2.2
  apply eq_of_subset_of_card_le
  · intro s hs
    rw [decode_all (by decide) 1, mem_image] at hs
    obtain ⟨B,hB,rfl⟩ := hs
    have sub : decode 8 B ⊆ decode 8 (lowWitness 8) := image_mono _ (eight_subset hB)
    have hc := ((mem_family _ _ _).mp (decode_mem (by decide) hB)).2.2
    obtain ⟨a,ha,e⟩ := exists_eq_insert_iff.mpr ⟨sub,hc.trans c.symm⟩
    exact mem_image.mpr ⟨a,e ▸ mem_insert_self _ _, by rw [← e, erase_insert ha]⟩
  · change _ ≤ count 8 1
    exact card_image_le.trans (by rw [c, eight_count])

theorem eight_full_pair (h : S ∈ actual 8 1) :
    (((eight S).pairBits 0 0).card = 8 ∧ ((eight S).tailBits 0).card = 7) ∨
    (((eight S).pairBits 0 0).card = 7 ∧ ((eight S).tailBits 0).card = 8) := by
  obtain ⟨sub,e,c⟩ := actual_iff.mp h
  have hc : (eight S).bits 0 ⊆ (eight S).shape.cells 0 := eight_bits.symm ▸ sub
  have he : (eight S).edges 0 := e
  have l : ((eight S).pairBits 0 0).card ≤ 8 := Rep.pair_capacity
    (R := eight S) (show 1 ≤ 4 by decide) hc he (show 0 < 1 by decide)
  have u : ((eight S).tailBits 0).card ≤ 8 := (Rep.zero_defect hc he).1
  have p := Rep.bits_partition (eight S) 0
  rw [show (eight S).shape.m = 1 by rfl, sum_range_one, eight_bits] at p
  change S.card + 1 = 16 at c
  omega


/-! Two dimensions at the boundary of the expansion formula. -/
theorem only_diameters {q : ℕ} (hn : 3 ≤ 4*q + 2) (R : Rep)
    (hr : R ∈ paper d 2) (hm : R.shape.m = 0) :
    1 ≤ q ∧ (R.key 2).r = 0 ∧ (R.key 2).h = 0 ∧ P q 0 = 0 ∧
      raw 2 q (R.key 2) = 0 ∧ expansions 2 q (R.key 2) = ∅ := by
  rw [paper, if_neg (by decide)] at hr
  have sub := (Layout.mem_enumerate.mp (mem_representatives.mp hr).1).2.2.2.1
  rw [hm,Nat.mul_zero,range_zero] at sub
  have hf : R.shape.full = ∅ := subset_empty.mp sub
  have r : (R.key 2).r = 0 := by simp [Rep.key, Layout.numX, hm]
  have h : (R.key 2).h = 0 := by simp [Rep.key, hf]
  have p : P q 0 = 0 := by rw [P_empty,if_neg (by omega)]
  have wgt : raw 2 q (R.key 2) = 0 := by
    rw [raw,h,v,r,if_neg (by decide)]
    simp [p]
  exact ⟨by omega, r, h, p, wgt,
    card_eq_zero.mp ((expansion_spec 2 q _ [] []).2.trans wgt)⟩

theorem folded_graph :
    four.bits 0 = lowWitness 4 ∧ (actualLayout 4).m = 0 ∧ (four.key 0).r = 0 ∧
    decode 4 (four.bits 0) ∈ family 4 0 ∧
    (∀ a : Arc 4, a.pair ∈ decode 4 (four.bits 0) ↔ a.j = 1) ∧
    P 0 0 = 1 ∧ P 0 1 = 0 ∧ posEval 0 0 = 0 ∧ posEval 0 1 = 1 := by
  have e : four.bits 0 = lowWitness 4 := by decide
  have h : lowWitness 4 ∈ actual 4 0 :=
    actual_iff.mpr ⟨lowWitness_subset (by decide),lowWitness_edges (by decide),
      lowWitness_card (n := 4) (by decide)⟩
  rw [e]
  refine ⟨rfl,rfl,rfl,decode_mem (by decide) h,?_,by decide,by decide,first_boundary.2.2⟩
  intro a
  rw [position (by decide) h,Arc.cell,mem_lowWitness]
  have := a.pos
  have := a.bound
  change ((∃ i < 0, 2*i = a.j - 1) ∧ a.x < 4 ∨ a.j - 1 = 0 ∧ a.x < 4) ↔ _
  simp only [not_lt_zero,false_and,exists_false,false_or]
  omega


/-! Shared columns. The two parameters are the omitted starts in rows 1 and 3. -/
def sheet (k x y : ℕ) : Rep :=
  ⟨⟨2,k,∅⟩, ((({0,2,4} : Finset ℕ) ×ˢ range (2*k)).erase (0,x)).erase (2,y)⟩

theorem sheet_mem (k x y j z : ℕ) :
    (j,z) ∈ (sheet k x y).extra ↔ z < 2*k ∧
      ((j = 0 ∧ z ≠ x) ∨ (j = 2 ∧ z ≠ y) ∨ j = 4) := by
  simp only [sheet, mem_erase, mem_product, mem_range, mem_insert, mem_singleton, Ne, Prod.mk.injEq]
  omega

theorem sheet_legal {x y : ℕ} (hx : x < 12) (hy : y < 12) :
    (sheet 6 x y).extra ∈ actual 12 2 := by
  have e : (sheet 6 x y).extra = ((lowWitness 12).erase (0,x)).erase (2,y) := by
    have w : lowWitness 12 = ({0,2,4} : Finset ℕ) ×ˢ range 12 := by decide
    rw [w]
    rfl
  rw [e, actual_iff]
  have sub := (erase_subset (2,y) _).trans (erase_subset (0,x) (lowWitness 12))
  refine ⟨sub.trans (lowWitness_subset (by decide)), ?_, ?_⟩
  · exact hereditary sub (lowWitness_edges (by decide))
  · have l : (0,x) ∈ lowWitness 12 := mem_lowWitness.mpr (.inl ⟨⟨0,by decide,rfl⟩,hx⟩)
    have u : (2,y) ∈ (lowWitness 12).erase (0,x) :=
      mem_erase.mpr ⟨by simp, mem_lowWitness.mpr (.inl ⟨⟨1,by decide,rfl⟩,hy⟩)⟩
    rw [card_erase_of_mem u, card_erase_of_mem l, lowWitness_card (by decide)]
    decide

def twelve (x y : ℕ) := decode 12 (sheet 6 x y).extra

theorem twelve_graph {x y : ℕ} (hx : x < 12) (hy : y < 12) :
    twelve x y ∈ family 12 2 ∧ independent 12 (twelve x y) ∧ (twelve x y).card = 34 ∧
    ∀ a : Arc 12, a.pair ∈ twelve x y ↔
      (a.j = 1 ∧ a.x ≠ x) ∨ (a.j = 3 ∧ a.x ≠ y) ∨ a.j = 5 := by
  have h := sheet_legal hx hy
  have m := decode_mem (by decide) h
  have q := (mem_family 12 2 _).mp m
  refine ⟨m, q.2.1, Nat.add_right_cancel (show (twelve x y).card + 2 = 34 + 2 from q.2.2), ?_⟩
  intro a
  rw [twelve, position (by decide) h, Arc.cell, sheet_mem]
  have := a.pos
  have := a.bound
  omega

theorem twelve_injective {x y u v : ℕ} (hx : x < 12) (hy : y < 12)
    (hu : u < 12) (hv : v < 12) (e : twelve x y = twelve u v) : x = u ∧ y = v := by
  have b := decode_inj (n := 12) (by decide) (sheet_legal hx hy) (sheet_legal hu hv) e
  have nx : (0,x) ∉ (sheet 6 x y).extra := by rw [sheet_mem]; omega
  have ny : (2,y) ∉ (sheet 6 x y).extra := by rw [sheet_mem]; omega
  rw [b,sheet_mem] at nx ny
  omega

/-- The classifier, applied to the actual labels, gives two deficient
ordinary pairs and no run. In particular the vertical length list is empty. -/
theorem twelve_classify {x y : ℕ} (hx : x < 12) (hy : y < 12) :
    Classify.classify 12 (sheet 6 x y).extra = sheet 6 x y ∧
    (sheet 6 x y).shape.m = 2 ∧ (sheet 6 x y).shape.numX = 2 ∧
    LayoutRun.compress 0 (LayoutRun.tags (sheet 6 x y).shape) =
      ⟨[LayoutRun.Tag.X,LayoutRun.Tag.X],0,[]⟩ := by
  have rows : Classify.rows (actualLayout 12) (sheet 6 x y).extra (12%4) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j h
    obtain ⟨hj,r⟩ := (Classify.rows_iff _ _ _ _).mp h
    change j < 4 at hj
    have a := r x hx
    have b := r y hy
    rw [sheet_mem] at a b
    omega
  refine ⟨?_, rfl, rfl, rfl⟩
  simp only [Classify.classify, rows, empty_product, sdiff_empty]
  rfl

/-- Count edges, not just nonzero columns. In the four arrays the folded
pair is full, so only the two ordinary pairs contribute. -/
def histogram (R : Rep) : List ℕ :=
  (List.range (R.shape.k - 1)).map fun i =>
    ((R.pairZeros 0 0).filter (fun e => e / 2 % R.shape.k = i)).card +
    ((R.pairZeros 0 1).filter (fun e => e / 2 % R.shape.k = i)).card

theorem sheet_bits (k x y : ℕ) : (sheet k x y).bits 0 = (sheet k x y).extra := by
  simp [Rep.bits, sheet]

theorem sheet_zeros {x y : ℕ} (hx : x ∈ Icc 2 3) (hy : y ∈ Icc 2 3) :
    (sheet 6 x y).pairZeros 0 0 = {2*x-1,2*x} ∧
    (sheet 6 x y).pairZeros 0 1 = {2*y-1,2*y} ∧
    (sheet 6 x y).tailLoss 0 = 0 := by
  rw [mem_Icc] at hx hy
  have w : (sheet 6 x y).shape.width 0 = 12 := rfl
  refine ⟨?_, ?_, ?_⟩
  · ext t
    simp only [Rep.pairZeros, w, mem_filter, mem_range, sheet_bits, sheet_mem, mem_insert,
      mem_singleton]
    split <;> simp +decide <;> omega
  · ext t
    simp only [Rep.pairZeros, w, mem_filter, mem_range, sheet_bits, sheet_mem, mem_insert,
      mem_singleton]
    split <;> simp +decide <;> omega
  · have tail : (sheet 6 x y).tailBits 0 = ({4} : Finset ℕ) ×ˢ range 12 := by
      ext ⟨j,z⟩
      simp only [Rep.tailBits, sheet_bits, mem_filter, sheet_mem, mem_product, mem_singleton,
        mem_range, show (sheet 6 x y).shape.m = 2 from rfl]
      omega
    rw [Rep.tailLoss, tail, card_product, card_singleton, card_range]
    rfl

/-- Each row of the displayed table uses the actual marks and gap compressor. -/
def entry (R : Rep) (v : List ℕ) (M : Finset ℕ) (p : ℕ) (c : Gap.Code) : Prop :=
  histogram R = v ∧ R.marks 0 = M ∧ (R.marks 0).card = p ∧
  Gap.compress R.shape.k (R.marks 0) = c

theorem shared_table :
    entry (sheet 6 2 2) [0,2,2,0,0] {1,2} 2 ⟨5,{1,2},[1,2]⟩ ∧
    entry (sheet 6 3 3) [0,0,2,2,0] {2,3} 2 ⟨5,{1,2},[2,1]⟩ ∧
    entry (sheet 6 2 3) [0,1,2,1,0] {1,2,3} 3 ⟨6,{1,2,3},[1,1]⟩ ∧
    entry (sheet 6 3 2) [0,1,2,1,0] {1,2,3} 3 ⟨6,{1,2,3},[1,1]⟩ := by
  unfold entry histogram
  simp only [(sheet_zeros (x := 2) (y := 2) (by decide) (by decide)).1,
    (sheet_zeros (x := 2) (y := 2) (by decide) (by decide)).2.1,
    (sheet_zeros (x := 3) (y := 3) (by decide) (by decide)).1,
    (sheet_zeros (x := 3) (y := 3) (by decide) (by decide)).2.1,
    (sheet_zeros (x := 2) (y := 3) (by decide) (by decide)).1,
    (sheet_zeros (x := 2) (y := 3) (by decide) (by decide)).2.1,
    (sheet_zeros (x := 3) (y := 2) (by decide) (by decide)).1,
    (sheet_zeros (x := 3) (y := 2) (by decide) (by decide)).2.1]
  repeat' apply And.intro
  all_goals decide

/-- The first gap starts at 0, the second at 3 in the reduced board. -/
theorem shared_expansions :
    (sheet 5 2 2).ZeroCol 0 3 ∧ (sheet 5 2 2).ZeroCol 0 0 ∧
    (sheet 5 2 2).stretch 3 = sheet 6 2 2 ∧
    (sheet 5 2 2).stretch 0 = sheet 6 3 3 := by
  simp only [Rep.zeroCol_iff]
  refine ⟨by decide, by decide, ?_, ?_⟩
  · suffices h : Horizontal.expand 5 3 (sheet 5 2 2).extra = (sheet 6 2 2).extra from
      congrArg (Rep.mk ⟨2,6,∅⟩) h
    ext ⟨j,z⟩
    rw [Horizontal.mem_expand (by decide), sheet_mem, sheet_mem, Horizontal.pull]
    split_ifs <;> omega
  · suffices h : Horizontal.expand 5 0 (sheet 5 2 2).extra = (sheet 6 3 3).extra from
      congrArg (Rep.mk ⟨2,6,∅⟩) h
    ext ⟨j,z⟩
    rw [Horizontal.mem_expand (by decide), sheet_mem, sheet_mem, Horizontal.pull]
    split_ifs <;> omega

theorem shared_only (i : ℕ) :
    (sheet 5 2 2).ZeroCol 0 i ↔ i = 0 ∨ i = 3 := by
  have m : (sheet 5 2 2).marks 0 = {1,2} := by decide
  rw [Rep.zeroCol_iff,m]
  change i+1 < 5 ∧ i ∉ ({1,2} : Finset ℕ) ↔ _
  simp only [mem_insert, mem_singleton]
  omega

/-- Width increases from five to six. The one lawful duplication must be
at the same column on both rows. Return to the original labelled sets. -/
theorem shared_exact {x y : ℕ} (hx : x ∈ Icc 2 3) (hy : y ∈ Icc 2 3) :
    (∃ i, (sheet 5 2 2).ZeroCol 0 i ∧
      decode 12 ((sheet 5 2 2).stretch i).extra = twelve x y) ↔ x = y := by
  rw [mem_Icc] at hx hy
  obtain ⟨a,b,e,f⟩ := shared_expansions
  constructor
  · rintro ⟨i,hi,he⟩
    rcases (shared_only i).mp hi with rfl|rfl
    · rw [f] at he
      have := twelve_injective (x := 3) (y := 3) (u := x) (v := y)
        (by decide) (by decide) (by omega) (by omega) he
      omega
    · rw [e] at he
      have := twelve_injective (x := 2) (y := 2) (u := x) (v := y)
        (by decide) (by decide) (by omega) (by omega) he
      omega
  · rintro rfl
    rcases (show x = 2 ∨ x = 3 by omega) with rfl|rfl
    · exact ⟨3,a,by rw [e]; rfl⟩
    · exact ⟨0,b,by rw [f]; rfl⟩

theorem separate_count :
    ((Icc 2 3 ×ˢ Icc 2 3).image (fun p : ℕ × ℕ => twelve p.1 p.2)).card = 4 := by
  rw [card_image_of_injOn]
  · decide
  · rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv e
    simp only [Finset.mem_coe,mem_product,mem_Icc] at hxy huv
    exact Prod.ext_iff.mpr (twelve_injective (by omega) (by omega) (by omega) (by omega) e)

theorem shared_reduction :
    (sheet 6 2 2).contract 3 = sheet 5 2 2 ∧
    (sheet 6 3 3).contract 0 = sheet 5 2 2 := by
  rw [← shared_expansions.2.2.1, ← shared_expansions.2.2.2,
    Rep.contract_stretch (by decide), Rep.contract_stretch (by decide)]
  exact ⟨rfl, rfl⟩

set_option maxRecDepth 4096 in
theorem retained :
    sheet 5 2 2 ∈ representatives 2 0 ∧
    sheet 6 2 3 ∈ representatives 2 0 ∧ sheet 6 3 2 ∈ representatives 2 0 := by
  simp only [mem_representatives, Layout.mem_enumerate]
  repeat' apply And.intro
  all_goals decide

theorem keys :
    (sheet 5 2 2).key 0 = ⟨2,0,2,2⟩ ∧
    (sheet 6 2 3).key 0 = ⟨2,0,3,2⟩ ∧ (sheet 6 3 2).key 0 = ⟨2,0,3,2⟩ := by
  exact ⟨by decide, by decide, by decide⟩

theorem weights :
    raw 0 3 ((sheet 5 2 2).key 0) = P 0 0 * P 3 2 ∧ P 0 0 * P 3 2 = 2 ∧
    raw 0 3 ((sheet 6 2 3).key 0) = 1 ∧ raw 0 3 ((sheet 6 3 2).key 0) = 1 := by
  rw [keys.1, keys.2.1, keys.2.2]
  decide

theorem mixed_distinct :
    sheet 6 2 3 ≠ sheet 6 3 2 ∧ twelve 2 3 ≠ twelve 3 2 := by
  have ne : (sheet 6 2 3).extra ≠ (sheet 6 3 2).extra := by
    intro e
    have h : (0,2) ∈ (sheet 6 3 2).extra := by decide
    rw [← e, sheet_mem] at h
    omega
  exact ⟨fun e => ne (congrArg Rep.extra e),
    fun e => ne (decode_inj (n := 12) (d := 2) (by decide)
      (sheet_legal (by decide) (by decide)) (sheet_legal (by decide) (by decide)) e)⟩

theorem multiplicity (A : Finset Rep) (h23 : sheet 6 2 3 ∈ A) (h32 : sheet 6 3 2 ∈ A) :
    2 ≤ (A.filter (fun R => R.key 0 = ⟨2,0,3,2⟩)).card := by
  have sub : {sheet 6 2 3, sheet 6 3 2} ⊆ A.filter (fun R => R.key 0 = ⟨2,0,3,2⟩) := by
    intro R hR
    rcases mem_insert.mp hR with rfl | hR
    · exact mem_filter.mpr ⟨h23, keys.2.1⟩
    · obtain rfl := mem_singleton.mp hR
      exact mem_filter.mpr ⟨h32, keys.2.2⟩
  simpa only [card_insert_of_notMem (mt mem_singleton.mp mixed_distinct.1), card_singleton]
    using card_le_card sub

theorem paper_multiplicity :
    2 ≤ ((paper 2 0).filter (fun R => R.key 0 = ⟨2,0,3,2⟩)).card := by
  rw [paper, if_pos rfl]
  have add (A B : Finset Rep) (h : sheet 6 2 3 ∈ A ∧ sheet 6 3 2 ∈ A) :
      2 ≤ ((A ∪ B).filter (fun R => R.key 0 = ⟨2,0,3,2⟩)).card :=
    multiplicity (A ∪ B) (mem_union_left _ h.1) (mem_union_left _ h.2)
  exact add (representatives 2 0) ((representatives 2 0).image prepend) retained.2

theorem independent_lengths :
    lists 3 2 = {[1,2],[2,1]} ∧ (lists 3 2 ×ˢ lists 3 2).card = 4 := by
  have h : ({[1,2],[2,1]} : Finset (List ℕ)) ⊆ lists 3 2 := by
    intro l hl
    rw [(lists_spec 3 2 l).1]
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl <;> decide
  have c : (lists 3 2).card = 2 := (lists_spec 3 2 []).2.trans (by decide)
  exact ⟨(eq_of_subset_of_card_le h (by rw [c]; decide)).symm,
    by rw [card_product, c]⟩

theorem shared_lists :
    expansions 0 3 ((sheet 5 2 2).key 0) = {([], [1,2]), ([], [2,1])} := by
  rw [keys.1, expansions]
  change lists 0 0 ×ˢ lists 3 2 = _
  rw [independent_lengths.1]
  have e : lists 0 0 = {[]} := by
    have hs : ({[]} : Finset (List ℕ)) ⊆ lists 0 0 :=
      singleton_subset_iff.mpr ((lists_spec 0 0 []).1.mpr (by decide))
    exact (eq_of_subset_of_card_le hs (by rw [(lists_spec _ _ []).2]; decide)).symm
  rw [e]
  decide

end P66.Cases

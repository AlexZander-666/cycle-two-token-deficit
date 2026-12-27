import Representative
import Stretch

/-! Order-preserving compression of the ordinary full pairs. No X contents are recorded. -/
namespace P66.LayoutRun
open Finset Runs

inductive Tag where
  | L | U | X
  deriving DecidableEq, Repr
open Tag

def full : Tag → Bool
  | X => false
  | L => true
  | U => true

def good : List Tag → Prop
  | [] => True
  | x :: xs => (x = U → xs.head? ≠ some L) ∧ good xs

def shift (s : Finset ℕ) := s.image (fun i ↦ i + 2)

def rows : List Tag → Finset ℕ
  | [] => ∅
  | L :: xs => insert 0 (shift (rows xs))
  | U :: xs => insert 1 (shift (rows xs))
  | X :: xs => shift (rows xs)

def layout (k : ℕ) (xs : List Tag) : Layout := ⟨xs.length, k, rows xs⟩

def tags (F : Layout) := (List.range F.m).map fun i ↦
  if 2 * i ∈ F.full then L else if 2 * i + 1 ∈ F.full then U else X

def singles (F : Layout) : Prop :=
  ∀ i ∈ range F.m, 2 * i ∈ F.full → 2 * i + 1 ∉ F.full

theorem shift_iff (s : Finset ℕ) (i : ℕ) :
    i ∈ shift s ↔ ∃ t ∈ s, t + 2 = i := mem_image

@[simp] theorem shift_zero (s : Finset ℕ) : 0 ∉ shift s := by simp [shift_iff]
@[simp] theorem shift_one (s : Finset ℕ) : 1 ∉ shift s := by simp [shift_iff]
@[simp] theorem shift_two (s : Finset ℕ) (i : ℕ) : i + 2 ∈ shift s ↔ i ∈ s := by
  simp [shift_iff]

@[simp] theorem shift_card (s : Finset ℕ) : (shift s).card = s.card :=
  card_image_of_injective _ (fun _ _ h ↦ Nat.add_right_cancel h)

theorem rows_card (xs : List Tag) : (rows xs).card = (xs.filter full).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [rows, List.filter_cons, full, card_insert_of_notMem, ih]

theorem rows_sub (xs : List Tag) : rows xs ⊆ range (2 * xs.length) := by
  induction xs with
  | nil => simp [rows]
  | cons x xs ih =>
    intro i hi
    have hh : i ∈ shift (rows xs) → i < 2 * (xs.length + 1) := by
      intro h
      obtain ⟨t, ht, rfl⟩ := (shift_iff _ _).mp h
      have := mem_range.mp (ih ht)
      omega
    rw [mem_range, List.length_cons]
    cases x <;> simp only [rows, mem_insert] at hi
    · rcases hi with rfl | h
      · omega
      · exact hh h
    · rcases hi with rfl | h
      · omega
      · exact hh h
    · exact hh hi

theorem rows_lo (xs : List Tag) (i : ℕ) : 2 * i ∈ rows xs ↔ xs[i]? = some L := by
  induction xs generalizing i with
  | nil => simp [rows]
  | cons x xs ih =>
    cases i with
    | zero => cases x <;> simp [rows]
    | succ i =>
      cases x <;> simp [rows, Nat.mul_succ, ih]

theorem rows_hi (xs : List Tag) (i : ℕ) : 2 * i + 1 ∈ rows xs ↔ xs[i]? = some U := by
  induction xs generalizing i with
  | nil => simp [rows]
  | cons x xs ih =>
    cases i with
    | zero => cases x <;> simp [rows]
    | succ i =>
      have hh : 2 * (i + 1) + 1 = (2 * i + 1) + 2 := by omega
      cases x <;> simp [rows, hh, ih]

theorem layout_singles (k : ℕ) (xs : List Tag) : singles (layout k xs) := by
  simp only [singles, layout, rows_lo, rows_hi]
  intro i _ h h'
  rw [h] at h'
  contradiction

@[simp] theorem tags_length (F : Layout) : (tags F).length = F.m := by simp [tags]

theorem tags_get (F : Layout) {i : ℕ} (hi : i < F.m) :
    (tags F)[i]? = some (if 2 * i ∈ F.full then L else if 2 * i + 1 ∈ F.full then U else X) := by
  rw [List.getElem?_eq_getElem (by simpa using hi : i < (tags F).length)]
  simp [tags]

@[simp] theorem tags_layout (k : ℕ) (xs : List Tag) : tags (layout k xs) = xs := by
  apply List.ext_getElem?
  intro i
  by_cases h : i < xs.length
  · rw [tags_get _ h]
    simp only [layout, rows_lo, rows_hi, List.getElem?_eq_getElem h]
    cases xs[i] <;> simp
  · rw [List.getElem?_eq_none (by simpa [layout] using Nat.le_of_not_lt h),
        List.getElem?_eq_none (Nat.le_of_not_lt h)]

theorem layout_tags {F : Layout} (hs : F.full ⊆ range (2 * F.m)) (hd : singles F) :
    layout F.k (tags F) = F := by
  have he : rows (tags F) = F.full := by
    ext z
    by_cases h : z < 2 * F.m
    · let i := z / 2
      have hi : i < F.m := by unfold i; omega
      have hh := hd i (mem_range.mpr hi)
      have hz : z = 2 * i ∨ z = 2 * i + 1 := by unfold i; omega
      rcases hz with hz | hz
      · rw [hz, rows_lo, tags_get _ hi]
        split_ifs <;> simp_all
      · rw [hz, rows_hi, tags_get _ hi]
        split_ifs <;> simp_all
    · have h1 : z ∉ rows (tags F) := fun e ↦ h (by
        simpa using rows_sub (tags F) e)
      have h2 : z ∉ F.full := fun e ↦ h (mem_range.mp (hs e))
      exact iff_of_false h1 h2
  rw [layout, tags_length, he]

def pairOK (x y : Option Tag) : Prop :=
  (x = some L → y ≠ some L) ∧ (x = some U → y ≠ some L ∧ y ≠ some U)

theorem pairOK_iff (xs : List Tag) :
    (∀ i, pairOK xs[i]? xs[i+1]?) ↔ good xs ∧ reduced full xs := by
  induction xs with
  | nil => simp [pairOK, good, reduced]
  | cons x xs ih =>
    rw [show (∀ i, pairOK (x :: xs)[i]? (x :: xs)[i+1]?) ↔
        (pairOK (some x) xs.head? ∧ ∀ i, pairOK xs[i]? xs[i+1]?) from by
          constructor
          · intro h
            exact ⟨by simpa [List.head?_eq_getElem?] using h 0, fun i ↦ h (i + 1)⟩
          · rintro ⟨h1, h2⟩ (_ | i)
            · simpa [List.head?_eq_getElem?] using h1
            · exact h2 i]
    rw [ih, good, reduced]
    cases x <;> simp [pairOK, full] <;> tauto

theorem local_iff (k : ℕ) (xs : List Tag) :
    (∀ i ∈ range ((layout k xs).m - 1),
      (2 * i ∈ (layout k xs).full → 2 * i + 2 ∉ (layout k xs).full) ∧
      (2 * i + 1 ∈ (layout k xs).full → (layout k xs).isX (i + 1))) ↔
    good xs ∧ reduced full xs := by
  rw [← pairOK_iff]
  simp only [layout, Layout.isX, mem_range, rows_lo, rows_hi, ← Nat.mul_succ]
  constructor
  · intro h i
    by_cases hi : i < xs.length - 1
    · exact h i hi
    · rw [List.getElem?_eq_none (show xs.length ≤ i + 1 by omega)]
      simp [pairOK]
  · exact fun h i _ ↦ h i

def numX (xs : List Tag) : ℕ := xs.length - (xs.filter full).length

theorem layout_numX (k : ℕ) (xs : List Tag) : (layout k xs).numX = numX xs := by
  simp [layout, Layout.numX, numX, rows_card]

theorem pattern_iff (d a k : ℕ) (xs : List Tag) :
    (layout k xs).pattern d a ↔ (a = 0 → xs.head? ≠ some L) ∧
      (a = 1 → 0 < xs.length) ∧ numX xs ≤ d ∧ good xs ∧ reduced full xs := by
  have h0 : 0 ∈ rows xs ↔ xs.head? = some L := by
    simpa [List.head?_eq_getElem?] using rows_lo xs 0
  unfold Layout.pattern
  have hs := layout_singles k xs
  unfold singles at hs
  rw [local_iff, and_iff_right hs, layout_numX]
  simp only [layout, h0]

def bonus (xs : List Tag) : ℕ :=
  match xs.head? with
  | some L => 2
  | some U => 1
  | _ => 0

theorem full_bound_aux (xs : List Tag) (hg : good xs) (hr : reduced full xs) :
    (xs.filter full).length ≤ 2 * numX xs + bonus xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [good] at hg
    rw [reduced] at hr
    specialize ih hg.2 hr.2
    have hle := List.length_filter_le full xs
    unfold numX bonus at ih ⊢
    cases x <;> cases h : xs.head? with
    | none => simp [List.filter_cons, full, h] at ih hg hr ⊢; omega
    | some y => cases y <;> simp [List.filter_cons, full, h] at ih hg hr ⊢ <;> omega

theorem full_bound (xs : List Tag) {a : ℕ} (hg : good xs) (hr : reduced full xs)
    (h0 : a = 0 → xs.head? ≠ some L) :
    (xs.filter full).length ≤ 2 * numX xs + (if a = 0 then 1 else 2) := by
  apply (full_bound_aux xs hg hr).trans
  apply Nat.add_le_add_left
  unfold bonus
  cases h : xs.head? with
  | none => simp
  | some y => cases y <;> by_cases ha : a = 0 <;> simp_all

theorem layout_full_bound {F : Layout} {a d : ℕ}
    (hs : F.full ⊆ range (2 * F.m)) (hp : F.pattern d a) :
    F.full.card ≤ 2 * F.numX + (if a = 0 then 1 else 2) := by
  have he := layout_tags hs hp.2.2.2.1
  have hh := (pattern_iff d a F.k (tags F)).mp (by rw [he]; exact hp)
  rw [← he, layout_numX]
  simp only [layout, rows_card]
  exact full_bound _ hh.2.2.2.1 hh.2.2.2.2 hh.1

/-- Repeated copies of one letter have the same first letter and the same UL check. -/
theorem decode_head (rs : List (Tag × ℕ)) :
    (decode rs).head? = (rs.map Prod.fst).head? := by
  cases rs with
  | nil => rfl
  | cons r rs => obtain ⟨x,t⟩ := r; rfl

theorem decode_good (rs : List (Tag × ℕ)) :
    good (decode rs) ↔ good (rs.map Prod.fst) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨x,t⟩ := r
    induction t with
    | zero =>
      change good (x :: decode rs) ↔ good (x :: rs.map Prod.fst)
      rw [good, good, decode_head, ih]
    | succ t hit =>
      change good (x :: decode ((x,t) :: rs)) ↔ _
      rw [good, hit, and_iff_right]
      · rfl
      intro h
      subst x
      exact fun e ↦ by cases e

theorem numX_cons (x : Tag) (xs : List Tag) :
    numX (x :: xs) = numX xs + if full x then 0 else 1 := by
  have := List.length_filter_le full xs
  simp only [numX, List.filter_cons, List.length_cons]
  split
  · rw [List.length_cons]; omega
  · omega

theorem decode_numX (rs : List (Tag × ℕ)) (h : normal full rs) :
    numX (decode rs) = numX (rs.map Prod.fst) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨x,t⟩ := r
    rw [normal] at h
    specialize ih h.2.2
    induction t with
    | zero =>
      change numX (x :: decode rs) = numX (x :: rs.map Prod.fst)
      rw [numX_cons, numX_cons, ih]
    | succ t hit =>
      have hf := h.1.resolve_left (Nat.succ_ne_zero _)
      change numX (x :: decode ((x,t) :: rs)) = _
      rw [numX_cons, hit ⟨Or.inr hf, h.2⟩, if_pos hf, Nat.add_zero]
      rfl

theorem stretch_good (xs : List Tag) (ts : List ℕ) :
    good (stretch full xs ts) ↔ good xs := by
  rw [stretch, decode_good, letters_attach]

theorem stretch_head (xs : List Tag) (ts : List ℕ) :
    (stretch full xs ts).head? = xs.head? := by
  rw [stretch, decode_head, letters_attach]

theorem stretch_numX {xs : List Tag} (hr : reduced full xs) (ts : List ℕ) :
    numX (stretch full xs ts) = numX xs := by
  rw [stretch, decode_numX _ (attach_normal full hr ts), letters_attach]

/-- 'initial' is the actual length of the deleted L run and may be zero. -/
structure Code where
  body : List Tag
  initial : ℕ
  lens : List ℕ
  deriving DecidableEq, Repr

def Code.letters (c : Code) := if c.initial = 0 then c.body else L :: c.body

def Code.sizes (c : Code) := if c.initial = 0 then c.lens else c.initial :: c.lens

def Code.valid (a : ℕ) (c : Code) : Prop :=
  (a ≠ 0 → c.initial = 0) ∧ (a = 0 → c.body.head? ≠ some L) ∧
    reduced full c.body ∧ fits full c.body c.lens

def strip (a : ℕ) (xs : List Tag) (ts : List ℕ) : Code :=
  if a = 0 ∧ xs.head? = some L then ⟨xs.tail, ts.headD 0, ts.tail⟩ else ⟨xs, 0, ts⟩

def compress (a : ℕ) (xs : List Tag) :=
  strip a (skeleton full xs) (lengths full xs)

def expand (c : Code) := stretch full c.letters c.sizes

theorem strip_spec (a : ℕ) (xs : List Tag) (ts : List ℕ)
    (hr : reduced full xs) (hf : fits full xs ts) :
    (strip a xs ts).valid a ∧ (strip a xs ts).letters = xs ∧ (strip a xs ts).sizes = ts := by
  rw [strip]
  split
  · rename_i h
    obtain ⟨rfl, h⟩ := h
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have he : x = L := Option.some.inj h
      subst x
      cases ts with
      | nil => simp [fits, List.filter_cons, full] at hf
      | cons t ts =>
        simp [fits, List.filter_cons, full] at hf
        have ht := Nat.ne_of_gt hf.2.1
        rw [reduced] at hr
        simp [Code.valid, Code.letters, Code.sizes, ht]
        exact ⟨hr.1 rfl, hr.2, hf.1, hf.2.2⟩
  · rename_i h
    exact ⟨⟨fun _ ↦ rfl, fun ha hl ↦ h ⟨ha,hl⟩, hr, hf⟩, rfl, rfl⟩

theorem Code.restore {a : ℕ} {c : Code} (h : c.valid a) :
    reduced full c.letters ∧ fits full c.letters c.sizes ∧ strip a c.letters c.sizes = c := by
  obtain ⟨h1, h2, hr, hf⟩ := h
  by_cases e : c.initial = 0
  · have hn : ¬(a = 0 ∧ c.body.head? = some L) := fun p ↦ h2 p.1 p.2
    simp only [Code.letters, Code.sizes, e, if_true, strip, if_neg hn]
    exact ⟨hr, hf, by rw [← e]⟩
  · have ha : a = 0 := by by_contra h; exact e (h1 h)
    have ht : 0 < c.initial := Nat.pos_of_ne_zero e
    simp [Code.letters, Code.sizes, e, reduced, full, fits, List.filter_cons, strip, ha]
    exact ⟨⟨h2 ha, hr⟩, hf.1, ht, hf.2⟩

theorem compress_valid (a : ℕ) (xs : List Tag) : (compress a xs).valid a :=
  (strip_spec a _ _ (skeleton_reduced full xs) (lengths_fit full xs)).1

theorem expand_compress (a : ℕ) (xs : List Tag) : expand (compress a xs) = xs := by
  obtain ⟨_, he, hs⟩ := strip_spec a _ _ (skeleton_reduced full xs) (lengths_fit full xs)
  rw [expand, compress, he, hs, stretch_reduction]

theorem compress_expand {a : ℕ} {c : Code} (h : c.valid a) : compress a (expand c) = c := by
  obtain ⟨hr, hf, he⟩ := Code.restore h
  obtain ⟨h1, h2⟩ := reduction_stretch full hr hf
  rw [compress, expand, h1, h2, he]

theorem expand_good (c : Code) : good (expand c) ↔ good c.body := by
  rw [expand, stretch_good, Code.letters]
  split
  · rfl
  · simp [good]

theorem expand_numX {a : ℕ} {c : Code} (h : c.valid a) :
    numX (expand c) = numX c.body := by
  rw [expand, stretch_numX (Code.restore h).1, Code.letters]
  split
  · rfl
  · rw [numX_cons]; rfl

theorem expand_pos {a : ℕ} {c : Code} (h : c.valid a) (ha : a = 1) :
    0 < (expand c).length ↔ 0 < c.body.length := by
  have he : (expand c).head? = c.body.head? := by
    rw [expand, stretch_head, Code.letters, if_pos (h.1 (by omega))]
  rw [List.length_pos_iff, List.length_pos_iff, ne_eq, ne_eq, ← List.head?_eq_none_iff,
    ← List.head?_eq_none_iff, he]

theorem expand_length {a : ℕ} {c : Code} (h : c.valid a) :
    (expand c).length = numX c.body + c.initial + c.lens.sum := by
  obtain ⟨hr, hf, _⟩ := Code.restore h
  have hh := stretch_length full hr hf
  have hn := expand_numX h
  have he : c.sizes.sum = c.initial + c.lens.sum := by
    unfold Code.sizes
    split
    · simp [‹c.initial = 0›]
    · rfl
  rw [he, ← show expand c = stretch full c.letters c.sizes from rfl, hf.1] at hh
  have hnx : numX c.letters = numX c.body := (stretch_numX hr _).symm.trans hn
  unfold numX at hnx ⊢
  have := List.length_filter_le full c.letters
  omega

theorem compress_good (a : ℕ) (xs : List Tag) :
    good (compress a xs).body ↔ good xs := by
  rw [← expand_good, expand_compress]

theorem compress_numX (a : ℕ) (xs : List Tag) : numX (compress a xs).body = numX xs := by
  rw [← expand_numX (compress_valid a xs), expand_compress]

theorem compress_length (a : ℕ) (xs : List Tag) :
    xs.length = numX xs + (compress a xs).initial + (compress a xs).lens.sum := by
  have h := expand_length (compress_valid a xs)
  rwa [expand_compress, compress_numX] at h

theorem compress_enumerate {a d k : ℕ} {xs : List Tag} (hk : 1 ≤ k) (hK : k ≤ 4 * d + 4)
    (hg : good xs) (hd : numX xs ≤ d) (hp : a = 1 → 0 < xs.length) :
    layout k (compress a xs).body ∈ Layout.enumerate d a := by
  have h := compress_valid a xs
  have hg' := (compress_good a xs).mpr hg
  have hd' : numX (compress a xs).body ≤ d := by rwa [compress_numX]
  have hp' (ha : a = 1) : 0 < (compress a xs).body.length :=
    (expand_pos h ha).mp (by rw [expand_compress]; exact hp ha)
  have hb := full_bound _ hg' h.2.2.1 h.2.1
  refine Layout.mem_enumerate.mpr ⟨?_, hk, hK, rows_sub _,
    (pattern_iff _ _ _ _).mpr ⟨h.2.1, hp', hd', hg', h.2.2.1⟩⟩
  simp only [layout]
  unfold numX at hd' hb
  split at hb <;> omega

def noUL (F : Layout) : Prop :=
  ∀ i ∈ range (F.m - 1), 2 * i + 1 ∈ F.full → 2 * i + 2 ∉ F.full

theorem good_iff (xs : List Tag) :
    (∀ i, xs[i]? = some U → xs[i+1]? ≠ some L) ↔ good xs := by
  induction xs with
  | nil => simp [good]
  | cons x xs ih =>
    rw [good, ← ih]
    constructor
    · intro h
      exact ⟨by simpa [List.head?_eq_getElem?] using h 0, fun i ↦ h (i + 1)⟩
    · rintro ⟨h1, h2⟩ (_ | i)
      · simpa [List.head?_eq_getElem?] using h1
      · exact h2 i

theorem noUL_layout (k : ℕ) (xs : List Tag) : noUL (layout k xs) ↔ good xs := by
  rw [← good_iff]
  simp only [noUL, layout, rows_hi, ← Nat.mul_succ, rows_lo, mem_range]
  constructor
  · intro h i
    by_cases hi : i < xs.length - 1
    · exact h i hi
    · rw [List.getElem?_eq_none (show xs.length ≤ i + 1 by omega)]
      simp
  · exact fun h i _ ↦ h i

theorem tags_numX {F : Layout} (hs : F.full ⊆ range (2 * F.m)) (hd : singles F) :
    numX (tags F) = F.numX := by
  rw [← layout_numX F.k, layout_tags hs hd]

theorem tags_full {F : Layout} (hs : F.full ⊆ range (2 * F.m)) (hd : singles F) :
    ((tags F).filter full).length = F.full.card := by
  rw [← rows_card]
  exact congrArg (fun G ↦ G.full.card) (layout_tags hs hd)

theorem tags_good {F : Layout} (hs : F.full ⊆ range (2 * F.m)) (hd : singles F) :
    good (tags F) ↔ noUL F := by
  rw [← noUL_layout F.k, layout_tags hs hd]

instance (F : Layout) : Decidable (singles F) := by unfold singles; infer_instance
instance (F : Layout) : Decidable (noUL F) := by unfold noUL; infer_instance

def allLayouts (d a m k : ℕ) : Finset Layout :=
  ((range (2 * m)).powerset.image (Layout.mk m k)).filter fun F ↦
    singles F ∧ noUL F ∧ F.numX ≤ d ∧ (a = 1 → 0 < m)

def bodies (d a k : ℕ) : Finset Layout :=
  (range (3 * d + 3)).biUnion fun m ↦
    ((range (2 * m)).powerset.image (Layout.mk m k)).filter fun F ↦ F.pattern d a

variable {a d m k K : ℕ} {F : Layout}

theorem mem_allLayouts : F ∈ allLayouts d a m k ↔
    F.m = m ∧ F.k = k ∧ F.full ⊆ range (2*m) ∧ singles F ∧
    noUL F ∧ F.numX ≤ d ∧ (a = 1 → 0 < m) := by
  rw [allLayouts, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, h⟩
    exact ⟨rfl, rfl, mem_powerset.mp hf, h⟩
  · rintro ⟨rfl,rfl,hf,h⟩
    exact ⟨⟨F.full, mem_powerset.mpr hf, rfl⟩, h⟩

theorem mem_bodies : F ∈ bodies d a k ↔
    F.k = k ∧ F.m ≤ 3*d + 2 ∧ F.full ⊆ range (2*F.m) ∧ F.pattern d a := by
  rw [bodies, mem_biUnion]
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨hm,hp⟩ := mem_filter.mp h
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hm
    exact ⟨rfl, Nat.le_of_lt_succ (mem_range.mp ht), mem_powerset.mp hf, hp⟩
  · rintro ⟨rfl,hm,hf,hp⟩
    exact ⟨F.m, mem_range.mpr (Nat.lt_succ_of_le hm), mem_filter.mpr
      ⟨mem_image.mpr ⟨F.full, mem_powerset.mpr hf, rfl⟩, hp⟩⟩

end P66.LayoutRun

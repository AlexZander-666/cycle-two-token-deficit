import P66Boundary

/-! Pointwise version of Proposition 4.1. We keep the initial L in the
unpaired run word. Only a repeated full tag or a false nonfinal column
can be duplicated. Both axes use the same ordered recursion. -/
noncomputable section
namespace P66.PaperInverse
open Finset LayoutRun Runs Revision
variable {n d a m k : ℕ}
abbrev Bits := Finset (ℕ × ℕ)

section Ordered
variable {α : Type} [DecidableEq α] (free : α → Bool) (E : List α → List α → Type)
  (unit : ∀ u, E u u) (join : ∀ {u v w}, E u v → E v w → E u w)
  (step : ∀ (u v : List α) (x : α), free x = true →
    E (u ++ x :: v) (u ++ x :: x :: v))

include step unit join in
def copies (u v : List α) (x : α) (t : ℕ) (ht : t = 0 ∨ free x = true) :
    E (u ++ x :: v) (u ++ (List.replicate (t+1) x ++ v)) := by
  induction t with
  | zero => exact unit _
  | succ t ih =>
    have hx := ht.resolve_left (Nat.succ_ne_zero _)
    exact join (ih (.inr hx)) (step u (List.replicate t x ++ v) x hx)

-- First extend the current letter, then recurse past the *expanded* prefix.
include step unit join in
def ordered (rs : List (α × ℕ)) (hn : normal free rs) (u : List α) :
    E (u ++ rs.map Prod.fst) (u ++ decode rs) := by
  induction rs generalizing u with
  | nil => exact unit _
  | cons r rs ih =>
    obtain ⟨x,t⟩ := r
    rw [normal] at hn
    have tail := ih hn.2.2 (u ++ List.replicate (t+1) x)
    rw [List.append_assoc, List.append_assoc] at tail
    exact join (copies free E unit join step u (rs.map Prod.fst) x t hn.1) tail

include step unit join in
def orderedLift (xs : List α) : E (skeleton free xs) xs := by
  have h := ordered free E unit join step _ (normal_encode free xs) []
  rw [decode_encode, List.nil_append, List.nil_append] at h
  exact h
end Ordered

def unshift (c : ℕ) (z : ℕ × ℕ) :=
  (if z.1 < c then z.1 else z.1 - 2, z.2)

theorem unmap (c : ℕ) (B : Bits) :
    (B.map (Vertical.cellEmb c)).image (unshift c) = B := by
  have h : unshift c ∘ Vertical.cellEmb c = id := by
    funext z
    change (if Vertical.shift c z.1 < c then Vertical.shift c z.1
      else Vertical.shift c z.1 - 2, z.2) = z
    unfold Vertical.shift
    apply Prod.ext
    · dsimp only
      split_ifs <;> omega
    · rfl
  rw [map_eq_image, image_image, h, image_id]

def liftRows {s t : Finset Bits} (c : ℕ)
    (h : t = s.image (Finset.map (Vertical.cellEmb c))) : ↥s ≃ ↥t where
  toFun b := ⟨_, h.symm ▸ mem_image_of_mem _ b.property⟩
  invFun b := ⟨b.val.image (unshift c), by
    obtain ⟨B,hB⟩ := b
    rw [h] at hB
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hB
    exact (unmap c C).symm ▸ hC⟩
  left_inv b := Subtype.ext (unmap c b.val)
  right_inv b := by
    obtain ⟨B,hB⟩ := b
    rw [h] at hB
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hB
    exact Subtype.ext (congrArg (Finset.map _) (unmap c C))

abbrev VF (d a k : ℕ) (xs : List Tag) := ↥(fiber d a (layout k xs))

def rowStep (d a k : ℕ) (u v : List Tag) (x : Tag) (hx : full x = true) :
    VF d a k (u ++ x :: v) ≃ VF d a k (u ++ x :: x :: v) := by
  apply liftRows (2*u.length)
  obtain ⟨b, hb, rfl⟩ : ∃ b ≤ 1, x = side b := by
    cases x
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · contradiction
  rw [← insert_layout k u (side b :: v) hb]
  apply Vertical.fiber_image hb
  · simp only [Layout.longRows, layout, List.length_append, List.length_cons]
    omega
  · right
    refine ⟨by simp [layout], (rows_side _ _ _ hb).mpr ?_⟩
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl

-- A full insertion never changes the support from which gaps are read.
theorem insert_marks (a : ℕ) (R : Rep) {i b : ℕ} (hi : i ≤ R.shape.m) (hb : b ≤ 1) :
    (Vertical.ins R i b).marks a = R.marks a := by
  let S := Vertical.ins R i b
  have below (t : ℕ) (ht : t < i) (x : ℕ) :
      ((2*t,x) ∈ S.bits a ↔ (2*t,x) ∈ R.bits a) ∧
      ((2*t+1,x) ∈ S.bits a ↔ (2*t+1,x) ∈ R.bits a) :=
    ⟨Vertical.below (by omega : 2*t < 2*i),Vertical.below (by omega : 2*t+1 < 2*i)⟩
  have above (t : ℕ) (ht : i ≤ t) (x : ℕ) :
      ((2*(t+1),x) ∈ S.bits a ↔ (2*t,x) ∈ R.bits a) ∧
      ((2*(t+1)+1,x) ∈ S.bits a ↔ (2*t+1,x) ∈ R.bits a) := by
    rw [show 2*(t+1)+1 = 2*t+1+2 by omega,Nat.mul_succ]
    exact ⟨Vertical.above hb (by omega : 2*i ≤ 2*t),
      Vertical.above hb (by omega : 2*i ≤ 2*t+1)⟩
  have last (x : ℕ) := (above _ hi x).1
  have hm : S.shape.m = R.shape.m+1 := rfl
  have hk : S.shape.k = R.shape.k := rfl
  change S.marks a = _
  ext j
  rw [Rep.marks,Rep.marks,mem_filter,mem_filter,hk]
  apply and_congr_right
  intro hj
  rw [mem_range] at hj
  simp only [Rep.marked,hm,hk,last,mem_range]
  apply or_congr_left
  constructor
  · rintro ⟨t,ht,x,hx,e⟩
    rcases lt_trichotomy t i with h|rfl|h
    · refine ⟨t,by omega,x,hx,?_⟩
      simpa only [(below t h x).1,(below t h x).2,(below t h (x+1)).1] using e
    · simp only [mem_insert,mem_singleton] at hx
      have sel (y : ℕ) (hy : y < 2*R.shape.k) : (2*t+b,y) ∈ S.bits a :=
        (Vertical.inserted hb hb).mpr ⟨rfl,by unfold Layout.width; omega⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl|rfl
      · have h0 := sel x (by omega)
        have h1 := sel (x+1) (by omega)
        simp only [Nat.add_zero] at h0 h1
        simp [h0,h1] at e
      · have h0 := sel x (by omega)
        simp [h0] at e
    · obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      have hs : i ≤ s := by omega
      refine ⟨s,by omega,x,hx,?_⟩
      simpa only [(above s hs x).1,(above s hs x).2,(above s hs (x+1)).1] using e
  · rintro ⟨t,ht,x,hx,e⟩
    rcases lt_or_ge t i with h|h
    · refine ⟨t,by omega,x,hx,?_⟩
      simpa only [(below t h x).1,(below t h x).2,(below t h (x+1)).1] using e
    · refine ⟨t+1,by omega,x,hx,?_⟩
      simpa only [(above t h x).1,(above t h x).2,(above t h (x+1)).1] using e

abbrev MarkMove (d a k : ℕ) (u v : List Tag) :=
  {e : VF d a k u ≃ VF d a k v // ∀ B,
    (Rep.mk (layout k v) (e B).val).marks a = (Rep.mk (layout k u) B.val).marks a}

def markedStep (d a k : ℕ) (u v : List Tag) (x : Tag) (hx : full x = true) :
    MarkMove d a k (u ++ x :: v) (u ++ x :: x :: v) := by
  refine ⟨rowStep d a k u v x hx,fun B => ?_⟩
  change (Rep.mk (layout k (u ++ x :: x :: v))
    (B.val.map (Vertical.cellEmb (2*u.length)))).marks a = _
  obtain ⟨b,hb,rfl⟩ : ∃ b ≤ 1, x = side b := by
    cases x
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
    · contradiction
  rw [← insert_layout k u (side b :: v) hb]
  exact insert_marks a (Rep.mk (layout k (u ++ side b :: v)) B.val)
    (i := u.length) (by simp [layout]) hb

def rowLift (d a k : ℕ) (xs : List Tag) : MarkMove d a k (skeleton full xs) xs :=
  orderedLift full (MarkMove d a k) (fun _ => ⟨Equiv.refl _,fun _ => rfl⟩)
    (fun e f => ⟨e.val.trans f.val,fun B => (f.property (e.val B)).trans (e.property B)⟩)
    (markedStep d a k) xs

abbrev HF (d a : ℕ) (xs : List Tag) (k : ℕ) (M : Finset ℕ) :=
  ↥(Horizontal.fillings d a (layout k xs) M)

abbrev byWord (d a : ℕ) (xs : List Tag) (bs : List Bool) :=
  HF d a xs (bs.length+1) (Gap.collect bs)

def colStep (d : ℕ) (ha : a < 4) (xs : List Tag) (u v : List Bool)
    (x : Bool) (hx : Gap.free x = true) :
    byWord d a xs (u ++ x :: v) ≃ byWord d a xs (u ++ x :: x :: v) := by
  have h : x = false := by cases x <;> simp_all [Gap.free]
  subst x
  have hi : u.length ∉ Gap.collect (u ++ false :: v) := by simp [Gap.mem_collect]
  have hl : (u ++ false :: false :: v).length + 1 =
      (u ++ false :: v).length + 1 + 1 := by simp; omega
  unfold byWord
  rw [Gap.duplicate, hl]
  exact Horizontal.fillingsEquiv (F := layout ((u ++ false :: v).length+1) xs)
    d ha (by simp [layout]) hi

def colShort (d : ℕ) (ha : a < 4) (xs : List Tag) (hk : 1 ≤ k)
    (M : Finset ℕ) (hm : M ⊆ range (k-1)) :
    HF d a xs k M ≃ HF d a xs (Gap.compress k M).K (Gap.compress k M).M := by
  have h := orderedLift Gap.free (fun u v => byWord d a xs u ≃ byWord d a xs v)
    (fun _ => Equiv.refl _) (fun e f => e.trans f) (colStep d ha xs) (Gap.word k M)
  unfold byWord at h
  rw [Gap.word_length, Nat.sub_add_cancel hk, Gap.collect_word hm] at h
  exact h.symm


/- Both input and output carry actual extra cells. This extensionality
lemma avoids identifying two fibers merely because they have equal size. -/
theorem depExt {I X : Type} {P : I → X → Prop}
    {x y : Σ i : I, {b : X // P i b}}
    (h : x.1 = y.1) (e : x.2.val = y.2.val) : x = y := by
  obtain ⟨i,⟨b,hb⟩⟩ := x
  obtain ⟨j,⟨c,hc⟩⟩ := y
  change i = j at h
  change b = c at e
  subst j c
  rfl

def ok (d a : ℕ) (xs : List Tag) : Prop :=
  (a = 1 → 0 < xs.length) ∧ numX xs ≤ d ∧ good xs

abbrev Long (d a m : ℕ) :=
  {xs : List Tag // ok d a xs ∧ xs.length = m}

abbrev Short (d a m : ℕ) :=
  {z : List Tag × List ℕ // ok d a z.1 ∧ reduced full z.1 ∧
    fits full z.1 z.2 ∧ numX z.1 + z.2.sum = m}

theorem stretchOK {xs : List Tag} {ts : List ℕ} (hr : reduced full xs)
    (ht : fits full xs ts) :
    (ok d a (stretch full xs ts) ∧ (stretch full xs ts).length = m) ↔
      ok d a xs ∧ numX xs + ts.sum = m := by
  have hp : 0 < (stretch full xs ts).length ↔ 0 < xs.length := by
    rw [List.length_pos_iff, List.length_pos_iff, ne_eq, ne_eq,
        ← List.head?_eq_none_iff, ← List.head?_eq_none_iff, stretch_head]
  have hl : (stretch full xs ts).length = numX xs + ts.sum := by
    have hl := stretch_length full hr ht
    have := ht.1
    have := List.length_filter_le full xs
    unfold numX
    omega
  simp only [ok, hp, stretch_numX hr, stretch_good]
  rw [hl]

def rowIndex (d a m : ℕ) : Long d a m ≃ Short d a m where
  toFun x := ⟨(skeleton full x.val, lengths full x.val), by
    have hr := skeleton_reduced full x.val
    have ht := lengths_fit full x.val
    have h := (stretchOK (d := d) (a := a) (m := m) hr ht).mp
      (by rw [stretch_reduction]; exact x.property)
    exact ⟨h.1,hr,ht,h.2⟩⟩
  invFun z := ⟨stretch full z.val.1 z.val.2,
    (stretchOK z.property.2.1 z.property.2.2.1).mpr ⟨z.property.1,z.property.2.2.2⟩⟩
  left_inv x := Subtype.ext (stretch_reduction full x.val)
  right_inv z := by
    have h := reduction_stretch full z.property.2.1 z.property.2.2.1
    exact Subtype.ext (Prod.ext h.1 h.2)

abbrev Stage (n d : ℕ) :=
  Σ x : Long d (n%4) (actualLayout n).m, VF d (n%4) (n/2) x.val

def repOf (z : Stage n d) : Rep := ⟨layout (n/2) z.1.val, z.2.val⟩

theorem stageShape (z : Stage n d) : (repOf z).shape ∈ Classify.shapes n d := by
  obtain ⟨⟨hp,hx,hg⟩,hl⟩ := z.1.property
  refine mem_allLayouts.mpr ⟨hl,rfl,?_,layout_singles _ _,(noUL_layout _ _).mpr hg,?_,?_⟩
  · rw [← hl]
    exact rows_sub _
  · change (layout _ _).numX ≤ _
    rwa [layout_numX]
  · rwa [← hl]

theorem repOf_inj : Function.Injective (repOf (n := n) (d := d)) := by
  intro x y h
  have he := congrArg (fun R : Rep => tags R.shape) h
  simp only [repOf,tags_layout] at he
  exact depExt (I := Long d (n%4) (actualLayout n).m) (X := Bits)
    (P := fun i b => b ∈ fiber d (n%4) (layout (n/2) i.val)) (x := x) (y := y)
    (Subtype.ext he) (congrArg Rep.extra h)

theorem shapeData {F : Layout} (h : F ∈ Classify.shapes n d) :
    (ok d (n%4) (tags F) ∧ (tags F).length = (actualLayout n).m) ∧
      layout (n/2) (tags F) = F := by
  obtain ⟨hm,hk,hs,hd,hg,hx,hp⟩ := mem_allLayouts.mp h
  rw [← hm] at hs hp
  refine ⟨⟨⟨?_,?_,(tags_good hs hd).mpr hg⟩, by rw [tags_length,hm]⟩,?_⟩
  · rwa [tags_length]
  · rwa [tags_numX hs hd]
  · rw [← hk,layout_tags hs hd]

def classifyStage (hn : 3 ≤ n) (s : ↥(actual n d)) : Stage n d :=
  let r := Classify.classify n s.val
  let h := shapeData (Classify.classify_shapes hn s.property)
  ⟨⟨tags r.shape,h.1⟩,⟨r.extra,by
    change r.extra ∈ fiber d (n%4) (layout (n/2) (tags r.shape))
    rw [show layout (n/2) (tags r.shape) = r.shape from h.2]
    exact Classify.classified_mem hn s.property⟩⟩

theorem repOf_classify (hn : 3 ≤ n) (s : ↥(actual n d)) :
    repOf (classifyStage hn s) = Classify.classify n s.val := by
  simp only [repOf, classifyStage, (shapeData (Classify.classify_shapes hn s.property)).2]

def stageEquiv (hn : 3 ≤ n) (d : ℕ) : ↥(actual n d) ≃ Stage n d where
  toFun := classifyStage hn
  invFun z := ⟨(repOf z).bits (n%4), Classify.to_actual (R := repOf z) hn
    (stageShape z) z.2.property⟩
  left_inv s := Subtype.ext (by
    change (repOf (classifyStage hn s)).bits (n%4) = s.val
    rw [repOf_classify, Classify.restore])
  right_inv z := by
    apply repOf_inj
    rw [repOf_classify]
    exact Classify.roundtrip (R := repOf z) hn (stageShape z) z.2.property


abbrev MarkSet (k : ℕ) := {M : Finset ℕ // M ⊆ range (k-1)}
abbrev GapIndex (k : ℕ) := {c : Gap.Code // c.Valid k}
abbrev Marked (d a k : ℕ) (xs : List Tag) :=
  Σ M : MarkSet k, HF d a xs k M.val
abbrev Narrow (d a k : ℕ) (xs : List Tag) :=
  Σ c : GapIndex k, HF d a xs c.val.K c.val.M

theorem memHF {xs : List Tag} {b : Bits} {M : Finset ℕ} :
    b ∈ Horizontal.fillings d a (layout k xs) M ↔
      b ∈ fiber d a (layout k xs) ∧ (Rep.mk (layout k xs) b).marks a = M := by
  rw [← HSum.fiber_filter d a (F := layout k xs) (rows_sub xs) M, mem_filter]

def splitMarks (d a k : ℕ) (xs : List Tag) :
    VF d a k xs ≃ Marked d a k xs where
  toFun b := ⟨⟨(Rep.mk (layout k xs) b.val).marks a, filter_subset _ _⟩,
    ⟨b.val,memHF.mpr ⟨b.property,rfl⟩⟩⟩
  invFun z := ⟨z.2.val,(memHF.mp z.2.property).1⟩
  left_inv _ := rfl
  right_inv z := by
    apply depExt (I := MarkSet k) (X := Bits)
      (P := fun i b => b ∈ Horizontal.fillings d a (layout k xs) i.val)
    · exact Subtype.ext (memHF.mp z.2.property).2
    · rfl

def horizontal (d : ℕ) (ha : a < 4) (hk : 1 ≤ k) (xs : List Tag) :
    VF d a k xs ≃ Narrow d a k xs :=
  (splitMarks d a k xs).trans
    (Equiv.sigmaCongr (Gap.equiv k hk) (fun M => colShort d ha xs hk M.val M.property))

abbrev Mid (d a m k : ℕ) := Σ z : Short d a m, VF d a k z.val.1
abbrev Reduced (d a m k : ℕ) := Σ z : Short d a m, Narrow d a k z.val.1

def vertical (n d : ℕ) :
    Stage n d ≃ Mid d (n%4) (actualLayout n).m (n/2) :=
  Equiv.sigmaCongr (rowIndex d (n%4) (actualLayout n).m)
    (fun x => (rowLift d (n%4) (n/2) x.val).1.symm)

def columns (d m : ℕ) (ha : a < 4) (hk : 1 ≤ k) :
    Mid d a m k ≃ Reduced d a m k :=
  Equiv.sigmaCongrRight (fun z => horizontal d ha hk z.val.1)

theorem four (n : ℕ) : n%4 < 4 := by omega
theorem half (hn : 3 ≤ n) : 1 ≤ n/2 := by omega

def both (hn : 3 ≤ n) (d : ℕ) :
    ↥(family n d) ≃ Reduced d (n%4) (actualLayout n).m (n/2) :=
  (((labelled hn d).symm.trans (stageEquiv hn d)).trans (vertical n d)).trans
    (columns d _ (four n) (half hn))

-- The three observable fields of the paper code, with no auxiliary witness.
abbrev Triple := Rep × List ℕ × List ℕ
abbrev Output (n d : ℕ) :=
  {p : Triple // p.1 ∈ paper d (n%4) ∧
    p.2 ∈ expansions (n%4) (n/4) (p.1.key (n%4))}

def flatten (z : Reduced d a m k) : Triple :=
  (⟨layout z.2.1.val.K z.1.val.1, z.2.2.val⟩, z.1.val.2, z.2.1.val.w)

-- Compute the data that are redundant in the nested representation.
def readRows (p : Triple) := (tags p.1.shape, p.2.1)
def readGaps (a : ℕ) (p : Triple) : Gap.Code :=
  ⟨p.1.shape.k, p.1.marks a, p.2.2⟩

theorem flatten_rows (z : Reduced d a m k) : readRows (flatten z) = z.1.val := by
  simp only [readRows,flatten,tags_layout]

theorem flatten_gaps (z : Reduced d a m k) : readGaps a (flatten z) = z.2.1.val := by
  simp only [readGaps,flatten,(memHF.mp z.2.2.property).2]
  rfl

theorem flatten_inj : Function.Injective (flatten (d := d) (a := a) (m := m) (k := k)) := by
  intro x y h
  have hr : x.1 = y.1 := Subtype.ext (by rw [← flatten_rows x, h, flatten_rows])
  have hg : x.2.1 = y.2.1 := Subtype.ext (by rw [← flatten_gaps x, h, flatten_gaps])
  have hb : x.2.2.val = y.2.2.val := congrArg (fun p : Triple => p.1.extra) h
  obtain ⟨i,u⟩ := x
  obtain ⟨j,v⟩ := y
  change i = j at hr
  subst j
  exact congrArg (fun t : Narrow d a k i.val.1 => (⟨i,t⟩ : Reduced d a m k))
    (depExt (I := GapIndex k) (X := Bits)
      (P := fun c B => B ∈ Horizontal.fillings d a (layout c.val.K i.val.1) c.val.M)
      (x := u) (y := v) hg hb)


theorem listDomain (hn : 3 ≤ n) (K : ℕ) (xs : List Tag) (B : Bits) (l w' : List ℕ) :
    (l,w') ∈ expansions (n%4) (n/4) ((Rep.mk (layout K xs) B).key (n%4)) ↔
    (fits full xs l ∧ numX xs + l.sum = (actualLayout n).m) ∧
    w' ∈ slotLists (n/2) (((Rep.mk (layout K xs) B).marks (n%4)).card + 1)
      (K - 1 - ((Rep.mk (layout K xs) B).marks (n%4)).card) := by
  rw [(expansion_spec ..).1, mem_slotLists]
  have hK : n/2 = 2*(n/4) + n%4/2 := by omega
  have hV : (l.sum : ℤ) = v (n%4) (n/4) ((Rep.mk (layout K xs) B).key (n%4)) ↔
      numX xs + l.sum = (actualLayout n).m := by
    simp only [v,Rep.key,layout_numX,actualLayout]
    split_ifs <;> omega
  have hW : (w'.sum : ℤ) = w (n%4) (n/4) ((Rep.mk (layout K xs) B).key (n%4)) ↔
      ((Rep.mk (layout K xs) B).marks (n%4)).card + 1 + w'.sum = n/2 := by
    simp only [w,Rep.key]
    omega
  rw [hV,hW]
  simp only [Rep.key,layout,rows_card,fits]
  tauto

abbrev Packed (n d : ℕ) := Reduced d (n%4) (actualLayout n).m (n/2)

theorem flatten_mem (hn : 3 ≤ n) (z : Packed n d) :
    (flatten z).1 ∈ paper d (n%4) ∧
      (flatten z).2 ∈ expansions (n%4) (n/4) ((flatten z).1.key (n%4)) := by
  obtain ⟨⟨⟨xs,l⟩,⟨ho,hr,hfit,hsum⟩⟩,⟨⟨c,hc⟩,⟨b,hb⟩⟩⟩ := z
  change c.Valid (n/2) at hc
  change b ∈ Horizontal.fillings d (n%4) (layout c.K xs) c.M at hb
  obtain ⟨hf,hm⟩ := memHF.mp hb
  have ha : n%4 < 4 := by omega
  have bound := (HSum.mem_bounded.mp (HSum.marks_of_fiber ha
    (F := layout c.K xs) hc.1 (rows_sub xs) hf)).2
  rw [hm] at bound
  have hK := hc.bound (d := d) (by split_ifs at bound <;> omega)
  constructor
  · apply (paper_iff d ha _).mpr
    refine ⟨c.K,xs,b,⟨hc.1,hK,ho.1,ho.2.1,ho.2.2,hr,hf,?_⟩,rfl⟩
    change Gap.Separated c.K ((Rep.mk (layout c.K xs) b).marks (n%4))
    rw [hm]
    exact hc.2.2.1
  · apply (listDomain hn c.K xs b l c.w).mpr
    rw [hm]
    exact ⟨⟨hfit,hsum⟩,hc.2.2.2⟩

theorem readData (hn : 3 ≤ n) (p : Output n d) :
    (ok d (n%4) (readRows p.val).1 ∧ reduced full (readRows p.val).1 ∧
      fits full (readRows p.val).1 (readRows p.val).2 ∧
      numX (readRows p.val).1 + (readRows p.val).2.sum = (actualLayout n).m) ∧
    (readGaps (n%4) p.val).Valid (n/2) ∧
    p.val.1.extra ∈ Horizontal.fillings d (n%4)
      (layout (readGaps (n%4) p.val).K (readRows p.val).1) (readGaps (n%4) p.val).M ∧
    layout (readGaps (n%4) p.val).K (readRows p.val).1 = p.val.1.shape := by
  obtain ⟨⟨R,l,w'⟩,hR,hL⟩ := p
  change R ∈ paper d (n%4) at hR
  obtain ⟨K,xs,B,⟨hk,_,hp,hx,hg,hr,hb,hsep⟩,rfl⟩ :=
    (paper_iff d (by omega : n%4 < 4) R).mp hR
  obtain ⟨⟨hfit,hsum⟩,hw⟩ := (listDomain hn K xs B l w').mp hL
  simp only [readRows,readGaps,tags_layout]
  exact ⟨⟨⟨hp,hx,hg⟩,hr,hfit,hsum⟩,⟨hk,filter_subset _ _,hsep,hw⟩,
    memHF.mpr ⟨hb,rfl⟩,rfl⟩

def unflatten (hn : 3 ≤ n) (p : Output n d) : Packed n d :=
  let h := readData hn p
  ⟨⟨readRows p.val,h.1⟩,⟨⟨readGaps (n%4) p.val,h.2.1⟩,⟨p.val.1.extra,h.2.2.1⟩⟩⟩

theorem flatten_read (hn : 3 ≤ n) (p : Output n d) :
    flatten (unflatten hn p) = p.val := by
  unfold flatten unflatten
  dsimp only
  rw [(readData hn p).2.2.2]
  rfl

def finish (hn : 3 ≤ n) (d : ℕ) : Packed n d ≃ Output n d where
  toFun z := ⟨flatten z,flatten_mem hn z⟩
  invFun := unflatten hn
  left_inv _ := flatten_inj (flatten_read hn _)
  right_inv p := Subtype.ext (flatten_read hn p)

def paperEquiv (hn : 3 ≤ n) (d : ℕ) : ↥(family n d) ≃ Output n d :=
  (both hn d).trans (finish hn d)

abbrev reduceSet (hn : 3 ≤ n) (s : ↥(family n d)) : Output n d :=
  paperEquiv hn d s

abbrev restoreSet (hn : 3 ≤ n) (p : Output n d) : ↥(family n d) :=
  (paperEquiv hn d).symm p

theorem restore_reduce (hn : 3 ≤ n) (s : ↥(family n d)) :
    restoreSet hn (reduceSet hn s) = s :=
  by unfold restoreSet reduceSet; rw [Equiv.symm_apply_apply]

theorem reduce_restore (hn : 3 ≤ n) (p : Output n d) :
    reduceSet hn (restoreSet hn p) = p :=
  by unfold reduceSet restoreSet; rw [Equiv.apply_symm_apply]


/- Adapter to the stored convention in Join.lean. Only at residue zero
does an absent initial lower run give an extra zero length. A present
one keeps its positive length and removes just its representative pair. -/
section Pairing
variable {q : ℕ}

def dropLower (R : Rep) : Rep :=
  ⟨⟨R.shape.m - 1, R.shape.k, (R.shape.full.erase 0).image (fun i => i-2)⟩,
    R.extra.image (unshift 0)⟩

theorem drop_prepend (R : Rep) : dropLower (prepend R) = R := by
  have he : (fun i : ℕ => i-2) ∘ Vertical.rowEmb 0 = id := by
    funext i
    change Vertical.shift 0 i - 2 = i
    simp [Vertical.shift]
  have hb : (prepend R).extra = R.extra.map (Vertical.cellEmb 0) := rfl
  have hm : (prepend R).shape.m = R.shape.m + 1 := rfl
  unfold dropLower
  rw [prepend_full,erase_insert (no_zero _), map_eq_image,image_image,he,image_id,hb,unmap,hm]
  rfl

def toStored (a : ℕ) (p : Triple) : Code66 :=
  if a = 0 then
    if 0 ∈ p.1.shape.full then ⟨dropLower p.1,p.2⟩ else ⟨p.1,0 :: p.2.1,p.2.2⟩
  else ⟨p.1,p.2⟩

def toPaper (a : ℕ) (z : Code66) : Triple :=
  if a = 0 then
    if z.2.1.head? = some 0 then (z.1,z.2.1.tail,z.2.2) else (prepend z.1,z.2)
  else (z.1,z.2)

abbrev PlainOK (d a q : ℕ) (p : Triple) :=
  p.1 ∈ paper d a ∧ p.2 ∈ expansions a q (p.1.key a)

abbrev StoredOK (d a q : ℕ) (z : Code66) :=
  z.1 ∈ representatives d a ∧ z.2 ∈ (z.1.key a).lengthPairs a q

theorem nonzero_lists (ha : a ≠ 0) (T : Term) (l g : List ℕ) :
    (l,g) ∈ expansions a q T ↔ (l,g) ∈ T.lengthPairs a q := by
  rw [(expansion_spec ..).1,Term.mem_lengthPairs,if_neg ha]
  unfold v w
  rw [if_neg ha]
  have e : (l.sum : ℤ) = (q : ℤ) - 0 - T.r ↔ T.r + l.sum = q := by omega
  have f : (g.sum : ℤ) = ((2*q + a/2 : ℕ) : ℤ) - (T.p+1 : ℕ) ↔
      T.p + 1 + g.sum = 2*q + a/2 := by omega
  rw [e,f]

theorem absent_lists (T : Term) (l g : List ℕ) :
    (l,g) ∈ expansions 0 q T ↔ (0 :: l,g) ∈ T.lengthPairs 0 q := by
  rw [(expansion_spec ..).1,Term.mem_lengthPairs]
  simp only [v,w,if_true,List.length_cons,Nat.succ.injEq,List.sum_cons,zero_add,List.tail_cons]
  have e : (l.sum : ℤ) = (q : ℤ) - 1 - T.r ↔ T.r + 1 + l.sum = q := by omega
  have f : (g.sum : ℤ) = ((2*q + 0/2 : ℕ) : ℤ) - (T.p+1 : ℕ) ↔
      T.p + 1 + g.sum = 2*q + 0/2 := by omega
  rw [e,f]

theorem present_lists (R : Rep) (l g : List ℕ) :
    (l,g) ∈ expansions 0 q ((prepend R).key 0) ↔
      (l,g) ∈ (R.key 0).lengthPairs 0 q ∧ l.head? ≠ some 0 := by
  rw [prepend_key,(expansion_spec ..).1,Term.mem_lengthPairs]
  generalize R.key 0 = T
  have e : (l.sum : ℤ) = (q : ℤ) - 1 - T.r ↔ T.r + 1 + l.sum = q := by omega
  have f : (g.sum : ℤ) = ((2*q + 0/2 : ℕ) : ℤ) - (T.p+1 : ℕ) ↔
      T.p + 1 + g.sum = 2*q + 0/2 := by omega
  have hp : (∀ x ∈ l, 0 < x) ↔ (∀ x ∈ l.tail, 0 < x) ∧ l.head? ≠ some 0 := by
    cases l with
    | nil => simp
    | cons t l => simp [Nat.pos_iff_ne_zero,and_comm]
  simp only [v,w,addLower,if_true,e,f,hp]
  tauto

theorem storeSpec {p : Triple} (h : PlainOK d a q p) :
    StoredOK d a q (toStored a p) ∧ toPaper a (toStored a p) = p := by
  obtain ⟨R,l,g⟩ := p
  change R ∈ paper d a ∧ (l,g) ∈ expansions a q (R.key a) at h
  obtain ⟨hr,hl⟩ := h
  by_cases ha : a = 0
  · subst a
    rw [paper, if_pos rfl, mem_union] at hr
    rcases hr with hr | hr
    · simp only [toStored,toPaper,if_true,if_neg (stored_no_lower hr),List.head?_cons,
        List.tail_cons]
      exact ⟨⟨hr,(absent_lists ..).mp hl⟩,trivial⟩
    · obtain ⟨S,hs,rfl⟩ := mem_image.mp hr
      obtain ⟨hp,h0⟩ := (present_lists ..).mp hl
      have hmem : 0 ∈ (prepend S).shape.full := by rw [prepend_full]; exact mem_insert_self ..
      simp only [toStored,toPaper,if_true,if_pos hmem,drop_prepend,if_neg h0]
      exact ⟨⟨hs,hp⟩,trivial⟩
  · rw [paper, if_neg ha] at hr
    simp only [toStored,toPaper,if_neg ha]
    exact ⟨⟨hr,(nonzero_lists ha ..).mp hl⟩,trivial⟩

theorem paperSpec {z : Code66} (h : StoredOK d a q z) :
    PlainOK d a q (toPaper a z) ∧ toStored a (toPaper a z) = z := by
  obtain ⟨R,l,g⟩ := z
  change R ∈ representatives d a ∧ (l,g) ∈ (R.key a).lengthPairs a q at h
  obtain ⟨hr,hl⟩ := h
  by_cases ha : a = 0
  · subst a
    by_cases h0 : l.head? = some 0
    · cases l with
      | nil => contradiction
      | cons t l =>
        have ht : t = 0 := Option.some.inj h0
        subst t
        simp only [toPaper,toStored,if_true,List.head?_cons,List.tail_cons,if_neg (stored_no_lower hr)]
        refine ⟨⟨?_,(absent_lists ..).mpr hl⟩,trivial⟩
        rw [paper,if_pos rfl]
        exact mem_union_left _ hr
    · have hmem : 0 ∈ (prepend R).shape.full := by rw [prepend_full]; exact mem_insert_self ..
      simp only [toPaper,toStored,if_true,if_neg h0,if_pos hmem,drop_prepend]
      refine ⟨⟨?_,(present_lists ..).mpr ⟨hl,h0⟩⟩,trivial⟩
      rw [paper,if_pos rfl]
      exact mem_union_right _ (mem_image_of_mem _ hr)
  · simp only [toPaper,toStored,if_neg ha]
    refine ⟨⟨?_,(nonzero_lists ha ..).mpr hl⟩,trivial⟩
    rwa [paper,if_neg ha]

theorem stored_iff_codes (z : Code66) :
    StoredOK d (n%4) (n/4) z ↔ z ∈ codes n d := by
  rw [codes,mem_sigma]

def paired (n d : ℕ) : Output n d ≃ ↥(codes n d) where
  toFun p := ⟨toStored (n%4) p.val, (stored_iff_codes _).mp (storeSpec p.property).1⟩
  invFun z := ⟨toPaper (n%4) z.val, (paperSpec ((stored_iff_codes _).mpr z.property)).1⟩
  left_inv p := Subtype.ext (storeSpec p.property).2
  right_inv z := Subtype.ext (paperSpec ((stored_iff_codes _).mpr z.property)).2

def storedEquiv (hn : 3 ≤ n) (d : ℕ) : ↥(family n d) ≃ ↥(codes n d) :=
  (paperEquiv hn d).trans (paired n d)

end Pairing


/- Observable specifications. In particular, the gap word can be read
before or after run reduction, at exactly the same nonfinal positions. -/
def sourceArray (hn : 3 ≤ n) (s : ↥(family n d)) : Rep :=
  Classify.classify n ((labelled hn d).symm s).val

theorem source_cell (hn : 3 ≤ n) (s : ↥(family n d)) (t : Arc n) :
    (t.j-1,t.x) ∈ (sourceArray hn s).bits (n%4) ↔
      {t.x,(t.x + t.j) % n} ∈ s.val := by
  rw [sourceArray,Classify.restore,label_iff hn,(labelled hn d).apply_symm_apply]

def midArray (z : Mid d a m k) : Rep := ⟨layout k z.1.val.1, z.2.val⟩

theorem vertical_marks (x : Stage n d) :
    (midArray (vertical n d x)).marks (n%4) = (repOf x).marks (n%4) := by
  let f := rowLift d (n%4) (n/2) x.1.val
  have h := f.property (f.val.symm x.2)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem observe_columns (ha : a < 4) (hk : 1 ≤ k) (z : Mid d a m k) :
    readRows (flatten (columns d m ha hk z)) = z.1.val ∧
    readGaps a (flatten (columns d m ha hk z)) = Gap.compress k ((midArray z).marks a) := by
  rw [flatten_rows,flatten_gaps]
  exact ⟨rfl,rfl⟩

theorem observe_vertical (x : Stage n d) : (vertical n d x).1.val =
    (skeleton full (tags (repOf x).shape), lengths full (tags (repOf x).shape)) := by
  simp only [repOf,tags_layout]
  rfl

theorem observe_finish (hn : 3 ≤ n) (z : Packed n d) :
    (finish hn d z).val = flatten z := rfl

theorem reduction_spec (hn : 3 ≤ n) (s : ↥(family n d)) :
    let R := sourceArray hn s
    let p := (reduceSet hn s).val
    readRows p = (skeleton full (tags R.shape),lengths full (tags R.shape)) ∧
    readGaps (n%4) p = Gap.compress (n/2) (R.marks (n%4)) := by
  dsimp only [reduceSet,paperEquiv,both,Equiv.trans_apply]
  rw [observe_finish]
  have h := observe_columns (four n) (half hn)
    (vertical n d (stageEquiv hn d ((labelled hn d).symm s)))
  rw [observe_vertical,vertical_marks] at h
  have he : repOf (stageEquiv hn d ((labelled hn d).symm s)) = sourceArray hn s :=
    repOf_classify hn _
  rw [he] at h
  exact h

theorem expansion_specification (hn : 3 ≤ n) (p : Output n d) :
    let R := sourceArray hn (restoreSet hn p)
    tags R.shape = stretch full (tags p.val.1.shape) p.val.2.1 ∧
    R.marks (n%4) = Gap.expand (readGaps (n%4) p.val) := by
  have h := reduction_spec hn (restoreSet hn p)
  rw [reduce_restore] at h
  let R := sourceArray hn (restoreSet hn p)
  have hr : readRows p.val = (skeleton full (tags R.shape), lengths full (tags R.shape)) := h.1
  have hg : readGaps (n%4) p.val = Gap.compress (n/2) (R.marks (n%4)) := h.2
  have hs : R.marks (n%4) ⊆ range (n/2 - 1) := filter_subset _ _
  change tags R.shape = stretch full (readRows p.val).1 (readRows p.val).2 ∧
    R.marks (n%4) = _
  rw [hr,hg,Gap.expand_compress hs]
  exact ⟨(stretch_reduction full _).symm,rfl⟩

theorem restored_cell (hn : 3 ≤ n) (s : ↥(family n d)) (t : Arc n) :
    (t.j-1,t.x) ∈ (sourceArray hn (restoreSet hn (reduceSet hn s))).bits (n%4) ↔
      {t.x,(t.x + t.j) % n} ∈ s.val := by
  rw [restore_reduce,source_cell]

def projectBits (d a k : ℕ) (ha : a < 4) (hk : 1 ≤ k) (ys : List Tag)
    (b : VF d a k ys) : Bits :=
  let M := (Rep.mk (layout k ys) b.val).marks a
  let f := colShort d ha ys hk M (filter_subset _ _)
  (f ⟨b.val,memHF.mpr ⟨b.property,rfl⟩⟩).val

theorem columns_filling (ha : a < 4) (hk : 1 ≤ k) (z : Mid d a m k) :
    (flatten (columns d m ha hk z)).1.extra =
      projectBits d a k ha hk z.1.val.1 z.2 := rfl

def shortBits (hn : 3 ≤ n) (x : Stage n d) : Bits :=
  let ys := skeleton full x.1.val
  let b := (rowLift d (n%4) (n/2) x.1.val).val.symm x.2
  projectBits d (n%4) (n/2) (four n) (half hn) ys b

theorem vertical_filling (hn : 3 ≤ n) (x : Stage n d) :
    projectBits d (n%4) (n/2) (four n) (half hn)
      (vertical n d x).1.val.1 (vertical n d x).2 = shortBits hn x := rfl

-- The remaining field is the actual image under the two inverses of
-- ordered duplication, not an index in a fiber.
theorem filling_spec (hn : 3 ≤ n) (s : ↥(family n d)) :
    (reduceSet hn s).val.1.extra =
      shortBits hn (classifyStage hn ((labelled hn d).symm s)) := by
  dsimp only [reduceSet,paperEquiv,both,Equiv.trans_apply]
  rw [observe_finish,columns_filling,vertical_filling]
  rfl

end P66.PaperInverse

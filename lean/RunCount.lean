import LayoutRun
import VFiber
import Composition

namespace P66.LayoutRun
open Finset Runs Tag

def side (b : ℕ) := if b = 0 then L else U

theorem rows_side (xs : List Tag) (i b : ℕ) (hb : b ≤ 1) :
    2 * i + b ∈ rows xs ↔ xs[i]? = some (side b) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
  · exact rows_lo _ _
  · exact rows_hi _ _

theorem insert_layout (k : ℕ) (p xs : List Tag) {b : ℕ} (hb : b ≤ 1) :
    Vertical.insertShape (layout k (p ++ xs)) p.length b =
      layout k (p ++ side b :: xs) := by
  have he : (Vertical.insertShape (layout k (p ++ xs)) p.length b).full =
      rows (p ++ side b :: xs) := by
    ext z
    let i := z / 2
    let c := z % 2
    have hc : c ≤ 1 := by unfold c; omega
    have hz : z = 2*i + c := by unfold i c; omega
    rw [Vertical.full_iff, hz, rows_side _ _ _ hc]
    simp only [layout]
    rcases lt_trichotomy i p.length with hl | he | hg
    · rw [rows_side _ _ _ hc, List.getElem?_append_left hl, List.getElem?_append_left hl,
        iff_false_intro (by omega : 2*i+c ≠ 2*p.length+b),
        iff_true_intro (by omega : 2*i+c < 2*p.length),
        iff_false_intro (by omega : ¬2*p.length+2 ≤ 2*i+c)]
      tauto
    · rw [he, List.getElem?_append_right le_rfl, Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.some.injEq,
        iff_false_intro (by omega : ¬2*p.length+c < 2*p.length),
        iff_false_intro (by omega : ¬2*p.length+2 ≤ 2*p.length+c), false_and, or_false]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with hc | hc <;> simp [hc,side]
    · rw [show 2*i+c-2 = 2*(i-1)+c by omega, rows_side _ (i-1) _ hc,
        List.getElem?_append_right (by omega : p.length ≤ i - 1),
        List.getElem?_append_right (by omega : p.length ≤ i),
        show i - p.length = (i-1-p.length) + 1 by omega, List.getElem?_cons_succ,
        iff_false_intro (by omega : 2*i+c ≠ 2*p.length+b),
        iff_false_intro (by omega : ¬2*i+c < 2*p.length),
        iff_true_intro (by omega : 2*p.length+2 ≤ 2*i+c)]
      tauto
  unfold Vertical.insertShape at he ⊢
  simp only [layout, List.length_append, List.length_cons, Nat.add_assoc] at he ⊢
  rw [he]

theorem fiber_repeat (d a k : ℕ) (p xs : List Tag) {x : Tag} (hf : full x = true) :
    (fiber d a (layout k (p ++ x :: x :: xs))).card =
      (fiber d a (layout k (p ++ x :: xs))).card := by
  obtain ⟨b, hb, rfl⟩ : ∃ b ≤ 1, x = side b := by
    cases x
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · contradiction
  rw [← insert_layout k p (side b :: xs) hb]
  apply Vertical.fiber_card hb
  · simp only [Layout.longRows, layout, List.length_append, List.length_cons]
    omega
  · right
    refine ⟨by simp [layout], (rows_side _ _ _ hb).mpr ?_⟩
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl

theorem fiber_decode (d a k : ℕ) (rs : List (Tag × ℕ)) (hn : normal full rs) (p : List Tag) :
    (fiber d a (layout k (p ++ decode rs))).card =
      (fiber d a (layout k (p ++ rs.map Prod.fst))).card := by
  induction rs generalizing p with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨x,t⟩ := r
    rw [normal] at hn
    induction t with
    | zero =>
      have := ih hn.2.2 (p ++ [x])
      rw [List.append_assoc, List.append_assoc] at this
      exact this
    | succ t hit =>
      have hf := hn.1.resolve_left (Nat.succ_ne_zero _)
      exact (fiber_repeat d a k p (List.replicate t x ++ decode rs) hf).trans
        (hit ⟨Or.inr hf, hn.2⟩)

theorem fiber_compress (d a k : ℕ) (xs : List Tag) :
    (fiber d a (layout k xs)).card =
      (fiber d a (layout k (compress a xs).body)).card := by
  have h := fiber_decode d a k (encode full xs) (normal_encode full xs) []
  rw [decode_encode, List.nil_append, List.nil_append] at h
  refine h.trans ?_
  unfold compress strip skeleton
  split
  · rename_i he
    obtain ⟨rfl, he⟩ := he
    cases eq : (encode full xs).map Prod.fst with
    | nil => rw [eq] at he; contradiction
    | cons x ys =>
      rw [eq] at he
      have hx : x = L := Option.some.inj he
      subst x
      exact (congrArg (fun F ↦ (fiber d 0 F).card)
        (insert_layout k [] ys (Nat.zero_le 1)).symm).trans
          (Vertical.initial_card (layout k ys) d)
  · rfl

def vLists (a m : ℕ) (F : Layout) :=
  if a = 0 then pairedLists m F.numX F.full.card else slotLists m F.numX F.full.card

def vWeight (a m : ℕ) (F : Layout) :=
  if a = 0 then (if F.numX ≤ m then (m - F.numX).choose F.full.card else 0)
  else slots m F.numX F.full.card

theorem card_vLists (a m : ℕ) (F : Layout) : (vLists a m F).card = vWeight a m F := by
  unfold vLists vWeight
  split
  · exact card_pairedLists _ _ _
  · exact card_slotLists _ _ _

def vSpace (d a m k : ℕ) : Finset (Σ _ : Layout, List ℕ) :=
  (bodies d a k).sigma (vLists a m)

def pack (a k : ℕ) (F : Layout) : Σ _ : Layout, List ℕ :=
  let c := compress a (tags F)
  ⟨layout k c.body, if a = 0 then c.initial :: c.lens else c.lens⟩

def readCode (a : ℕ) (F : Layout) (ts : List ℕ) : Code :=
  if a = 0 then ⟨tags F, ts.headD 0, ts.tail⟩ else ⟨tags F, 0, ts⟩

def unpack (a k : ℕ) (z : Σ _ : Layout, List ℕ) :=
  layout k (expand (readCode a z.1 z.2))

variable {d a m k : ℕ} {F : Layout} {ts : List ℕ}

theorem pack_mem (h : F ∈ allLayouts d a m k) : pack a k F ∈ vSpace d a m k := by
  obtain ⟨hm, hk, hs, hd, hg, hx, hp⟩ := mem_allLayouts.mp h
  rw [← hm] at hs hp
  have hg' := (tags_good hs hd).mpr hg
  have hx' : numX (tags F) ≤ d := by rwa [tags_numX hs hd]
  have hp' : a = 1 → 0 < (tags F).length := by rwa [tags_length]
  have hv := compress_valid a (tags F)
  obtain ⟨hlen, hpos⟩ := hv.2.2.2
  have h1 := Layout.mem_enumerate.mp
    (compress_enumerate (k := 1) (by omega) (by omega) hg' hx' hp')
  have hpat := (pattern_iff _ _ _ _).mp h1.2.2.2.2
  have he := compress_length a (tags F)
  rw [tags_length, hm] at he
  rw [vSpace, mem_sigma]
  refine ⟨mem_bodies.mpr ⟨rfl, h1.1, rows_sub _, (pattern_iff _ _ _ _).mpr hpat⟩, ?_⟩
  simp only [pack, vLists, layout_numX, compress_numX]
  by_cases e : a = 0
  · rw [if_pos e, if_pos e, mem_pairedLists]
    simp only [layout, rows_card, List.length_cons, List.tail_cons, List.sum_cons]
    exact ⟨congrArg Nat.succ hlen, by omega, hpos⟩
  · rw [if_neg e, if_neg e, mem_slotLists]
    rw [hv.1 e] at he
    simp only [layout, rows_card]
    exact ⟨hlen, by omega, hpos⟩

theorem unpack_pack (h : F ∈ allLayouts d a m k) : unpack a k (pack a k F) = F := by
  obtain ⟨hm, hk, hs, hd, _⟩ := mem_allLayouts.mp h
  rw [← hm] at hs
  have h1 : readCode a (pack a k F).1 (pack a k F).2 = compress a (tags F) := by
    by_cases e : a = 0
    · simp [pack, readCode, e]
    · have h0 := (compress_valid a (tags F)).1 e
      simp only [pack, readCode, if_neg e, tags_layout]
      rw [← h0]
  rw [unpack, h1, expand_compress, ← hk, layout_tags hs hd]

theorem read_data (h : (⟨F,ts⟩ : Σ _ : Layout, List ℕ) ∈ vSpace d a m k) :
    let c := readCode a F ts
    c.valid a ∧ good c.body ∧ numX c.body = F.numX ∧ (a = 1 → 0 < c.body.length) ∧
    layout k c.body = F ∧ m = F.numX + c.initial + c.lens.sum ∧
    (if a = 0 then c.initial :: c.lens else c.lens) = ts := by
  obtain ⟨hF, ht⟩ := mem_sigma.mp h
  obtain ⟨hk, _, hs, hp⟩ := mem_bodies.mp hF
  have hd : singles F := hp.2.2.2.1
  have hL : layout k (tags F) = F := by rw [← hk, layout_tags hs hd]
  have hh := (pattern_iff d a k (tags F)).mp (by rw [hL]; exact hp)
  have hx := tags_numX hs hd
  have hf := tags_full hs hd
  change ts ∈ vLists a m F at ht
  by_cases e : a = 0
  · rw [vLists, if_pos e, mem_pairedLists] at ht
    cases ts with
    | nil => simp at ht
    | cons t ts =>
      simp only [List.length_cons, Nat.succ.injEq, List.sum_cons, List.tail_cons] at ht
      simp only [readCode, if_pos e]
      refine ⟨⟨fun hn ↦ (hn e).elim, hh.1, hh.2.2.2.2, ⟨ht.1.trans hf.symm, ht.2.2⟩⟩,
        hh.2.2.2.1, hx, hh.2.1, hL, ?_, rfl⟩
      exact (ht.2.1.symm.trans (Nat.add_assoc _ _ _).symm)
  · rw [vLists, if_neg e, mem_slotLists] at ht
    simp only [readCode, if_neg e]
    exact ⟨⟨fun _ ↦ rfl, hh.1, hh.2.2.2.2, ⟨ht.1.trans hf.symm, ht.2.2⟩⟩,
      hh.2.2.2.1, hx, hh.2.1, hL, ht.2.1.symm, trivial⟩

theorem unpack_mem {z : Σ _ : Layout, List ℕ} (h : z ∈ vSpace d a m k) :
    unpack a k z ∈ allLayouts d a m k := by
  obtain ⟨F,ts⟩ := z
  obtain ⟨hv, hg, hx, hp, _, hs, _⟩ := read_data h
  have hd := (mem_bodies.mp (mem_sigma.mp h).1).2.2.2.2.2.1
  have hm : (expand (readCode a F ts)).length = m := by
    rw [expand_length hv, hx, ← hs]
  rw [mem_allLayouts]
  simp only [unpack]
  refine ⟨hm, rfl, by rw [← hm]; exact rows_sub _, layout_singles _ _, (noUL_layout _ _).mpr
    ((expand_good _).mpr hg), ?_, ?_⟩
  · rw [layout_numX, expand_numX hv, hx]
    exact hd
  · intro ha
    rw [← hm]
    exact (expand_pos hv ha).mpr (hp ha)

theorem pack_unpack {z : Σ _ : Layout, List ℕ} (h : z ∈ vSpace d a m k) :
    pack a k (unpack a k z) = z := by
  obtain ⟨F,ts⟩ := z
  obtain ⟨hv, _, _, _, he, _, ht⟩ := read_data h
  simp only [pack, unpack, tags_layout, compress_expand hv, he, ht]

/-- Canonical compression is a bijection, including all-X and empty words. -/
def runEquiv (d a m k : ℕ) :
    {F // F ∈ allLayouts d a m k} ≃ {z // z ∈ vSpace d a m k} where
  toFun F := ⟨pack a k F.val, pack_mem F.property⟩
  invFun z := ⟨unpack a k z.val, unpack_mem z.property⟩
  left_inv F := Subtype.ext (unpack_pack F.property)
  right_inv z := Subtype.ext (pack_unpack z.property)

theorem fiber_pack (h : F ∈ allLayouts d a m k) :
    (fiber d a F).card = (fiber d a (pack a k F).1).card := by
  obtain ⟨hm, hk, hs, hd, _⟩ := mem_allLayouts.mp h
  rw [← hm] at hs
  have he : layout k (tags F) = F := by rw [← hk, layout_tags hs hd]
  exact (congrArg (fun G ↦ (fiber d a G).card) he.symm).trans
    (fiber_compress d a k (tags F))

theorem sum_fiber (d a m k : ℕ) :
    ∑ F ∈ allLayouts d a m k, (fiber d a F).card =
      ∑ F ∈ bodies d a k, vWeight a m F * (fiber d a F).card := by
  calc
    _ = ∑ z ∈ vSpace d a m k, (fiber d a z.1).card := by
      exact sum_bij' (fun F _ ↦ pack a k F) (fun z _ ↦ unpack a k z)
        (fun _ h ↦ pack_mem h) (fun _ h ↦ unpack_mem h) (fun _ h ↦ unpack_pack h)
        (fun _ h ↦ pack_unpack h) (fun _ h ↦ fiber_pack h)
    _ = _ := by
      rw [vSpace, sum_sigma]
      apply sum_congr rfl
      intro F _
      simp [card_vLists]

/-- The first binomial factor of the table weight for a real vertical height. -/
theorem vWeight_eq (a m q : ℕ) (F : Layout) (hq : q = m + if a = 0 then 1 else 0) :
    vWeight a m F = if a = 0 then
        if F.numX + 1 ≤ q then (q - (F.numX + 1)).choose F.full.card else 0
      else slots q F.numX F.full.card := by
  rw [hq]
  by_cases h : a = 0
  · simp [vWeight, h]
  · simp [vWeight, h]

end P66.LayoutRun

#print axioms P66.LayoutRun.fiber_compress
#print axioms P66.LayoutRun.runEquiv
#print axioms P66.LayoutRun.sum_fiber
#print axioms P66.LayoutRun.vWeight_eq

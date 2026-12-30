import Horizontal

/-! # Deleting a duplicated zero column -/

namespace P66
open Finset

namespace Horizontal

variable {k i x y j : ℕ} {S : Finset (ℕ × ℕ)}

def shrink (k i : ℕ) (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  S.image fun z ↦ (z.1, pull k i z.2)

theorem mem_shrink : (j, x) ∈ shrink k i S ↔ ∃ y, (j, y) ∈ S ∧ pull k i y = x := by
  rw [shrink, mem_image]
  constructor
  · rintro ⟨⟨r, y⟩, h, he⟩
    cases he
    exact ⟨y, h, rfl⟩
  · rintro ⟨y, h, he⟩
    exact ⟨(j, y), h, Prod.ext rfl he⟩

theorem shrink_expand (hk : i + 1 < k) (S : Finset (ℕ × ℕ)) :
    shrink k i (expand k i S) = S := by
  ext ⟨j, x⟩
  rw [mem_shrink]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_expand hk).mp hy
  · intro h
    exact ⟨push k i x, (mem_expand hk).mpr (by rwa [pull_push hk]), pull_push hk x⟩

theorem expand_shrink (hk : i + 1 < k)
    (hs : ∀ j, ((j, i) ∈ S ↔ (j, i + 1) ∈ S) ∧
      ((j, k + 1 + i) ∈ S ↔ (j, k + 1 + (i + 1)) ∈ S)) :
    expand k i (shrink k i S) = S := by
  ext ⟨j, x⟩
  rw [mem_expand hk, mem_shrink]
  constructor
  · rintro ⟨y, hy, he⟩
    have hor : y = x ∨ (y = i ∧ x = i + 1) ∨ (y = i + 1 ∧ x = i) ∨
        (y = k + 1 + i ∧ x = k + 1 + (i + 1)) ∨
        (y = k + 1 + (i + 1) ∧ x = k + 1 + i) := by
      unfold pull at he
      split_ifs at he <;> omega
    rcases hor with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hy
    · exact (hs j).1.mp hy
    · exact (hs j).1.mpr hy
    · exact (hs j).2.mp hy
    · exact (hs j).2.mpr hy
  · intro h
    exact ⟨x, h, rfl⟩

/-- Use the last copy as the source of an edge to the next position. -/
def lastPush (k i x : ℕ) : ℕ :=
  if x < i then x else if x < k + i then x + 1 else x + 2

theorem pull_last (_hk : i + 1 < k) (x : ℕ) : pull k i (lastPush k i x) = x := by
  unfold lastPush pull
  split_ifs <;> omega

private theorem wrap {n : ℕ} (h : x < 2 * n) :
    x % n = if x < n then x else x - n := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem last_next (hk : i + 1 < k) (b : ℕ) (hx : x < 2 * k + b) :
    pull k i ((lastPush k i x + 1) % (2 * (k + 1) + b)) = (x + 1) % (2 * k + b) := by
  have h : lastPush k i x < 2 * (k + 1) + b :=
    (pull_lt_width hk b _).mp (by rwa [pull_last hk])
  rw [wrap (by omega), wrap (by omega)]
  unfold lastPush pull
  split_ifs <;> omega

theorem last_next_band (hk : i + 1 < k) (hx : x < k) :
    pull k i ((lastPush k i x + 1) % (k + 1)) = (x + 1) % k := by
  have h : lastPush k i x < k + 1 := (pull_lt_k hk _).mp (by rwa [pull_last hk])
  rw [wrap (by omega), wrap (by omega)]
  unfold lastPush pull
  split_ifs <;> omega

theorem push_odd (hk : i + 1 < k) (hx : x < 2 * k + 1) :
    pull k i ((push k i x + (k + 1)) % (2 * (k + 1) + 1)) = (x + k) % (2 * k + 1) := by
  have h : push k i x < 2 * (k + 1) + 1 :=
    (pull_lt_width hk 1 _).mp (by rwa [pull_push hk])
  rw [wrap (by omega), wrap (by omega)]
  unfold push pull
  split_ifs <;> omega

end Horizontal

namespace Rep
open Horizontal
variable {a i j x : ℕ} {R : Rep}

/-- The original edge restrictions can be recovered from the expanded rectangle. -/
theorem edges_of_stretch (hi : i + 1 < R.shape.k) (he : (R.stretch i).edges a) : R.edges a := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj x hx h
    let y := lastPush R.shape.k i x
    have hy : y < 2 * (R.shape.k + 1) + a % 2 :=
      (pull_lt_width hi _ _).mp (by unfold y; rw [pull_last hi]; exact mem_range.mp hx)
    have hb : (j + 1, y) ∈ (R.stretch i).bits a :=
      (mem_stretch hi).mpr (by unfold y; rwa [pull_last hi])
    have ho := he.1 j hj y (mem_range.mpr hy) hb
    simp only [mem_stretch hi] at ho
    change x ∈ range (2 * R.shape.k + a % 2) at hx
    change ((j, pull R.shape.k i y) ∉ R.bits a ∧
      (j, pull R.shape.k i ((y + 1) % (2 * (R.shape.k + 1) + a % 2))) ∉ R.bits a) at ho
    unfold y at ho
    rw [pull_last hi, last_next hi _ (mem_range.mp hx)] at ho
    exact ho
  · intro hL x hx h
    let y := lastPush R.shape.k i x
    have hy : y < R.shape.k + 1 :=
      (pull_lt_k hi _).mp (by unfold y; rw [pull_last hi]; exact mem_range.mp hx)
    have hb : (R.shape.longRows a, y) ∈ (R.stretch i).bits a :=
      (mem_stretch hi).mpr (by unfold y; rwa [pull_last hi])
    have ho := he.2.1 hL y (mem_range.mpr hy) hb
    have hy' : (y + 1) % (R.shape.k + 1) < R.shape.k + 1 := Nat.mod_lt _ (by omega)
    simp only [mem_stretch hi] at ho
    simp only [stretch, pull_band hi hy, pull_band hi hy'] at ho
    unfold y at ho
    rw [pull_last hi, last_next_band hi (mem_range.mp hx)] at ho
    exact ho
  · intro ha x hx h
    have hx' : x < 2 * R.shape.k + 1 := by rw [← ha]; exact mem_range.mp hx
    have hy : push R.shape.k i x < 2 * (R.shape.k + 1) + a % 2 :=
      (pull_lt_width hi _ _).mp (by rw [pull_push hi]; exact mem_range.mp hx)
    have hb : (R.shape.longRows a - 1, push R.shape.k i x) ∈ (R.stretch i).bits a :=
      (mem_stretch hi).mpr (by rwa [pull_push hi])
    have ho := he.2.2 ha _ (mem_range.mpr hy) hb
    simp only [mem_stretch hi] at ho
    simp only [stretch, Layout.width, ha, push_odd hi hx'] at ho ⊢
    exact ho

theorem inShape_of_stretch (hi : i + 1 < R.shape.k) (hf : (R.stretch i).InShape a) :
    R.InShape a := by
  refine ⟨hf.1, ?_⟩
  rintro ⟨j, x⟩ h
  let y := push R.shape.k i x
  have hm : (j, y) ∈ (R.stretch i).extra :=
    (mem_expand hi).mpr (by unfold y; rwa [pull_push hi])
  have hb := hf.2 hm
  rw [Layout.free, mem_filter] at hb ⊢
  have hw : y < 2 * (R.shape.k + 1) + a % 2 ↔ x < 2 * R.shape.k + a % 2 := by
    rw [← pull_lt_width hi, show pull R.shape.k i y = x from pull_push hi x]
  have hk : y < R.shape.k + 1 ↔ x < R.shape.k := by
    rw [← pull_lt_k hi, show pull R.shape.k i y = x from pull_push hi x]
  by_cases he : a % 2 = 0 <;> try rw [he] at hw
  all_goals
    simp only [Layout.cells, stretch, Layout.width, Layout.longRows, Layout.isX, he, if_true,
      if_false, mem_union, mem_product, mem_range, notMem_empty, hw, hk] at hb ⊢
    exact hb

theorem zero_of_stretch (hi : i + 1 < R.shape.k) (hz : (R.stretch i).ZeroCol a (i + 1)) :
    R.ZeroCol a i := by
  refine ⟨hi, ?_⟩
  have h := mt marked_iff.mpr hz.2
  change ¬ markAt a R.shape.m (R.shape.k + 1) ((R.stretch i).bits a)
    (i + 1) (i + 1 + 1) at h
  have h1 : pull R.shape.k i (i + 1) = i := by unfold pull; split_ifs <;> omega
  have h2 : pull R.shape.k i (i + 1 + 1) = i + 1 := by unfold pull; split_ifs <;> omega
  rw [markAt_stretch hi (by omega) (by omega), h1, h2] at h
  exact mt marked_iff.mp h

theorem InShape.extra_iff (hf : R.InShape a) :
    (j, x) ∈ R.extra ↔ (j, x) ∈ R.bits a ∧ j ∉ R.shape.full := by
  constructor
  · intro h
    refine ⟨mem_union.mpr (.inl h), ?_⟩
    intro hj
    have hm : j < 2 * R.shape.m := mem_range.mp (hf.1 hj)
    have hs : 2 * R.shape.m ≤ j ∨ R.shape.isX (j / 2) := (mem_filter.mp (hf.2 h)).2
    rcases hs with hs | hs
    · omega
    rcases show 2 * (j / 2) = j ∨ 2 * (j / 2) + 1 = j by omega with he | he
    · exact hs.1 (by rwa [he])
    · exact hs.2 (by rwa [he])
  · rintro ⟨h, h'⟩
    exact (mem_union.mp h).resolve_right fun hb ↦ h' (mem_product.mp hb).1

theorem same_extra (hf : R.InShape a) (_hi : i + 1 < R.shape.k)
    (hc : R.SameColumn a i (i + 1)) (j : ℕ) :
    ((j, i) ∈ R.extra ↔ (j, i + 1) ∈ R.extra) ∧
    ((j, R.shape.k + i) ∈ R.extra ↔ (j, R.shape.k + (i + 1)) ∈ R.extra) := by
  simp only [hf.extra_iff]
  by_cases hj : j < R.shape.longRows a
  · rw [(hc.1 j hj).1, (hc.1 j hj).2]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have hb (y : ℕ) : (j, R.shape.k + y) ∉ R.bits a := by
    intro h
    have := hf.rows h
    omega
  rw [iff_of_false (hb i) (hb (i + 1))]
  refine ⟨and_congr_left fun _ ↦ ?_, Iff.rfl⟩
  by_cases h : a % 2 = 0 ∧ j = R.shape.longRows a
  · rw [h.2]
    exact hc.2 h.1
  have hn (y : ℕ) : (j, y) ∉ R.bits a := by
    intro hy
    obtain ⟨ha, heq, _⟩ := (hf.rows hy).resolve_left hj
    exact h ⟨ha, heq⟩
  exact iff_of_false (hn i) (hn (i + 1))

/-- Delete the second of a pair of adjacent zero columns. -/
def contract (i : ℕ) (R : Rep) : Rep :=
  ⟨{ R.shape with k := R.shape.k - 1 }, shrink (R.shape.k - 1) i R.extra⟩

theorem contract_stretch (hi : i + 1 < R.shape.k) :
    (R.stretch i).contract i = R := by
  simp only [contract, stretch, Nat.add_sub_cancel, shrink_expand hi]

theorem stretch_contract (ha : a < 4) (hf : R.InShape a) (he : R.edges a)
    (hi : R.ZeroCol a i) (hj : R.ZeroCol a (i + 1)) :
    (R.contract i).stretch i = R := by
  have hk := hj.1
  have hl : R.shape.k - 1 + 1 = R.shape.k := by omega
  have h := same_extra hf hi.1 (adjacent_zero_same ha he hi hj)
  have h' : expand (R.shape.k - 1) i (shrink (R.shape.k - 1) i R.extra) = R.extra :=
    expand_shrink (by omega) (by rwa [hl])
  simp only [contract, stretch, hl, h']

end Rep

namespace Horizontal

variable {a d i : ℕ} {F : Layout} {M : Finset ℕ} {B : Finset (ℕ × ℕ)}

/-- The only change to the layout is its width. -/
def wider (F : Layout) : Layout := { F with k := F.k + 1 }

def checkFilling (d a : ℕ) (F : Layout) (M : Finset ℕ) (B : Finset (ℕ × ℕ)) : Prop :=
  F.full ⊆ range (2 * F.m) ∧ (Rep.mk F B).edges a ∧
    (Rep.mk F B).deficits d a ∧ (Rep.mk F B).marks a = M

instance : Decidable (checkFilling d a F M B) := by
  unfold checkFilling
  refine @instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ (Rep.decidableEdges _ _) ?_)
  · infer_instance
  · infer_instance

/-- All free fillings of a prescribed shape, with exact deficit and non-seam mark set.
No separation condition is imposed on expanded rectangles. -/
def fillings (d a : ℕ) (F : Layout) (M : Finset ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (F.free a).powerset.filter (checkFilling d a F M)

theorem mem_fillings :
    B ∈ fillings d a F M ↔ (Rep.mk F B).InShape a ∧ (Rep.mk F B).edges a ∧
      (Rep.mk F B).deficits d a ∧ (Rep.mk F B).marks a = M := by
  rw [fillings, mem_filter, mem_powerset]
  exact ⟨fun h ↦ ⟨⟨h.2.1, h.1⟩, h.2.2⟩, fun h ↦ ⟨h.1.2, h.1.1, h.2⟩⟩

theorem expand_mem (ha : a < 4) (hk : i + 1 < F.k) (hz : i ∉ M)
    (h : B ∈ fillings d a F M) :
    expand F.k i B ∈ fillings d a (wider F) (M.image (shift i)) := by
  obtain ⟨hf, he, hd, hm⟩ := mem_fillings.mp h
  have hi : (Rep.mk F B).ZeroCol a i :=
    Rep.zeroCol_iff.mpr ⟨hk, by rwa [hm]⟩
  have h' : ((Rep.mk F B).stretch i).InShape a ∧ ((Rep.mk F B).stretch i).edges a ∧
      ((Rep.mk F B).stretch i).deficits d a ∧
      ((Rep.mk F B).stretch i).marks a = M.image (shift i) :=
    ⟨hf.stretch hk, Rep.stretch_edges hk he,
      (Rep.deficits_stretch_iff ha hf hi he d).mpr hd, (Rep.marks_stretch hi).trans
        (congrArg (image (shift i)) hm)⟩
  apply mem_fillings.mpr
  exact h'

theorem shrink_mem (ha : a < 4) (hk : i + 1 < F.k) (hz : i ∉ M)
    (h : B ∈ fillings d a (wider F) (M.image (shift i))) :
    shrink F.k i B ∈ fillings d a F M ∧ expand F.k i (shrink F.k i B) = B := by
  let R := Rep.mk (wider F) B
  let S := Rep.mk F (shrink F.k i B)
  obtain ⟨hf, he, hd, hm⟩ := mem_fillings.mp h
  have hz' : i ∉ M.image (shift i) := by
    intro h'
    obtain ⟨x, hx, hxi⟩ := mem_image.mp h'
    have heq : x = i := (shift_strict i).injective (hxi.trans (if_pos le_rfl).symm)
    exact hz (heq ▸ hx)
  have hz'' : i + 1 ∉ M.image (shift i) := by
    intro h'
    obtain ⟨x, _, hx⟩ := mem_image.mp h'
    unfold shift at hx
    split at hx <;> omega
  have hi : R.ZeroCol a i :=
    Rep.zeroCol_iff.mpr ⟨Nat.succ_lt_succ (by omega : i < F.k), hm.symm ▸ hz'⟩
  have hj : R.ZeroCol a (i + 1) := Rep.zeroCol_iff.mpr ⟨Nat.succ_lt_succ hk, hm.symm ▸ hz''⟩
  have hback : S.stretch i = R := Rep.stretch_contract ha hf he hi hj
  have hf' : S.InShape a := Rep.inShape_of_stretch hk (by rw [hback]; exact hf)
  have he' : S.edges a := Rep.edges_of_stretch hk (by rw [hback]; exact he)
  have hi' : S.ZeroCol a i := Rep.zero_of_stretch hk (by rw [hback]; exact hj)
  have hd' : S.deficits d a :=
    (Rep.deficits_stretch_iff ha hf' hi' he' d).mp (by rw [hback]; exact hd)
  have hm' : S.marks a = M := by
    apply image_injective (shift_strict i).injective
    rw [← Rep.marks_stretch hi', hback]
    exact hm
  exact ⟨mem_fillings.mpr ⟨hf', he', hd', hm'⟩, congrArg Rep.extra hback⟩

/-- Bijection on actual extra-cell subsets, with no vertical pattern assumptions. -/
def fillingsEquiv (d : ℕ) (ha : a < 4) (hk : i + 1 < F.k) (hz : i ∉ M) :
    ↥(fillings d a F M) ≃ ↥(fillings d a (wider F) (M.image (shift i))) where
  toFun b := ⟨_, expand_mem ha hk hz b.property⟩
  invFun b := ⟨_, (shrink_mem ha hk hz b.property).1⟩
  left_inv b := Subtype.ext (shrink_expand hk b.val)
  right_inv b := Subtype.ext (shrink_mem ha hk hz b.property).2

theorem card_fillings (d : ℕ) (ha : a < 4) (hk : i + 1 < F.k) (hz : i ∉ M) :
    (fillings d a F M).card = (fillings d a (wider F) (M.image (shift i))).card := by
  simpa using Fintype.card_congr (fillingsEquiv d ha hk hz)

end Horizontal
end P66

#print axioms P66.Rep.stretch_contract
#print axioms P66.Rep.contract_stretch
#print axioms P66.Horizontal.fillingsEquiv
#print axioms P66.Horizontal.card_fillings

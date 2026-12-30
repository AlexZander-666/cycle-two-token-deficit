import Vertical
open Finset
namespace P66

local instance dec (a d : ℕ) (F : Layout) : DecidablePred (fun B ↦ (Rep.mk F B).edges a ∧ (Rep.mk F B).deficits d a) :=
  fun B ↦ @instDecidableAnd _ _ (Rep.decidableEdges a ⟨F,B⟩) (by unfold Rep.deficits; infer_instance)

/-- Uncompressed choices with fixed full sides. -/
def fiber (d a : ℕ) (F : Layout) : Finset (Finset (ℕ × ℕ)) :=
  (F.free a).powerset.filter fun B ↦
    (Rep.mk F B).edges a ∧ (Rep.mk F B).deficits d a

theorem mem_fiber {F : Layout} {d a : ℕ} {B : Finset (ℕ × ℕ)} :
    B ∈ fiber d a F ↔ B ⊆ F.free a ∧ (Rep.mk F B).edges a ∧ (Rep.mk F B).deficits d a := by
  rw [fiber, mem_filter, mem_powerset]

namespace Vertical
variable {R : Rep} {F : Layout} {a i b j x d : ℕ}

def insertShape (F : Layout) (i b : ℕ) : Layout :=
  ⟨F.m + 1, F.k, insert (2*i+b) (F.full.map (rowEmb (2*i)))⟩

theorem full_iff :
    j ∈ (insertShape F i b).full ↔ j = 2*i+b ∨
      (j < 2*i ∧ j ∈ F.full) ∨ (2*i+2 ≤ j ∧ j-2 ∈ F.full) := by
  simp only [insertShape, mem_insert, mem_map, rowEmb, Function.Embedding.coeFn_mk]
  apply or_congr_right
  constructor
  · rintro ⟨y,h,rfl⟩
    unfold shift
    split
    · exact .inl ⟨‹_›, h⟩
    · exact .inr ⟨by omega, by simpa⟩
  · rintro (⟨hj,h⟩|⟨hj,h⟩)
    · exact ⟨j, h, if_pos hj⟩
    · exact ⟨j-2,h,by rw [shift, if_neg (by omega)];omega⟩

theorem isX_below (hj : j < i) :
    (insertShape F i b).isX j ↔ F.isX j := by
  simp only [Layout.isX, full_iff]
  simp [show 2*j ≠ 2*i+b by omega, show 2*j+1 ≠ 2*i+b by omega,
    show 2*j < 2*i by omega, show 2*j+1 < 2*i by omega,
    show ¬2*i+2 ≤ 2*j by omega,show ¬2*i+2 ≤ 2*j+1 by omega]

theorem isX_above (hb : b ≤ 1) (hj : i ≤ j) :
    (insertShape F i b).isX (j+1) ↔ F.isX j := by
  simp only [Layout.isX, full_iff]
  rw [show 2*(j+1)-2=2*j by omega, show 2*(j+1)+1-2=2*j+1 by omega]
  simp [show 2*(j+1) ≠ 2*i+b by omega, show 2*(j+1)+1 ≠ 2*i+b by omega,
    show ¬2*(j+1) < 2*i by omega, show ¬2*(j+1)+1 < 2*i by omega,
    show 2*i+2 ≤ 2*(j+1) by omega,show 2*i+2 ≤ 2*(j+1)+1 by omega]

theorem not_X (hb : b ≤ 1) : ¬(insertShape F i b).isX i := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl|rfl <;>
    simp [Layout.isX, full_iff]

theorem cell_before (hi : i ≤ F.m) (hj : j < 2*i) :
    (j,x) ∈ (insertShape F i b).cells a ↔ (j,x) ∈ F.cells a := by
  have h₁ : j < F.longRows a := by unfold Layout.longRows; omega
  have h₂ : j < (insertShape F i b).longRows a := by
    simp only [Layout.longRows, insertShape]; omega
  simp only [Layout.cells, mem_union, mem_product, mem_range, h₁, h₂, true_and]
  split <;> simp [insertShape, Layout.width, Layout.longRows]
  omega

theorem cell_after :
    (j+2,x) ∈ (insertShape F i b).cells a ↔ (j,x) ∈ F.cells a := by
  have hh : (insertShape F i b).longRows a = F.longRows a + 2 := height a i b ⟨F,∅⟩
  simp only [Layout.cells, mem_union, mem_product, mem_range, hh, Nat.add_lt_add_iff_right]
  split <;> simp [insertShape, Layout.width]

theorem free_map (hb : b ≤ 1) (hi : i ≤ F.m) :
    (insertShape F i b).free a = (F.free a).map (cellEmb (2*i)) := by
  ext ⟨j,x⟩
  rw [mem_shift, Layout.free, mem_filter]
  change (_ ∧ (2*(F.m+1) ≤ j ∨ (insertShape F i b).isX (j/2))) ↔ _
  by_cases hj : j < 2*i
  · rw [cell_before hi hj, isX_below (by omega : j/2 < i)]
    simp [Layout.free, hj, show ¬2*i+2 ≤ j by omega, show ¬2*(F.m+1) ≤ j by omega,
      show ¬2*F.m ≤ j by omega]
  by_cases hj' : j < 2*i+2
  · rw [show j/2=i by omega]
    simp [not_X hb, hj, show ¬2*i+2 ≤ j by omega, show ¬2*(F.m+1) ≤ j by omega]
  obtain ⟨l,rfl⟩ : ∃ l, j = l+2 := ⟨j-2,by omega⟩
  rw [cell_after, show (l+2)/2=l/2+1 by omega, isX_above hb (by omega : i ≤ l/2)]
  simp [Layout.free, hj, show 2*i+2 ≤ l+2 by omega, show 2*(F.m+1) ≤ l+2 ↔ 2*F.m ≤ l by omega]

def slice (S : Finset (ℕ × ℕ)) (j : ℕ) := S.filter fun z ↦ z.1/2=j

theorem slice_map (hb : b ≤ 1) :
    slice ((ins R i b).bits a) (if j < i then j else j+1) =
    (slice (R.bits a) j).map (cellEmb (2*i)) := by
  ext ⟨l,y⟩
  simp only [slice, mem_shift, mem_filter, mem_bits]
  split <;> grind only

theorem deficit_iff (hb : b ≤ 1) (hi : i ≤ R.shape.m) :
    (ins R i b).deficits d a ↔ R.deficits d a := by
  unfold Rep.deficits
  rw [size_iff hb]
  apply and_congr_right
  intro _
  have eq (t : ℕ) := congrArg Finset.card (slice_map (R := R) (a := a) (i := i)
    (j := t) hb)
  simp only [card_map] at eq
  change (∀ t ∈ range (R.shape.m+1), (insertShape R.shape i b).isX t →
    (slice ((ins R i b).bits a) t).card < R.shape.width a) ↔
    (∀ t ∈ range R.shape.m, R.shape.isX t → (slice (R.bits a) t).card < R.shape.width a)
  simp only [mem_range]
  constructor
  · intro h t ht ht'
    rw [← eq t]
    split
    · exact h _ (by omega) ((isX_below ‹_›).mpr ht')
    · exact h _ (by omega) ((isX_above hb (by omega)).mpr ht')
  · intro h t ht ht'
    by_cases hh : t < i
    · have e := eq t
      rw [if_pos hh] at e
      rw [e]
      exact h _ (by omega) ((isX_below hh).mp ht')
    by_cases he : t = i
    · subst t; exact (not_X hb ht').elim
    obtain ⟨l,rfl⟩ : ∃ l, t = l+1 := ⟨t-1, by omega⟩
    have e := eq l
    rw [if_neg (by omega : ¬ l < i)] at e
    rw [e]
    exact h _ (by omega) ((isX_above hb (by omega)).mp ht')

theorem safe_reverse (hb : b ≤ 1) (hi : 2*i < R.shape.longRows a)
    (he : (ins R i b).edges a) : safe R a i b := by
  constructor
  · intro hz ip x hx hm
    subst b
    have hh : 2*i-1 ∈ range ((ins R i 0).shape.longRows a - 1) := by
      rw [mem_range, height]; omega
    have hd : (2*i-1+1,x) ∈ (ins R i 0).bits a := by
      rw [show 2*i-1+1=2*i+0 by omega]
      exact (inserted (by decide : 0 ≤ 1) (by decide : 0 ≤ 1)).mpr ⟨rfl,hx⟩
    exact (he.1 _ hh x (mem_range.mpr hx) hd).1 ((below (by omega : 2*i-1 < 2*i)).mpr hm)
  · intro hz x hx hm
    subst b
    have hh : 2*i+1 ∈ range ((ins R i 1).shape.longRows a - 1) := by
      rw [mem_range, height]; omega
    have h := (above (le_refl 1) (le_refl (2*i))).mpr hm
    exact (he.1 _ hh x (mem_range.mpr hx) h).1
      ((inserted (le_refl 1) (le_refl 1)).mpr ⟨rfl,hx⟩)

def repeatable (F : Layout) (i b : ℕ) : Prop :=
  (i = 0 ∧ b = 0) ∨ (i < F.m ∧ 2*i+b ∈ F.full)

theorem safe_forward (hb : b ≤ 1) (hr : repeatable R.shape i b)
    (he : R.edges a) : safe R a i b := by
  rcases hr with ⟨rfl,rfl⟩|⟨hi,hf⟩
  · simp [safe]
  have hall (x : ℕ) (hx : x < R.shape.width a) : (2*i+b,x) ∈ R.bits a :=
    mem_union_right _ (mem_product.mpr ⟨hf,mem_range.mpr hx⟩)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl|rfl
  · exact lower_safe he (by unfold Layout.longRows;omega) hall
  · exact upper_safe he (by unfold Layout.longRows;omega) hall

theorem repeat_iff (hb : b ≤ 1) (hi : 2*i < R.shape.longRows a)
    (hr : repeatable R.shape i b) :
    (ins R i b).edges a ↔ R.edges a :=
  ⟨fun h ↦ (edges_iff hb hi (safe_reverse hb hi h)).mp h,
    fun h ↦ (edges_iff hb hi (safe_forward hb hr h)).mpr h⟩

theorem sub_map {α β : Type} {s : Finset α} {t : Finset β} {f : α ↪ β}
    (h : t ⊆ s.map f) : ∃ u ⊆ s, u.map f = t := by
  classical
  refine ⟨s.filter (fun x ↦ f x ∈ t),filter_subset _ _,?_⟩
  ext y
  simp only [mem_map, mem_filter]
  constructor
  · rintro ⟨x, ⟨_,hx⟩,rfl⟩; exact hx
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp (h hy)
    exact ⟨x,⟨hx,hy⟩,rfl⟩

theorem fiber_image (hb : b ≤ 1) (hi : 2*i < F.longRows a) (hr : repeatable F i b)
    (d : ℕ) :
    fiber d a (insertShape F i b) = (fiber d a F).image (Finset.map (cellEmb (2*i))) := by
  have him : i ≤ F.m := by unfold Layout.longRows at hi; split at hi <;> omega
  have diff (B : Finset (ℕ × ℕ)) :
      B.map (cellEmb (2*i)) ∈ fiber d a (insertShape F i b) ↔ B ∈ fiber d a F := by
    rw [mem_fiber, mem_fiber, free_map hb him, map_subset_map]
    exact and_congr Iff.rfl (and_congr
      (repeat_iff (R := ⟨F,B⟩) (a := a) hb hi hr)
      (deficit_iff (R := ⟨F,B⟩) (a := a) (d := d) hb him))
  ext B
  rw [mem_image]
  constructor
  · intro h
    have hsub := (mem_fiber.mp h).1
    rw [free_map hb him] at hsub
    obtain ⟨u,_,rfl⟩ := sub_map hsub
    exact ⟨u,(diff u).mp h,rfl⟩
  · rintro ⟨u,h,rfl⟩
    exact (diff u).mpr h

theorem fiber_card (hb : b ≤ 1) (hi : 2*i < F.longRows a) (hr : repeatable F i b)
    (d : ℕ) : (fiber d a (insertShape F i b)).card = (fiber d a F).card := by
  rw [fiber_image hb hi hr, card_image_of_injective _ (map_injective _)]

theorem initial_card (F : Layout) (d : ℕ) :
    (fiber d 0 (insertShape F 0 0)).card = (fiber d 0 F).card :=
  fiber_card (by decide) (by simp [Layout.longRows]) (.inl ⟨rfl,rfl⟩) d

end Vertical
end P66

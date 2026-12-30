import Actual
import VFiber
import Pair

namespace P66
open Finset

theorem bits_sub {F : Layout} {a : ℕ} {B : Finset (ℕ × ℕ)}
    (hf : F.full ⊆ range (2*F.m)) (hb : B ⊆ F.free a) :
    (Rep.mk F B).bits a ⊆ F.cells a := by
  rintro ⟨j,x⟩ hz
  rcases mem_union.mp hz with h|h
  · exact (mem_filter.mp (hb h)).1
  · have h' := mem_product.mp h
    have hj := mem_range.mp (hf h'.1)
    exact mem_union_left _ (mem_product.mpr
      ⟨mem_range.mpr (by unfold Layout.longRows; omega),h'.2⟩)

namespace Classify
attribute [local instance] P66.actualDecidable
variable {n d a : ℕ} {S : Finset (ℕ × ℕ)} {R : Rep}

def rows (F : Layout) (S : Finset (ℕ × ℕ)) (a : ℕ) :=
  (range (2*F.m)).filter fun j ↦ ∀ x ∈ range (F.width a), (j,x) ∈ S

def raw (n : ℕ) (S : Finset (ℕ × ℕ)) : Rep := ⟨actualLayout n,S⟩

def classify (n : ℕ) (S : Finset (ℕ × ℕ)) : Rep :=
  let F := actualLayout n
  let A := rows F S (n%4)
  ⟨{F with full := A}, S \ (A ×ˢ range n)⟩

theorem rows_iff (F : Layout) (a j : ℕ) (S : Finset (ℕ × ℕ)) :
    j ∈ rows F S a ↔ j < 2*F.m ∧ ∀ x < F.width a, (j,x) ∈ S := by
  simp [rows]

theorem full_sub (n : ℕ) (S : Finset (ℕ × ℕ)) :
    (classify n S).shape.full ⊆ range (2*(actualLayout n).m) := filter_subset _ _

theorem restore (n : ℕ) (S : Finset (ℕ × ℕ)) : (classify n S).bits (n%4) = S := by
  have h : rows (actualLayout n) S (n%4) ×ˢ range n ⊆ S := by
    rintro ⟨j,x⟩ hz
    obtain ⟨hj,hx⟩ := mem_product.mp hz
    exact ((rows_iff _ _ _ _).mp hj).2 _ ((actual_width n).symm ▸ mem_range.mp hx)
  change S \ _ ∪ (rows (actualLayout n) S (n%4) ×ˢ range ((actualLayout n).width (n%4))) = S
  rw [actual_width, sdiff_union_of_subset h]

theorem raw_bits (n : ℕ) (S : Finset (ℕ × ℕ)) : (raw n S).bits (n%4) = S :=
  actual_bits n S

theorem classify_edges (n : ℕ) (S : Finset (ℕ × ℕ)) :
    (classify n S).edges (n%4) ↔ (raw n S).edges (n%4) := by
  unfold Rep.edges
  dsimp only
  rw [restore, raw_bits]
  rfl

theorem classify_full (n i : ℕ) (S : Finset (ℕ × ℕ)) :
    i ∈ (classify n S).shape.full ↔
    i < 2*(actualLayout n).m ∧ (raw n S).rowFull (n%4) i := by
  unfold Rep.rowFull
  rw [raw_bits]
  exact rows_iff _ _ _ _

theorem extra_sub (hn : 3 ≤ n) (h : S ∈ actual n d) :
    (classify n S).extra ⊆ (classify n S).shape.free (n%4) := by
  rw [actual,mem_filter,mem_powerset] at h
  have hc := h.1
  have he : (raw n S).edges (n%4) := h.2.1
  have hk : 1 ≤ (raw n S).shape.k := by simp only [raw, actualLayout]; omega
  rintro ⟨j,x⟩ hz
  obtain ⟨hS,hnot⟩ := mem_sdiff.mp hz
  have hx : x < n := by
    have hm := hc hS
    rw [Layout.cells, actual_width] at hm
    rcases mem_union.mp hm with h1|h1
    · exact mem_range.mp (mem_product.mp h1).2
    split at h1
    · have := mem_range.mp (mem_product.mp h1).2
      simp only [actualLayout] at this
      omega
    · simp at h1
  refine mem_filter.mpr ⟨hc hS, ?_⟩
  change 2*(actualLayout n).m ≤ j ∨ _
  by_cases hh : 2*(actualLayout n).m ≤ j
  · exact Or.inl hh
  right
  have hf : j ∉ (classify n S).shape.full := fun hj ↦ hnot (mem_product.mpr ⟨hj,mem_range.mpr hx⟩)
  have hj : j < (raw n S).shape.longRows (n%4) := by
    unfold Layout.longRows raw
    dsimp only
    omega
  have hx' : x < (raw n S).shape.width (n%4) := (actual_width n).symm ▸ hx
  have hsel : (j,x) ∈ (raw n S).bits (n%4) := by rwa [raw_bits]
  constructor
  · intro hl
    have hv := ((classify_full n _ S).mp hl).2
    by_cases heq : j = 2*(j/2)
    · exact hf (heq.symm ▸ hl)
    have adj := he.1 (2*(j/2)) (mem_range.mpr (by omega)) x (mem_range.mpr hx')
    exact (adj (by rwa [show 2*(j/2)+1=j by omega])).1 (hv x hx')
  · intro hu
    have hv := ((classify_full n _ S).mp hu).2
    by_cases heq : j = 2*(j/2)+1
    · exact hf (heq.symm ▸ hu)
    have hj' : j+1 < (raw n S).shape.longRows (n%4) := by
      unfold Layout.longRows raw
      dsimp only
      omega
    exact (he.1 j (mem_range.mpr (by omega)) x (mem_range.mpr hx')
      (by rw [show j+1=2*(j/2)+1 by omega]; exact hv _ hx')).1 hsel

theorem classified_deficits (hn : 3 ≤ n) (h : S ∈ actual n d) :
    (classify n S).deficits d (n%4) := by
  rw [actual,mem_filter,mem_powerset] at h
  have he : (raw n S).edges (n%4) := h.2.1
  have hk : 1 ≤ (raw n S).shape.k := by simp only [raw, actualLayout]; omega
  have hc : (raw n S).bits (n%4) ⊆ (raw n S).shape.cells (n%4) := by
    rw [raw_bits]; exact h.1
  constructor
  · rw [restore, h.2.2]
    exact (actual_capacity hn).symm
  intro i hi hx
  have hi' : i < (actualLayout n).m := mem_range.mp hi
  rw [restore, ← raw_bits n S]
  apply lt_of_le_of_ne (Rep.pair_capacity hk hc he hi')
  intro heq
  rcases (Rep.pair_full_iff hk hc he hi').mp heq with hl|hu
  · exact hx.1 ((classify_full n _ S).mpr ⟨by omega,hl⟩)
  · exact hx.2 ((classify_full n _ S).mpr ⟨by omega,hu⟩)

theorem classified_mem (hn : 3 ≤ n) (h : S ∈ actual n d) :
    (classify n S).extra ∈ fiber d (n%4) (classify n S).shape := by
  refine mem_fiber.mpr ⟨extra_sub hn h, (classify_edges n S).mpr ?_, classified_deficits hn h⟩
  rw [actual,mem_filter] at h
  exact h.2.1

theorem recover_rows (hk : 1 ≤ R.shape.k) (hf : R.shape.full ⊆ range (2*R.shape.m))
    (hb : R.extra ∈ fiber d a R.shape) :
    rows R.shape (R.bits a) a = R.shape.full := by
  obtain ⟨hsub,he,hd⟩ := mem_fiber.mp hb
  have hc := bits_sub hf hsub
  have row (j : ℕ) (hj : j ∈ R.shape.full) : R.rowFull a j :=
    fun _ hx ↦ mem_union_right _ (mem_product.mpr ⟨hj,mem_range.mpr hx⟩)
  ext j
  rw [rows_iff]
  constructor
  · rintro ⟨hj,hj'⟩
    have hi : j/2 < R.shape.m := by omega
    have hi' := mem_range.mpr hi
    have hem := Rep.pair_sides_exclusive hk he hi
    by_contra hn
    have hx : R.shape.isX (j/2) := by
      constructor
      · intro hlo
        by_cases h0 : j = 2*(j/2)
        · exact hn (h0.symm ▸ hlo)
        exact hem (row _ hlo) (by rw [show 2*(j/2)+1=j by omega];exact hj')
      · intro hup
        by_cases h1 : j = 2*(j/2)+1
        · exact hn (h1.symm ▸ hup)
        exact hem (by rw [show 2*(j/2)=j by omega];exact hj') (row _ hup)
    have hg := hd.2 _ hi' hx
    apply (ne_of_lt hg)
    apply (Rep.pair_full_iff hk hc he hi).mpr
    by_cases hz : j = 2*(j/2)
    · left; rw [← hz]; exact hj'
    · right; rw [show 2*(j/2)+1=j by omega];exact hj'
  · intro h
    exact ⟨mem_range.mp (hf h),row j h⟩

theorem recover_extra (hf : R.shape.full ⊆ range (2*R.shape.m)) (hb : R.extra ⊆ R.shape.free a) :
    R.bits a \ (R.shape.full ×ˢ range (R.shape.width a)) = R.extra := by
  have hdis : Disjoint R.extra (R.shape.full ×ˢ range (R.shape.width a)) := by
    rw [disjoint_left]
    rintro ⟨j,x⟩ h he
    obtain ⟨hj,hx⟩ := mem_product.mp he
    have hh := (mem_filter.mp (hb h)).2
    change 2*R.shape.m ≤ j ∨ R.shape.isX (j/2) at hh
    rcases hh with h'|h'
    · exact (not_lt_of_ge h') (mem_range.mp (hf hj))
    · by_cases hz : j = 2*(j/2)
      · exact h'.1 (hz ▸ hj)
      · exact h'.2 ((show j = 2*(j/2)+1 by omega) ▸ hj)
  ext x
  simp only [Rep.bits, mem_sdiff, mem_union]
  exact ⟨fun h ↦ h.1.resolve_right h.2, fun h ↦ ⟨.inl h,disjoint_left.mp hdis h⟩⟩

end Classify
end P66

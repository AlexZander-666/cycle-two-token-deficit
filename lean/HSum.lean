import HorizontalInverse
import VFiber
import Marks
import LayoutRun
import Gap

/-! # Horizontal sums indexed by the set of marked non-seam columns -/

namespace P66.HSum
open Finset Horizontal

variable {a d k : ℕ} {F : Layout} {B : Finset (ℕ × ℕ)} {M : Finset ℕ} {R : Rep}

def bounded (d a k : ℕ) : Finset (Finset ℕ) :=
  (range (k - 1)).powerset.filter fun M ↦ M.card ≤ 2 * d + if a = 3 then 1 else 0

def reduced (d a k : ℕ) : Finset (Finset ℕ) :=
  (bounded d a k).filter fun M ↦ ∀ i ∈ range (k - 2), i ∈ M ∨ i + 1 ∈ M

theorem mem_bounded :
    M ∈ bounded d a k ↔ M ⊆ range (k - 1) ∧ M.card ≤ 2 * d + if a = 3 then 1 else 0 := by
  rw [bounded, mem_filter, mem_powerset]

theorem mem_reduced :
    M ∈ reduced d a k ↔ M ∈ bounded d a k ∧ Gap.Separated k M := by
  rw [reduced, mem_filter]
  rfl

theorem bits_subset (hf : R.InShape a) : R.bits a ⊆ R.shape.cells a := by
  intro z hz
  rcases mem_union.mp hz with hz | hz
  · exact (mem_filter.mp (hf.2 hz)).1
  · obtain ⟨hr, hx⟩ := mem_product.mp hz
    have h : z.1 < 2 * R.shape.m := mem_range.mp (hf.1 hr)
    exact mem_union.mpr (.inl (mem_product.mpr
      ⟨mem_range.mpr (by unfold Layout.longRows; omega), hx⟩))

theorem fiber_filter (d a : ℕ) (hs : F.full ⊆ range (2 * F.m)) (M : Finset ℕ) :
    ((fiber d a F).filter fun B ↦ (Rep.mk F B).marks a = M) = fillings d a F M := by
  ext B
  rw [mem_filter, mem_fiber, mem_fillings]
  exact ⟨fun h ↦ ⟨⟨hs, h.1.1⟩, h.1.2.1, h.1.2.2, h.2⟩,
    fun h ↦ ⟨⟨h.1.2, h.2.1, h.2.2.1⟩, h.2.2.2⟩⟩

theorem marks_of_fiber (ha : a < 4) (hk : 1 ≤ F.k) (hs : F.full ⊆ range (2 * F.m))
    (hB : B ∈ fiber d a F) : (Rep.mk F B).marks a ∈ bounded d a F.k := by
  obtain ⟨hb, he, hd⟩ := mem_fiber.mp hB
  have hf : (Rep.mk F B).InShape a := ⟨hs, hb⟩
  refine mem_bounded.mpr ⟨?_, Rep.marks_bound ha hk (bits_subset hf) he hd⟩
  unfold Rep.marks
  exact filter_subset _ _

/-- Partition the uncompressed fiber using the proved vacancy bound. -/
theorem card_fiber (d : ℕ) (ha : a < 4) (hk : 1 ≤ F.k) (hs : F.full ⊆ range (2 * F.m)) :
    (fiber d a F).card =
      ∑ M ∈ bounded d a F.k, (fillings d a F M).card := by
  have hm : Set.MapsTo (fun B ↦ (Rep.mk F B).marks a)
      ↑(fiber d a F) ↑(bounded d a F.k) :=
    fun _ hb ↦ marks_of_fiber ha hk hs hb
  rw [card_eq_sum_card_fiberwise hm]
  exact sum_congr rfl fun M _ ↦ congrArg Finset.card (fiber_filter d a hs M)

/-- The marked-set weight obeys the stability input to the gap compression theorem. -/
theorem stable (d : ℕ) (ha : a < 4) (F : Layout) :
    Gap.Stable (fun k M ↦ (fillings d a { F with k := k } M).card) := by
  intro k M i _ _ hi hz
  exact (card_fillings (F := { F with k := k }) d ha
    (show i + 1 < k by omega) hz).symm

/-- The term is constant throughout a fixed layout and mark set. -/
def tableKey (F : Layout) (M : Finset ℕ) : Term :=
  ⟨F.numX, F.full.card, M.card, F.k - 1 - M.card⟩

theorem valid_of_reduced (hF : F ∈ Layout.enumerate d a) (hM : M ∈ reduced d a F.k) :
    (tableKey F M).Valid a d := by
  obtain ⟨_, _, _, hs, hp⟩ := Layout.mem_enumerate.mp hF
  obtain ⟨hm, hz⟩ := mem_reduced.mp hM
  obtain ⟨hsub, hbound⟩ := mem_bounded.mp hm
  exact ⟨hp.2.2.1, LayoutRun.layout_full_bound hs hp, hbound, Gap.unmarked_bound hsub hz⟩

theorem marks_of_rep (hR : R ∈ representatives d a) :
    R.marks a ∈ reduced d a R.shape.k := by
  have h := (mem_representatives.mp hR).2.2
  refine mem_reduced.mpr ⟨mem_bounded.mpr ⟨?_, h.2.2.2.2.2.1⟩, h.2.2.1⟩
  unfold Rep.marks
  exact filter_subset _ _

theorem rep_of_filling (hF : F ∈ Layout.enumerate d a) (hM : M ∈ reduced d a F.k)
    (hb : B ∈ fillings d a F M) : Rep.mk F B ∈ representatives d a := by
  obtain ⟨hf, he, hd, hm⟩ := mem_fillings.mp hb
  refine mem_representatives.mpr ⟨hF, hf.2, he, hd, ?_, ?_⟩
  · change Gap.Separated F.k ((Rep.mk F B).marks a)
    rw [hm]
    exact (mem_reduced.mp hM).2
  · change (tableKey F ((Rep.mk F B).marks a)).Valid a d
    rw [hm]
    exact valid_of_reduced hF hM

theorem reps_at (hF : F ∈ Layout.enumerate d a) (hM : M ∈ reduced d a F.k) :
    (((representatives d a).filter fun R ↦ R.shape = F).filter fun R ↦ R.marks a = M) =
      (fillings d a F M).image (Rep.mk F) := by
  ext R
  rw [mem_filter, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨hR, rfl⟩, hm⟩
    have h := (mem_representatives.mp hR).2.2
    exact ⟨R.extra, mem_fillings.mpr ⟨Rep.inShape_of_mem hR, h.1, h.2.1, hm⟩, rfl⟩
  · rintro ⟨B, hb, rfl⟩
    exact ⟨⟨rep_of_filling hF hM hb, rfl⟩, (mem_fillings.mp hb).2.2.2⟩

/-- No separate term-validity filter occurs on the right. All enumerated layouts
and reduced marked sets satisfy those bounds. -/
theorem sum_representatives (d a : ℕ) (f : Term → ℕ) :
    ∑ R ∈ representatives d a, f (R.key a) =
      ∑ F ∈ Layout.enumerate d a, ∑ M ∈ reduced d a F.k,
        (fillings d a F M).card * f (tableKey F M) := by
  have h1 : ∀ R ∈ representatives d a, R.shape ∈ Layout.enumerate d a :=
    fun _ h ↦ (mem_representatives.mp h).1
  rw [← sum_fiberwise_of_maps_to (g := Rep.shape) h1]
  apply sum_congr rfl
  intro F hF
  have h2 : ∀ R ∈ (representatives d a).filter (fun R ↦ R.shape = F),
      R.marks a ∈ reduced d a F.k := by
    intro R h
    obtain ⟨hr, rfl⟩ := mem_filter.mp h
    exact marks_of_rep hr
  rw [← sum_fiberwise_of_maps_to (g := Rep.marks a) h2]
  apply sum_congr rfl
  intro M hM
  rw [reps_at hF hM, sum_image (fun _ _ _ _ h ↦ congrArg Rep.extra h)]
  apply sum_const_nat
  intro B hB
  change f (tableKey F ((Rep.mk F B).marks a)) = _
  rw [(mem_fillings.mp hB).2.2.2]

theorem weight_sum (d a q : ℕ) :
    ∑ R ∈ representatives d a, (R.key a).weight a q =
      ∑ F ∈ Layout.enumerate d a, ∑ M ∈ reduced d a F.k,
        (fillings d a F M).card * (tableKey F M).weight a q :=
  sum_representatives d a (Term.weight a q)

theorem table_sum (d a q : ℕ) :
    tableCount a q (generate d a) Prod.fst Prod.snd =
      ∑ F ∈ Layout.enumerate d a, ∑ M ∈ reduced d a F.k,
        (fillings d a F M).card * (tableKey F M).weight a q :=
  (tableCount_generate d a q).trans (weight_sum d a q)

end P66.HSum

#print axioms P66.HSum.card_fiber
#print axioms P66.HSum.stable
#print axioms P66.HSum.valid_of_reduced
#print axioms P66.HSum.weight_sum
#print axioms P66.HSum.table_sum

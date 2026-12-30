import Tail

/-!
# Unoptimised finite representative enumeration

Ordinary pair i uses rows 2i and 2i+1. A full pair is encoded by the number
of its occupied row in `Layout.full`. An X pair has neither row in that set.
The positions on a long row are A, B, and (for odd residues) T in that order.
Rows and positions are zero based. The final column is always retained.

Only cells not already determined by the row pattern are enumerated. At residue zero
the initial L run is absent. The grouped weight accounts for both choices of this run.
-/

namespace P66
open Finset

/-- m compressed ordinary pairs, k columns, and the occupied rows of all full pairs. -/
structure Layout where
  m : ℕ
  k : ℕ
  full : Finset ℕ
  deriving DecidableEq

/-- The stored cells are exactly the selected cells outside the full ordinary pairs. -/
structure Rep where
  shape : Layout
  extra : Finset (ℕ × ℕ)
  deriving DecidableEq

namespace Layout

def width (a : ℕ) (F : Layout) : ℕ := 2 * F.k + a % 2

def longRows (a : ℕ) (F : Layout) : ℕ :=
  2 * F.m + if a = 0 ∨ a = 3 then 1 else 0

/-- Number of deficient ordinary pairs. -/
def numX (F : Layout) : ℕ := F.m - F.full.card

abbrev isX (F : Layout) (i : ℕ) : Prop := 2 * i ∉ F.full ∧ 2 * i + 1 ∉ F.full

/-- Full pairs within a compressed run can only occur as L, U or LU. -/
abbrev pattern (d a : ℕ) (F : Layout) : Prop :=
  (a = 0 → 0 ∉ F.full) ∧ (a = 1 → 0 < F.m) ∧ F.numX ≤ d ∧
  (∀ i ∈ range F.m, 2 * i ∈ F.full → 2 * i + 1 ∉ F.full) ∧
  (∀ i ∈ range (F.m - 1),
    (2 * i ∈ F.full → 2 * i + 2 ∉ F.full) ∧
    (2 * i + 1 ∈ F.full → F.isX (i + 1)))

/-- The widths and compressed heights vary independently. -/
def enumerate (d a : ℕ) : Finset Layout :=
  ((range (3 * d + 3)).biUnion fun m ↦
    (Icc 1 (4 * d + 4)).biUnion fun k ↦
      (range (2 * m)).powerset.image (Layout.mk m k)).filter (fun F ↦ F.pattern d a)

theorem mem_enumerate {d a : ℕ} {F : Layout} :
    F ∈ enumerate d a ↔ F.m ≤ 3 * d + 2 ∧ 1 ≤ F.k ∧ F.k ≤ 4 * d + 4 ∧
      F.full ⊆ range (2 * F.m) ∧ F.pattern d a := by
  rw [enumerate, mem_filter]
  constructor
  · rintro ⟨h, hp⟩
    obtain ⟨m, hm, h⟩ := mem_biUnion.mp h
    obtain ⟨k, hk, h⟩ := mem_biUnion.mp h
    obtain ⟨f, hf, rfl⟩ := mem_image.mp h
    exact ⟨Nat.le_of_lt_succ (mem_range.mp hm), (mem_Icc.mp hk).1, (mem_Icc.mp hk).2,
      mem_powerset.mp hf, hp⟩
  · rintro ⟨hm, hk, hk', hf, hp⟩
    exact ⟨mem_biUnion.mpr ⟨F.m, mem_range.mpr (Nat.lt_succ_of_le hm),
      mem_biUnion.mpr ⟨F.k, mem_Icc.mpr ⟨hk, hk'⟩, mem_image.mpr
        ⟨F.full, mem_powerset.mpr hf, rfl⟩⟩⟩, hp⟩

/-- All long cells and, at even residues, the separate diameter row. -/
def cells (a : ℕ) (F : Layout) : Finset (ℕ × ℕ) :=
  (range (F.longRows a) ×ˢ range (F.width a)) ∪
  (if a % 2 = 0 then {F.longRows a} ×ˢ range F.k else ∅)

/-- Neither side of a full ordinary pair is free. -/
def free (a : ℕ) (F : Layout) : Finset (ℕ × ℕ) :=
  (F.cells a).filter fun z ↦ 2 * F.m ≤ z.1 ∨ F.isX (z.1 / 2)

def capacity (a : ℕ) (F : Layout) : ℕ :=
  F.m * F.width a + if a = 0 then F.width a else if a = 1 then 0 else F.k

end Layout

namespace Rep

/-- Full occupancy, including forced bits. -/
def bits (a : ℕ) (R : Rep) : Finset (ℕ × ℕ) :=
  R.extra ∪ (R.shape.full ×ˢ range (R.shape.width a))

/-- Adjacent long rows, the diameter interface (if present), and the odd top cycle.
For m = 0 at residue 2 the diameter row has no lower neighbour. -/
abbrev edges (a : ℕ) (R : Rep) : Prop :=
  let F := R.shape
  let L := F.longRows a
  let N := F.width a
  let B := R.bits a
  (∀ j ∈ range (L - 1), ∀ x ∈ range N, (j + 1, x) ∈ B →
    (j, x) ∉ B ∧ (j, (x + 1) % N) ∉ B) ∧
  (a % 2 = 0 ∧ 0 < L → ∀ i ∈ range F.k, (L, i) ∈ B →
    (L - 1, i) ∉ B ∧ (L - 1, F.k + i) ∉ B ∧
    (L - 1, (i + 1) % F.k) ∉ B ∧ (L - 1, F.k + (i + 1) % F.k) ∉ B) ∧
  (a % 2 = 1 → ∀ x ∈ range N, (L - 1, x) ∈ B → (L - 1, (x + F.k) % N) ∉ B)

instance decidableEdges (a : ℕ) (R : Rep) : Decidable (R.edges a) := by
  unfold Rep.edges
  dsimp only
  refine @instDecidableAnd _ _ ?_ ?_
  · infer_instance
  · refine @instDecidableAnd _ _ ?_ ?_ <;> infer_instance

/-- X must be strictly below capacity. Total loss is checked without extra witnesses. -/
abbrev deficits (d a : ℕ) (R : Rep) : Prop :=
  (R.bits a).card + d = R.shape.capacity a ∧
  ∀ i ∈ range R.shape.m, R.shape.isX i →
    ((R.bits a).filter fun z ↦ z.1 / 2 = i).card < R.shape.width a

/-- A positive marking at a non-seam column. The final column is never tested.
Only the ordinary pairs mark at residue one, even on the paired odd top. -/
abbrev marked (a : ℕ) (R : Rep) (i : ℕ) : Prop :=
  let F := R.shape
  let B := R.bits a
  let j := 2 * F.m
  (∃ t ∈ range F.m, ∃ x ∈ ({i, F.k + i} : Finset ℕ),
    ((2 * t, x) ∉ B ∧ (2 * t + 1, x) ∉ B) ∨
    ((2 * t + 1, x) ∉ B ∧ (2 * t, x + 1) ∉ B)) ∨
  (a = 0 ∧ ((j, i) ∉ B ∨ (j, F.k + i) ∉ B)) ∨
  (a = 2 ∧ (j, i) ∉ B) ∨
  (a = 3 ∧ (j, i) ∉ B ∧ ((j, F.k + i) ∉ B ∨ (j, F.k + i + 1) ∉ B))

def marks (a : ℕ) (R : Rep) : Finset ℕ :=
  (range (R.shape.k - 1)).filter (fun i ↦ R.marked a i)

def key (a : ℕ) (R : Rep) : Term :=
  ⟨R.shape.numX, R.shape.full.card, (R.marks a).card, R.shape.k - 1 - (R.marks a).card⟩

abbrev separated (a : ℕ) (R : Rep) : Prop :=
  ∀ i ∈ range (R.shape.k - 2), i ∈ R.marks a ∨ i + 1 ∈ R.marks a

abbrev accepts (d a : ℕ) (R : Rep) : Prop :=
  R.edges a ∧ R.deficits d a ∧ R.separated a ∧ (R.key a).Valid a d

end Rep

local instance (a d : ℕ) (T : Term) : Decidable (T.Valid a d) := by
  unfold Term.Valid
  infer_instance

instance Rep.decidableAccepts (d a : ℕ) (R : Rep) : Decidable (R.accepts d a) := by
  unfold Rep.accepts
  infer_instance

/-- Exhaustive enumeration. Filter each rectangle before taking the union. -/
def representatives (d a : ℕ) : Finset Rep :=
  (Layout.enumerate d a).biUnion fun F ↦
    ((F.free a).powerset.image (Rep.mk F)).filter (fun R ↦ R.accepts d a)

theorem mem_representatives {d a : ℕ} {R : Rep} :
    R ∈ representatives d a ↔ R.shape ∈ Layout.enumerate d a ∧
      R.extra ⊆ R.shape.free a ∧ R.accepts d a := by
  rw [representatives, mem_biUnion]
  constructor
  · rintro ⟨F, hF, h⟩
    obtain ⟨hb', hR⟩ := mem_filter.mp h
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hb'
    exact ⟨hF, mem_powerset.mp hb, hR⟩
  · rintro ⟨hF, hb, hR⟩
    exact ⟨R.shape, hF, mem_filter.mpr ⟨mem_image.mpr
      ⟨R.extra, mem_powerset.mpr hb, rfl⟩, hR⟩⟩

/-- Group equal table keys by their actual number of representatives. -/
def aggregate (a : ℕ) (S : Finset Rep) : Finset (Term × ℕ) :=
  (S.image (Rep.key a)).image fun t ↦ (t, (S.filter fun R ↦ R.key a = t).card)

def generate (d a : ℕ) : Finset (Term × ℕ) := aggregate a (representatives d a)

theorem mem_generate {d a : ℕ} {z : Term × ℕ} :
    z ∈ generate d a ↔ (∃ R ∈ representatives d a, R.key a = z.1) ∧
      z.2 = ((representatives d a).filter fun R ↦ R.key a = z.1).card := by
  rw [generate, aggregate, mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨mem_image.mp ht, rfl⟩
  · rintro ⟨ht, hc⟩
    exact ⟨z.1, mem_image.mpr ht, Prod.ext rfl hc.symm⟩

theorem bounds (d : ℕ) : ∀ a < 4, ∀ z ∈ generate d a, z.1.Valid a d := by
  intro a _ z hz
  obtain ⟨R, hR, he⟩ := (mem_generate.mp hz).1
  rw [← he]
  exact (mem_representatives.mp hR).2.2.2.2.2

/-- Grouping preserves any additive sum depending only on the key. -/
theorem sum_aggregate {M : Type*} [AddCommMonoid M] (a : ℕ) (S : Finset Rep) (f : Term → M) :
    ∑ z ∈ aggregate a S, z.2 • f z.1 = ∑ R ∈ S, f (R.key a) := by
  rw [aggregate, sum_image (fun _ _ _ _ h ↦ congrArg Prod.fst h)]
  have hm : ∀ R ∈ S, R.key a ∈ S.image (Rep.key a) := fun R hR ↦ mem_image_of_mem _ hR
  simpa only [sum_const] using sum_fiberwise_of_maps_to' hm f

/-- The aggregated natural-valued count is exactly the sum over the original representatives. -/
theorem tableCount_generate (d a q : ℕ) :
    tableCount a q (generate d a) Prod.fst Prod.snd =
      ∑ R ∈ representatives d a, (R.key a).weight a q := by
  simpa only [tableCount, generate, nsmul_eq_mul, Nat.cast_id] using
    sum_aggregate a (representatives d a) (Term.weight a q)

end P66

#print axioms P66.Layout.mem_enumerate
#print axioms P66.mem_representatives
#print axioms P66.mem_generate
#print axioms P66.bounds
#print axioms P66.tableCount_generate

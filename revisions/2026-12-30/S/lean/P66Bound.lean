import P66Cases

/-! Trial assignments before testing edges, loss or column separation.
The four possible prefixes include both choices at the first interval,
also at residue zero. No claim is made about the cost of Layout.enumerate. -/
namespace P66.Bound
open Finset LayoutRun LayoutRun.Tag

def blocks : Finset (List Tag) := {[], [L], [U], [L,U]}

def skeletons : ℕ → Finset (List Tag)
  | 0 => blocks
  | r+1 => (blocks ×ˢ skeletons r).image fun z => z.1 ++ (X :: z.2)

theorem blocks_size : blocks.card = 4 := by decide

theorem choices (r : ℕ) : (skeletons r).card ≤ 4^(r+1) := by
  induction r with
  | zero => exact blocks_size.le
  | succ r ih =>
    rw [skeletons]
    refine card_image_le.trans ?_
    rw [card_product, blocks_size, pow_succ _ (r+1), mul_comm]
    exact Nat.mul_le_mul_right 4 ih

theorem dimensions {r : ℕ} {xs : List Tag} (h : xs ∈ skeletons r) :
    numX xs = r ∧ xs.length ≤ 3*r+2 := by
  induction r generalizing xs with
  | zero =>
    simp only [skeletons, blocks, mem_insert, mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide
  | succ r ih =>
    rw [skeletons] at h
    obtain ⟨⟨b,ys⟩,hm,rfl⟩ := mem_image.mp h
    obtain ⟨hb,hy⟩ := mem_product.mp hm
    change ys ∈ skeletons r at hy
    specialize ih hy
    simp only [blocks, mem_insert, mem_singleton] at hb
    rcases hb with rfl|rfl|rfl|rfl <;>
      simp [numX_cons,full,ih.1] <;> omega

theorem add_block {ys b : List Tag} (hb : b ∈ blocks)
    (hy : ys ∈ skeletons (numX ys)) :
    b ++ (X :: ys) ∈ skeletons (numX ys + 1) := by
  rw [skeletons]
  exact mem_image.mpr ⟨(b,ys),mem_product.mpr ⟨hb,hy⟩,rfl⟩

theorem parse (xs : List Tag) (hg : good xs) (hr : Runs.reduced full xs) :
    xs ∈ skeletons (numX xs) := by
  match xs with
  | [] | [L] | [U] | [L,U] => decide
  | X :: ys =>
    simpa [numX_cons, full] using add_block (b := []) (by decide) (parse ys hg.2 hr.2)
  | L :: X :: ys =>
    simpa [numX_cons, full] using add_block (b := [L]) (by decide) (parse ys hg.2.2 hr.2.2)
  | U :: X :: ys =>
    simpa [numX_cons, full] using add_block (b := [U]) (by decide) (parse ys hg.2.2 hr.2.2)
  | L :: U :: X :: ys =>
    simpa [numX_cons, full] using add_block (b := [L,U]) (by decide) (parse ys hg.2.2.2 hr.2.2.2)
  | L :: L :: _ | U :: U :: _ => exact (hr.1 rfl rfl).elim
  | U :: L :: _ => exact (hg.1 rfl rfl).elim
  | L :: U :: U :: _ => exact (hr.2.1 rfl rfl).elim
  | L :: U :: L :: _ => exact (hg.2.1 rfl rfl).elim

def layouts (d : ℕ) :=
  range 4 ×ˢ ((range (d+1)).biUnion skeletons)

theorem binomial (d : ℕ) :
    4 * (∑ r ∈ range (d+1), 4^(r+1)) ≤
    4 * (∑ r ∈ range (d+1), d.choose r * 4^(r+1)) ∧
    4 * (∑ r ∈ range (d+1), d.choose r * 4^(r+1)) = 16 * 5^d := by
  constructor
  · apply Nat.mul_le_mul_left
    apply sum_le_sum
    intro r hr
    have hh := Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hr))
    exact Nat.le_mul_of_pos_left _ hh
  · rw [show (5:ℕ) = 4+1 from rfl, add_pow, mul_sum, mul_sum]
    apply sum_congr rfl
    intro r _
    simp only [pow_succ, one_pow, mul_one, Nat.cast_id]
    ring

theorem layout_count (d : ℕ) :
    (layouts d).card ≤ 4 * (∑ r ∈ range (d+1), 4^(r+1)) := by
  rw [layouts,card_product,card_range]
  exact Nat.mul_le_mul_left _ (card_biUnion_le.trans (sum_le_sum fun r _ => choices r))

theorem limits {d a k : ℕ} {xs : List Tag} (h : (a,xs) ∈ layouts d) (hk : k ≤ 4*d+4) :
    (layout k xs).longRows a + 1 ≤ 6*d+6 ∧ (layout k xs).width a ≤ 8*d+9 := by
  obtain ⟨r,hr,hx⟩ := mem_biUnion.mp (mem_product.mp h).2
  have hlen : xs.length ≤ 3*r+2 := (dimensions hx).2
  have := mem_range.mp hr
  simp only [layout, Layout.longRows, Layout.width]
  split <;> omega

theorem free_cells {d a k : ℕ} {xs : List Tag} (h : (a,xs) ∈ layouts d) (hk : k ≤ 4*d+4) :
    ((layout k xs).free a).card ≤ (6*d+6)*(8*d+9) := by
  obtain ⟨hh,hw⟩ := limits h hk
  let F := layout k xs
  have hs : F.free a ⊆ range (F.longRows a + 1) ×ˢ range (F.width a) := by
    rintro ⟨j,x⟩ hx
    have hc := (mem_filter.mp hx).1
    simp only [Layout.cells, mem_union, mem_product, mem_range] at hc ⊢
    rcases hc with ⟨hj,hl⟩|hd
    · exact ⟨by omega,hl⟩
    · split at hd
      · simp only [mem_product,mem_singleton,mem_range] at hd
        unfold Layout.width
        omega
      · simp at hd
  refine (card_le_card hs).trans ?_
  rw [card_product,card_range,card_range]
  exact Nat.mul_le_mul hh hw

def attempts (d : ℕ) : Finset (ℕ × Rep) :=
  (layouts d ×ˢ Icc 1 (4*d+4)).biUnion fun z =>
    let F := layout z.2 z.1.2
    (F.free z.1.1).powerset.image fun B => (z.1.1, Rep.mk F B)

theorem before_tests {d a k : ℕ} (ha : a < 4) (hk : 1 ≤ k) (hK : k ≤ 4*d+4)
    {xs : List Tag} (hn : numX xs ≤ d) (hg : good xs) (hr : Runs.reduced full xs)
    {B : Cases.Board} (hb : B ⊆ (layout k xs).free a) :
    (a,Rep.mk (layout k xs) B) ∈ attempts d := by
  have h : (a,xs) ∈ layouts d := mem_product.mpr ⟨mem_range.mpr ha,
    mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le hn),parse xs hg hr⟩⟩
  exact mem_biUnion.mpr ⟨((a,xs),k),mem_product.mpr ⟨h,mem_Icc.mpr ⟨hk,hK⟩⟩,
    mem_image.mpr ⟨_,mem_powerset.mpr hb,rfl⟩⟩

theorem covers {d a : ℕ} (ha : a < 4) {R : Rep} (h : R ∈ Revision.paper d a) :
    (a,R) ∈ attempts d := by
  obtain ⟨k,xs,B,⟨hk,hK,_,hn,hg,hr,hb,_⟩,rfl⟩ := (Revision.paper_iff d ha R).mp h
  exact before_tests ha hk hK hn hg hr (mem_fiber.mp hb).1

def trialCount (d : ℕ) :=
  ∑ z ∈ layouts d ×ˢ Icc 1 (4*d+4), (((layout z.2 z.1.2).free z.1.1).powerset).card

theorem trial_bound (d : ℕ) :
    (attempts d).card ≤ trialCount d ∧
    trialCount d ≤ 16 * 5^d * (4*d+4) * 2^((6*d+6)*(8*d+9)) := by
  constructor
  · exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  · have hh := (layout_count d).trans ((binomial d).1.trans (binomial d).2.le)
    unfold trialCount
    refine (sum_le_sum (g := fun _ => 2^((6*d+6)*(8*d+9))) ?_).trans ?_
    · rintro ⟨⟨a,xs⟩,k⟩ hz
      obtain ⟨hl,hk⟩ := mem_product.mp hz
      rw [card_powerset]
      exact Nat.pow_le_pow_right (by decide) (free_cells hl (mem_Icc.mp hk).2)
    · rw [sum_const, smul_eq_mul,card_product,Nat.card_Icc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hh (by omega))


theorem sound {r : ℕ} {xs : List Tag} (h : xs ∈ skeletons r) :
    good xs ∧ Runs.reduced full xs := by
  induction r generalizing xs with
  | zero =>
    simp only [skeletons, blocks, mem_insert, mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> simp [good, Runs.reduced, full]
  | succ r ih =>
    rw [skeletons] at h
    obtain ⟨⟨b,ys⟩,hm,rfl⟩ := mem_image.mp h
    obtain ⟨hb,hy⟩ := mem_product.mp hm
    have hh : good ys ∧ Runs.reduced full ys := ih hy
    simp only [blocks, mem_insert, mem_singleton] at hb
    rcases hb with rfl|rfl|rfl|rfl <;> simp [good,Runs.reduced,full,hh.1,hh.2]

/-- Exclude exactly the empty layout at residue one before assigning bits. -/
def eligible (d : ℕ) := (layouts d).filter fun z => z.1 ≠ 1 ∨ z.2 ≠ []

theorem eligible_iff {d a : ℕ} {xs : List Tag} :
    (a,xs) ∈ eligible d ↔ a < 4 ∧ (a = 1 → 0 < xs.length) ∧
      numX xs ≤ d ∧ good xs ∧ Runs.reduced full xs := by
  simp only [eligible,mem_filter,layouts,mem_product,mem_range,mem_biUnion]
  constructor
  · rintro ⟨⟨ha,r,hr,hx⟩,hh⟩
    exact ⟨ha,fun h => List.length_pos_iff.mpr (hh.resolve_left (not_not.mpr h)),
      (dimensions hx).1.trans_le (Nat.le_of_lt_succ hr), sound hx⟩
  · rintro ⟨ha,h1,hn,hg,hr⟩
    exact ⟨⟨ha,_,Nat.lt_succ_of_le hn,parse xs hg hr⟩,
      or_iff_not_imp_left.mpr fun h => List.length_pos_iff.mp (h1 (not_not.mp h))⟩

def assignments (d : ℕ) :=
  (eligible d ×ˢ Icc 1 (4*d+4)).sigma fun z => ((layout z.2 z.1.2).free z.1.1).powerset

theorem assignments_iff {d a k : ℕ} {xs : List Tag} {B : Cases.Board} :
    ⟨((a,xs),k), B⟩ ∈ assignments d ↔
      (a < 4 ∧ (a = 1 → 0 < xs.length) ∧ numX xs ≤ d ∧ good xs ∧ Runs.reduced full xs) ∧
      (1 ≤ k ∧ k ≤ 4*d+4) ∧ B ⊆ (layout k xs).free a := by
  simp only [assignments,mem_sigma,mem_product,eligible_iff,mem_Icc,mem_powerset,and_assoc]

theorem kept_iff {d a k : ℕ} {xs : List Tag} {B : Cases.Board} (ha : a < 4) :
    Revision.trial d a k xs B ↔ ⟨((a,xs),k), B⟩ ∈ assignments d ∧
      (Rep.mk (layout k xs) B).edges a ∧ (Rep.mk (layout k xs) B).deficits d a ∧
      (Rep.mk (layout k xs) B).separated a := by
  rw [Revision.trial, assignments_iff, mem_fiber]
  constructor
  · rintro ⟨hk,hK,h1,hn,hg,hr,⟨hb,he,hd⟩,hs⟩
    exact ⟨⟨⟨ha,h1,hn,hg,hr⟩,⟨hk,hK⟩,hb⟩,he,hd,hs⟩
  · rintro ⟨⟨⟨_,h1,hn,hg,hr⟩,⟨hk,hK⟩,hb⟩,he,hd,hs⟩
    exact ⟨hk,hK,h1,hn,hg,hr,⟨hb,he,hd⟩,hs⟩

theorem assignment_bound (d : ℕ) :
    (assignments d).card ≤ 16 * 5^d * (4*d+4) * 2^((6*d+6)*(8*d+9)) := by
  rw [assignments,card_sigma]
  refine le_trans ?_ (trial_bound d).2
  exact sum_le_sum_of_subset (product_subset_product (filter_subset _ _) Subset.rfl)

theorem endpoint_controls :
    (0, [L,U]) ∈ eligible 0 ∧ (1, []) ∉ eligible 0 ∧ (2, []) ∈ eligible 0 ∧
    (0, [X,X]) ∈ eligible 2 ∧ (0, [X,X]) ∉ eligible 1 ∧ (3, [U,L]) ∉ eligible 0 := by
  simp [eligible_iff,good,Runs.reduced,numX,full,List.filter_cons]

end P66.Bound

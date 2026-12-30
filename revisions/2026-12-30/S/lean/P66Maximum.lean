import P66Cases

/-! A direct maximum-layer check on the labelled graph. -/
namespace P66.Maximum
open Finset Rep Cases
variable {n a i k : ℕ} {R : Rep} {S : Board}

theorem saturated (ha : a < 4) (hk : 1 ≤ R.shape.k)
    (hc : R.bits a ⊆ R.shape.cells a) (he : R.edges a)
    (h : (R.bits a).card = R.shape.capacity a) :
    (R.tailBits a).card = R.tailCap a ∧
      ∀ i < R.shape.m, R.rowFull a (2*i) ∨ R.rowFull a (2*i+1) := by
  have loss := (loss_iff ha hk hc he 0).mp (by simpa)
  obtain ⟨h₁,h₂⟩ := Nat.add_eq_zero_iff.mp loss
  constructor
  · have := tail_capacity ha hc he
    unfold tailLoss at h₂
    omega
  intro i hi
  have hz := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h₁ i (mem_range.mpr hi)
  have : (R.pairBits a i).card ≤ R.shape.width a := pair_capacity hk hc he hi
  apply (pair_full_iff hk hc he hi).mp
  change (R.pairBits a i).card = _
  unfold pairLoss at hz
  omega

theorem tail_hit (ha : a < 4) (hk : 1 ≤ R.shape.k)
    (hc : R.bits a ⊆ R.shape.cells a) (ht : (R.tailBits a).card = R.tailCap a)
    (hne : a ≠ 1) :
    ∃ x, (2*R.shape.m,x) ∈ R.bits a := by
  have hpos : 0 < (R.rowSet a (2*R.shape.m)).card := by
    by_cases h0 : a = 0
    · subst a
      rw [tail_zero hc] at ht
      have hd := card_le_card (diameter_bound hc)
      rw [card_range] at hd
      change _ + R.diameters.card = R.shape.width 0 at ht
      simp only [Layout.width] at ht
      omega
    · rw [tail_two_three (by omega) hc] at ht
      simp [tailCap,h0,hne] at ht
      omega
  simpa only [mem_rowSet,Finset.Nonempty] using card_pos.mp hpos

theorem last_blocked (ha : a < 4) (hk : 1 ≤ R.shape.k)
    (hc : R.bits a ⊆ R.shape.cells a) (he : R.edges a)
    (ht : (R.tailBits a).card = R.tailCap a)
    (hi : i+1 = R.shape.m) : ¬ R.rowFull a (2*i+1) := by
  intro hu
  by_cases h1 : a = 1
  · subst a
    have ht' := he.2.2 rfl 0 (mem_range.mpr (width_pos 1 hk))
    rw [show R.shape.longRows 1 - 1 = 2*i+1 by simp [Layout.longRows]; omega] at ht'
    exact ht' (hu _ (width_pos 1 hk)) (hu _ (Nat.mod_lt _ (width_pos 1 hk)))
  obtain ⟨x,hx⟩ := tail_hit ha hk hc ht h1
  have hw := cell_width hc hx
  by_cases h2 : a = 2
  · subst a
    have hl : R.shape.longRows 2 = 2*R.shape.m := by simp [Layout.longRows]
    have hb : x < R.shape.k := mem_range.mp (diameter_subset hc (mem_rowSet.mpr (hl.symm ▸ hx)))
    have hh := he.2.1 ⟨rfl,by omega⟩ x (mem_range.mpr hb)
    rw [hl, show 2*R.shape.m-1 = 2*i+1 by omega] at hh
    exact (hh hx).1 (hu x hw)
  · have hl : R.shape.longRows a = 2*R.shape.m+1 := by
      rw [Layout.longRows, if_pos (by omega)]
    rw [show 2*R.shape.m = 2*i+1+1 by omega] at hx
    exact (he.1 (2*i+1) (mem_range.mpr (by omega)) x (mem_range.mpr hw) hx).1 (hu x hw)

theorem lower {i : ℕ} (ha : a < 4) (hk : 1 ≤ R.shape.k)
    (hc : R.bits a ⊆ R.shape.cells a) (he : R.edges a)
    (h : (R.bits a).card = R.shape.capacity a)
    (hi : i < R.shape.m) : R.rowFull a (2*i) := by
  obtain ⟨ht,hf⟩ := saturated ha hk hc he h
  rcases hf i hi with hlow|hu
  · exact hlow
  by_cases hlast : i+1 = R.shape.m
  · exact (last_blocked ha hk hc he ht hlast hu).elim
  have hnext := lower (i := i+1) ha hk hc he h (by omega)
  exact (pair_no_high_low hk he (by omega) hu hnext).elim
termination_by R.shape.m-i

theorem core (hn : 3 ≤ n) (h : S ∈ actual n 0) :
    (∀ i < (actualLayout n).m, ∀ x < n, (2*i,x) ∈ S) ∧
    ((Rep.mk (actualLayout n) S).tailBits (n%4)).card = lastBand n := by
  obtain ⟨hc,he,hs⟩ := actual_iff.mp h
  let T := Rep.mk (actualLayout n) S
  have hk : 1 ≤ T.shape.k := by simp only [T,actualLayout]; omega
  have hb : T.bits (n%4) = S := actual_bits n S
  have hm : (T.bits (n%4)).card = T.shape.capacity (n%4) := by
    rw [hb, show T.shape = actualLayout n from rfl, actual_capacity hn]
    simpa using hs
  have hc' : T.bits (n%4) ⊆ T.shape.cells (n%4) := hb.symm ▸ hc
  have ha : n%4 < 4 := by omega
  constructor
  · intro i hi x hx
    rw [← hb]
    exact lower ha hk hc' he hm hi x (by change x < (actualLayout n).width _; rwa [actual_width])
  · rw [(saturated ha hk hc' he hm).1]
    unfold tailCap lastBand
    rw [show T.shape = actualLayout n from rfl,actual_width]
    rfl

theorem unique (hn : 3 ≤ n) (h3 : n%4 ≠ 3) (h : S ∈ actual n 0) :
    S = lowWitness n := by
  obtain ⟨hl,ht⟩ := core hn h
  obtain ⟨hc,he,hs⟩ := actual_iff.mp h
  apply Eq.symm
  apply eq_of_subset_of_card_le _ (by rw [lowWitness_card hn]; omega)
  rintro ⟨j,x⟩ hx0
  rcases mem_lowWitness.mp hx0 with ⟨⟨i,hi,rfl⟩,hx⟩|⟨rfl,hx⟩
  · exact hl i hi x hx
  let T := Rep.mk (actualLayout n) S
  have hb : T.bits (n%4) = S := actual_bits n S
  have hc' : T.bits (n%4) ⊆ T.shape.cells (n%4) := hb.symm ▸ hc
  rw [← hb, ← mem_rowSet]
  have hw := actual_width n
  unfold lastBand at hx ht
  have ha : n%4 = 0 ∨ n%4 = 2 := by split_ifs at hx <;> omega
  rcases ha with ha|ha
  · rw [ha] at hc' he ht hw ⊢
    simp only [if_true] at ht
    have hz := (zero_defect hc' he).2 0 (by rw [Nat.add_zero]; exact ht.trans hw.symm)
    have hh : T.missingLow = ∅ := card_eq_zero.mp (by omega)
    have hd := sdiff_eq_empty_iff_subset.mp hh
    apply hd
    exact mem_range.mpr (by change x < (actualLayout n).width _; rw [hw]; simpa [ha] using hx)
  · rw [ha] at hc' ht ⊢
    have hz := tail_two_defect hc'
    simp [ha] at ht hx
    have hh : range T.shape.k \ T.rowSet 2 (2*T.shape.m) = ∅ :=
      card_eq_zero.mp (by rw [ht] at hz; change _ = n/2 at hz; omega)
    exact sdiff_eq_empty_iff_subset.mp hh (mem_range.mpr hx)


/-- Rotations are injective on labelled starts. -/
def rot (n b x : ℕ) := (b+x)%n

theorem cancel {b x y : ℕ} (hb : b < n) (hx : x < n) (hy : y < n)
    (he : rot n b x = rot n b y) : x = y := by
  have h := congrArg (fun t => (t + (n-b))%n) he
  simp only [rot,Nat.mod_add_mod,show b+x+(n-b)=x+n by omega,
    show b+y+(n-b)=y+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at h
  exact h

theorem advance (n b x y : ℕ) : rot n (rot n b x) y = rot n b (x+y) := by
  simp only [rot,Nat.mod_add_mod,Nat.add_assoc]

theorem step (n b x y : ℕ) : (rot n b x + y)%n = rot n b (x+y) :=
  advance n b x y

def band (n b : ℕ) := (range (n/2)).image (rot n b)

theorem band_card {b : ℕ} (hb : b < n) : (band n b).card = n/2 := by
  rw [band,card_image_of_injOn,card_range]
  intro x hx y hy e
  have := mem_range.mp hx
  have := mem_range.mp hy
  exact cancel hb (by omega) (by omega) e

def model (n b : ℕ) : Board :=
  ((range (actualLayout n).m).image (fun i => 2*i) ×ˢ range n) ∪
  ({2*(actualLayout n).m} ×ˢ band n b)

theorem model_mem {b j x : ℕ} :
    (j,x) ∈ model n b ↔ ((∃ i < (actualLayout n).m, 2*i = j) ∧ x < n) ∨
      (j = 2*(actualLayout n).m ∧ x ∈ band n b) := by
  simp only [model,mem_union,mem_product,mem_image,mem_range,mem_singleton]

theorem model_top {b x : ℕ} :
    (2*(actualLayout n).m,x) ∈ model n b ↔ x ∈ band n b := by
  rw [model_mem]
  constructor
  · rintro (⟨⟨i,hi,he⟩,_⟩|⟨_,h⟩)
    · omega
    · exact h
  · exact fun h => Or.inr ⟨rfl,h⟩

theorem model_size {b : ℕ} (hn : 3 ≤ n) (ha : n%4 = 3) (hb : b < n) :
    (model n b).card = alpha n := by
  have hi : Function.Injective (fun i : ℕ => 2*i) := by intro i j e; dsimp at e; omega
  rw [← actual_capacity hn, Layout.capacity, actual_width, model,
    card_union_of_disjoint,card_product,card_product,card_image_of_injective _ hi,
    card_range,card_range,card_singleton,one_mul,band_card hb]
  · simp [actualLayout,ha]
  · rw [disjoint_left]
    rintro ⟨j,x⟩ h g
    obtain ⟨i,hi,he⟩ := mem_image.mp (mem_product.mp h).1
    have hj := mem_singleton.mp (mem_product.mp g).1
    rw [mem_range] at hi
    dsimp only at he hj
    omega

theorem model_legal {b : ℕ} (hn : 3 ≤ n) (ha : n%4 = 3) (hb : b < n) :
    model n b ∈ actual n 0 := by
  have even {j x : ℕ} (h : (j,x) ∈ model n b) : j%2 = 0 := by
    rcases model_mem.mp h with ⟨⟨i,hi,rfl⟩,_⟩|⟨rfl,_⟩ <;> omega
  rw [actual_iff]
  refine ⟨?_,?_,by rw [Nat.add_zero,model_size hn ha hb]⟩
  · rintro ⟨j,x⟩ h
    rw [actual_cell hn]
    rcases model_mem.mp h with ⟨⟨i,hi,rfl⟩,hx⟩ | ⟨rfl,hx⟩
    · simp only [actualLayout,ha] at hi
      omega
    · obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      simp [actualLayout,ha,rot]
      all_goals have := Nat.mod_lt (b+y) (by omega : 0 < n); omega
  · unfold Rep.edges
    dsimp only
    rw [actual_bits,actual_width]
    refine ⟨?_,by simp [ha],?_⟩
    · intro j _ x _ hx
      have := even hx
      exact ⟨fun h => by have := even h; omega, fun h => by have := even h; omega⟩
    · intro _ x _ hx hy
      have hl : (actualLayout n).longRows (n%4) - 1 = 2*(actualLayout n).m := by
        simp [Layout.longRows,ha]
      rw [hl,model_top] at hx hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,he⟩ := mem_image.mp hy
      rw [step] at he
      rw [mem_range] at hi hj
      change rot n b j = rot n b (i+n/2) at he
      have := cancel hb (by omega) (by omega) he
      omega

def zeros (n : ℕ) (S : Board) := (Rep.mk (actualLayout n) S).topZeros

theorem zero_mem {g : ℕ} (ha : n%4 = 3) :
    g ∈ zeros n S ↔ g < n ∧ (2*(actualLayout n).m,g) ∉ S ∧
    (2*(actualLayout n).m,(g+n/2)%n) ∉ S := by
  have hw := actual_width n
  have hb := actual_bits n S
  rw [ha] at hw hb
  rw [zeros,mem_topZeros]
  dsimp only
  rw [hw,hb]
  rfl

theorem single_zero (hn : 3 ≤ n) (ha : n%4 = 3) (h : S ∈ actual n 0) :
    (zeros n S).card = 1 := by
  have ht := (core hn h).2
  obtain ⟨hc,he,_⟩ := actual_iff.mp h
  have hb := actual_bits n S
  rw [ha] at he hb hc ht
  simp [lastBand,ha] at ht
  have hh := top_balance (R := Rep.mk (actualLayout n) S) (by rw [hb]; exact hc) he
  rw [ht] at hh
  change (zeros n S).card + 2*(n/2) = 2*(n/2)+1 at hh
  omega

theorem gap {b : ℕ} (hn : 3 ≤ n) (ha : n%4 = 3) (hb : b < n) :
    zeros n (model n b) = {rot n b (n/2)} := by
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · obtain ⟨g,hg⟩ := card_eq_one.mp (single_zero hn ha (model_legal hn ha hb))
    have hm : rot n b (n/2) ∈ zeros n (model n b) := by
      rw [zero_mem ha,model_top,model_top,step]
      refine ⟨Nat.mod_lt _ (by omega),?_,?_⟩
      all_goals
        intro hm
        obtain ⟨i,hi,he⟩ := mem_image.mp hm
        rw [mem_range] at hi
        have := cancel hb (by omega) (by omega) he
        omega
    rw [hg] at hm ⊢
    rw [mem_singleton] at hm
    rw [hm]
  · rw [card_singleton,single_zero hn ha (model_legal hn ha hb)]

theorem classification (hn : 3 ≤ n) (ha : n%4 = 3) (h : S ∈ actual n 0) :
    ∃ b < n, model n b = S := by
  obtain ⟨g,hg⟩ := card_eq_one.mp (single_zero hn ha h)
  have hzero : g ∈ zeros n S := by rw [hg]; exact mem_singleton_self _
  obtain ⟨hglt,hg0,_⟩ := (zero_mem ha).mp hzero
  let b := (g+(n/2+1))%n
  have hb : b < n := Nat.mod_lt _ (by omega)
  have hg' : rot n b (n/2) = g := by
    unfold b rot
    rw [Nat.mod_add_mod,show g+(n/2+1)+n/2 = g+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hglt]
  let j := 2*(actualLayout n).m
  have avoid (x : ℕ) (hx : x < n) (hsel : (j,x) ∈ S) : (j,(x+n/2)%n) ∉ S := by
    have he := (actual_iff.mp h).2.1
    unfold Rep.edges at he
    dsimp only at he
    rw [actual_bits,actual_width,show (actualLayout n).longRows (n%4)-1 = j by
      simp [j,Layout.longRows,ha]] at he
    exact he.2.2 (by omega) x (mem_range.mpr hx) hsel
  have forced (i : ℕ) (hi : i < n/2) : (j,rot n b i) ∈ S := by
    induction i with
    | zero =>
      by_contra hm
      have hz : rot n b 0 ∈ zeros n S := by
        rw [zero_mem ha,step,zero_add,hg']
        exact ⟨Nat.mod_lt _ (by omega),hm,hg0⟩
      rw [hg,mem_singleton,← hg'] at hz
      have := cancel hb (by omega) (by omega) hz
      omega
    | succ i ih =>
      specialize ih (by omega)
      have empty : (j,(rot n b (i+1) + n/2)%n) ∉ S := by
        intro hx
        have hh := avoid _ (Nat.mod_lt _ (by omega)) hx
        rw [step,step,show i+1+n/2+n/2=i+n by omega] at hh
        simp only [rot,← Nat.add_assoc,Nat.add_mod_right] at hh
        exact hh ih
      by_contra hm
      have hz : rot n b (i+1) ∈ zeros n S :=
        (zero_mem ha).mpr ⟨Nat.mod_lt _ (by omega),hm,empty⟩
      rw [hg,mem_singleton,← hg'] at hz
      have := cancel hb (by omega) (by omega) hz
      omega
  refine ⟨b,hb,eq_of_subset_of_card_le ?_ ?_⟩
  · rintro ⟨u,x⟩ hx
    rcases model_mem.mp hx with ⟨⟨i,hi,rfl⟩,hx'⟩ | ⟨rfl,hx'⟩
    · exact (core hn h).1 i hi x hx'
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx'
      exact forced i (mem_range.mp hi)
  · rw [model_size hn ha hb]
    have := (actual_iff.mp h).2.2
    omega

theorem actual_models (hn : 3 ≤ n) (ha : n%4 = 3) :
    actual n 0 = (range n).image (model n) := by
  ext S
  rw [mem_image]
  simp only [mem_range]
  exact ⟨classification hn ha,fun ⟨_,hb,he⟩ => he ▸ model_legal hn ha hb⟩

theorem distinct (hn : 3 ≤ n) (ha : n%4 = 3) :
    Set.InjOn (model n) ↑(range n) := by
  intro b hb c hc he
  rw [mem_coe,mem_range] at hb hc
  have hh := congrArg (zeros n) he
  rw [gap hn ha hb,gap hn ha hc,singleton_inj] at hh
  simp only [rot, Nat.add_comm b (n/2),Nat.add_comm c (n/2)] at hh
  exact cancel (b := n/2) (by omega) hb hc hh

theorem actual_unique (hn : 3 ≤ n) (ha : n%4 ≠ 3) :
    actual n 0 = {lowWitness n} := by
  ext S
  rw [mem_singleton]
  refine ⟨unique hn ha,?_⟩
  rintro rfl
  exact actual_iff.mpr ⟨lowWitness_subset hn,lowWitness_edges hn,by rw [Nat.add_zero,lowWitness_card hn]⟩

theorem graph_models (hn : 3 ≤ n) :
    family n 0 = if n%4 = 3 then (range n).image (Cases.decode n ∘ model n)
      else {Cases.decode n (lowWitness n)} := by
  rw [decode_all hn]
  split
  · rw [actual_models hn (by assumption),image_image]
  · rw [actual_unique hn (by assumption),image_singleton]

theorem maximum_count (hn : 3 ≤ n) :
    count n 0 = if n%4 = 3 then n else 1 := by
  rw [← actual_count hn]
  split
  · rename_i ha
    rw [actual_models hn ha,card_image_of_injOn (distinct hn ha),card_range]
  · rw [actual_unique hn (by assumption),card_singleton]

end P66.Maximum

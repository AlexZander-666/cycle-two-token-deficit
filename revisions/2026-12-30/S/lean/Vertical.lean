import Representative
namespace P66.Vertical
open Finset

def shift (c j : ℕ) := if j < c then j else j + 2

theorem shift_inj (c : ℕ) : Function.Injective (shift c) := by
  intro i j h
  unfold shift at h
  split_ifs at h <;> omega

def rowEmb (c : ℕ) : ℕ ↪ ℕ := ⟨shift c, shift_inj c⟩

def cellEmb (c : ℕ) : (ℕ × ℕ) ↪ (ℕ × ℕ) :=
  (rowEmb c).prodMap (Function.Embedding.refl _)

/-- Insert a full pair at the cut before pair i. The selected side is b = 0 or 1. -/
def ins (R : Rep) (i b : ℕ) : Rep :=
  ⟨⟨R.shape.m + 1, R.shape.k,
    insert (2*i+b) (R.shape.full.map (rowEmb (2*i)))⟩, R.extra.map (cellEmb (2*i))⟩

variable {R : Rep} {a i b j x : ℕ}

theorem mem_shift {S : Finset (ℕ × ℕ)} {c : ℕ} :
    (j,x) ∈ S.map (cellEmb c) ↔
      (j < c ∧ (j,x) ∈ S) ∨ (c+2 ≤ j ∧ (j-2,x) ∈ S) := by
  rw [mem_map]
  constructor
  · rintro ⟨⟨y,z⟩,h,e⟩
    change (shift c y,z) = (j,x) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    unfold shift
    split
    · exact Or.inl ⟨‹_›, h⟩
    · exact Or.inr ⟨by omega, by simpa⟩
  · rintro (⟨hj,h⟩|⟨hj,h⟩)
    · exact ⟨(j,x), h, Prod.ext (if_pos hj) rfl⟩
    · refine ⟨(j-2,x), h, Prod.ext ?_ rfl⟩
      change shift c (j-2) = j
      rw [shift, if_neg (by omega)]
      omega

theorem bits (a i b : ℕ) (R : Rep) :
    (ins R i b).bits a =
      (R.bits a).map (cellEmb (2*i)) ∪ ({2*i+b} ×ˢ range (R.shape.width a)) := by
  ext ⟨j,x⟩
  simp only [ins, Rep.bits, mem_union, mem_product, mem_insert, mem_singleton, mem_map,
    Prod.exists, Layout.width]
  have he (u v : ℕ) : cellEmb (2*i) (u,v) = (rowEmb (2*i) u,v) := rfl
  simp only [he, Prod.mk.injEq, and_assoc, or_and_right, exists_or,
    ← exists_and_right]
  constructor
  · rintro (h|h|⟨u,hu,he,hx⟩)
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr ⟨u,x,hu,hx,he,rfl⟩)
  · rintro ((h|⟨u,v,hu,hv,he,rfl⟩)|h)
    · exact .inl h
    · exact .inr (.inr ⟨u,hu,he,hv⟩)
    · exact .inr (.inl h)

theorem card_bits (hb : b ≤ 1) :
    ((ins R i b).bits a).card = (R.bits a).card + R.shape.width a := by
  rw [bits, card_union_of_disjoint, card_map, card_product, card_singleton, one_mul, card_range]
  rw [disjoint_left]
  rintro ⟨j,x⟩ h ht
  have e := mem_singleton.mp (mem_product.mp ht).1
  rw [mem_shift] at h
  omega

theorem mem_bits (a i b j x : ℕ) (R : Rep) :
    (j,x) ∈ (ins R i b).bits a ↔
      ((j < 2*i ∧ (j,x) ∈ R.bits a) ∨ (2*i+2 ≤ j ∧ (j-2,x) ∈ R.bits a)) ∨
       (j = 2*i+b ∧ x < R.shape.width a) := by
  rw [bits, mem_union, mem_shift, mem_product, mem_singleton, mem_range]

theorem below (hj : j < 2*i) :
    (j,x) ∈ (ins R i b).bits a ↔ (j,x) ∈ R.bits a := by
  rw [mem_bits]
  simp [hj, show ¬2*i+2 ≤ j by omega, show j ≠ 2*i+b by omega]

theorem above (hb : b ≤ 1) (hj : 2*i ≤ j) :
    (j+2,x) ∈ (ins R i b).bits a ↔ (j,x) ∈ R.bits a := by
  rw [mem_bits]
  simp [hj, show ¬j+2 < 2*i by omega, show j+2 ≠ 2*i+b by omega]

theorem inserted (_hb : b ≤ 1) {s : ℕ} (hs : s ≤ 1) :
    (2*i+s,x) ∈ (ins R i b).bits a ↔ s = b ∧ x < R.shape.width a := by
  rw [mem_bits]
  simp [show ¬2*i+s < 2*i by omega, show ¬2*i+2 ≤ 2*i+s by omega]

def safe (R : Rep) (a i b : ℕ) : Prop :=
  (b = 0 → 0 < i → ∀ x < R.shape.width a, (2*i-1,x) ∉ R.bits a) ∧
  (b = 1 → ∀ x < R.shape.width a, (2*i,x) ∉ R.bits a)

theorem cap (R : Rep) (a i b : ℕ) :
    (ins R i b).shape.capacity a = R.shape.capacity a + R.shape.width a := by
  simp only [ins, Layout.capacity, Layout.width, Nat.succ_mul]
  omega

theorem size_iff (hb : b ≤ 1) (d : ℕ) :
    ((ins R i b).bits a).card + d = (ins R i b).shape.capacity a ↔
      (R.bits a).card + d = R.shape.capacity a := by
  rw [cap, card_bits hb]
  omega

theorem height (a i b : ℕ) (R : Rep) :
    (ins R i b).shape.longRows a = R.shape.longRows a + 2 := by
  simp only [ins, Layout.longRows]
  omega

def cross (B : Finset (ℕ × ℕ)) (N L : ℕ) : Prop :=
  ∀ j < L-1, ∀ x < N, (j+1,x) ∈ B → (j,x) ∉ B ∧ (j,(x+1)%N) ∉ B

theorem two_empty (R : Rep) (a j x : ℕ)
    (hx : x < R.shape.width a)
    (hz : ∀ y < R.shape.width a, (j,y) ∉ R.bits a) :
    (j,x) ∉ R.bits a ∧ (j,(x+1)%R.shape.width a) ∉ R.bits a :=
  ⟨hz _ hx, hz _ (Nat.mod_lt _ (by omega))⟩

theorem cross_iff (hb : b ≤ 1) (hi : 2*i < R.shape.longRows a) (hs : safe R a i b) :
    cross ((ins R i b).bits a) (R.shape.width a) (R.shape.longRows a + 2) ↔
    cross (R.bits a) (R.shape.width a) (R.shape.longRows a) := by
  constructor
  · intro h j hj x hx hd
    by_cases hj₁ : j+1 < 2*i
    · have he := h j (by omega) x hx ((below hj₁).mpr hd)
      rwa [below (by omega : j < 2*i), below (by omega : j < 2*i)] at he
    by_cases hj₂ : j+1 = 2*i
    · have hz : b = 0 := by
        by_contra hne
        exact hs.2 (by omega) _ hx (hj₂ ▸ hd)
      exact two_empty R a j x hx (by rw [show j = 2*i-1 by omega]; exact hs.1 hz (by omega))
    have he := h (j+2) (by omega) x hx ((above hb (by omega : 2*i ≤ j+1)).mpr hd)
    rwa [above hb (by omega : 2*i ≤ j), above hb (by omega : 2*i ≤ j)] at he
  · intro h j hj x hx hd
    by_cases hj₁ : j+1 < 2*i
    · rw [below (by omega : j < 2*i), below (by omega : j < 2*i)]
      exact h j (by omega) x hx ((below hj₁).mp hd)
    by_cases hj₂ : j+1 = 2*i
    · have hb0 := ((inserted hb (Nat.zero_le 1) (i := i) (R := R)
        (a := a) (x := x)).mp (by simpa only [Nat.add_zero, ← hj₂] using hd)).1.symm
      rw [below (by omega : j < 2*i), below (by omega : j < 2*i)]
      exact two_empty R a j x hx (by rw [show j = 2*i-1 by omega]; exact hs.1 hb0 (by omega))
    by_cases hj₃ : j = 2*i
    · subst j
      have h1 := ((inserted hb (le_refl 1)).mp hd).1
      rw [mem_bits, mem_bits]
      simp [show b ≠ 0 by omega]
    by_cases hj₄ : j = 2*i+1
    · subst j
      have h0 := (above hb (le_refl (2*i))).mp hd
      have h1 : 1 ≠ b := fun e ↦ hs.2 e.symm _ hx h0
      rw [inserted hb (le_refl 1), inserted hb (le_refl 1)]
      simp [h1]
    obtain ⟨l,rfl⟩ : ∃ l, j = l+2 := ⟨j-2, by omega⟩
    rw [above hb (by omega : 2*i ≤ l), above hb (by omega : 2*i ≤ l)]
    exact h l (by omega) x hx ((above hb (by omega : 2*i ≤ l+1)).mp hd)

theorem edges_iff (hb : b ≤ 1) (hi : 2*i < R.shape.longRows a) (hs : safe R a i b) :
    (ins R i b).edges a ↔ R.edges a := by
  have hw : (ins R i b).shape.width a = R.shape.width a := rfl
  have hk : (ins R i b).shape.k = R.shape.k := rfl
  have ht (y : ℕ) :
      ((ins R i b).shape.longRows a - 1,y) ∈ (ins R i b).bits a ↔
      (R.shape.longRows a - 1,y) ∈ R.bits a := by
    rw [height, show R.shape.longRows a + 2 - 1 = R.shape.longRows a - 1 + 2 by omega]
    exact above hb (by omega)
  have hd (y : ℕ) :
      ((ins R i b).shape.longRows a,y) ∈ (ins R i b).bits a ↔
      (R.shape.longRows a,y) ∈ R.bits a := by
    rw [height]
    exact above hb (by omega)
  unfold Rep.edges
  dsimp only
  simp only [hw, hk, ht, hd]
  apply and_congr
  · simp only [height, mem_range]
    exact cross_iff hb hi hs
  · simp only [height, show 0 < R.shape.longRows a by omega, Nat.zero_lt_succ, and_true]

theorem initial_iff (R : Rep) :
    (ins R 0 0).edges 0 ↔ R.edges 0 := by
  apply edges_iff (by decide)
  · simp [Layout.longRows]
  · simp [safe]

theorem lower_safe (he : R.edges a) (hi : 2*i < R.shape.longRows a)
    (hf : ∀ x < R.shape.width a, (2*i,x) ∈ R.bits a) : safe R a i 0 := by
  refine ⟨fun _ h x hx ↦ ?_,by simp⟩
  have hj : 2*i-1 ∈ range (R.shape.longRows a - 1) := mem_range.mpr (by omega)
  exact (he.1 _ hj x (mem_range.mpr hx) (by rw [show 2*i-1+1=2*i by omega]; exact hf x hx)).1

theorem upper_safe (he : R.edges a) (hi : 2*i+1 < R.shape.longRows a)
    (hf : ∀ x < R.shape.width a, (2*i+1,x) ∈ R.bits a) : safe R a i 1 := by
  refine ⟨by simp,fun _ x hx ↦ ?_⟩
  exact (he.1 _ (mem_range.mpr (by omega : 2*i < R.shape.longRows a - 1)) x
    (mem_range.mpr hx) (hf x hx)).1

end P66.Vertical

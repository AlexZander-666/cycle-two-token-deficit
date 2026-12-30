import Classify
import LayoutRun
import Marks
namespace P66.Classify
open Finset LayoutRun
attribute [local instance] P66.actualDecidable
variable {n d : ℕ} {S : Finset (ℕ × ℕ)} {F : Layout}

def shapes (n d : ℕ) := allLayouts d (n%4) (actualLayout n).m (n/2)

theorem classify_shapes (hn : 3 ≤ n) (h : S ∈ actual n d) :
    (classify n S).shape ∈ shapes n d := by
  have hf := full_sub n S
  have hd := classified_deficits hn h
  have hc := bits_sub (F := (classify n S).shape) hf (extra_sub hn h)
  rw [actual,mem_filter] at h
  have he : (raw n S).edges (n%4) := h.2.1
  have hk : 1 ≤ (raw n S).shape.k := by simp only [raw,actualLayout];omega
  refine mem_allLayouts.mpr ⟨rfl,rfl,hf,?_,?_,?_,?_⟩
  · intro i hi hl hu
    exact Rep.pair_sides_exclusive hk he (mem_range.mp hi)
      ((classify_full n _ S).mp hl).2 ((classify_full n _ S).mp hu).2
  · intro i hi hu hl
    have hi' : i < (actualLayout n).m - 1 := mem_range.mp hi
    have hj : i + 1 < (raw n S).shape.m := by unfold raw; dsimp only; omega
    rw [show 2*i+2=2*(i+1) by omega] at hl
    exact Rep.pair_no_high_low hk he hj
      ((classify_full n _ S).mp hu).2 ((classify_full n _ S).mp hl).2
  · exact Rep.numX_bound (by omega) hk hc ((classify_edges n S).mpr he) hd
  · intro h1; simp [actualLayout,h1]; omega

theorem fields {R : Rep} (hf : R.shape ∈ shapes n d) :
    R.shape.m = (actualLayout n).m ∧ R.shape.k = (actualLayout n).k ∧
    R.shape.full ⊆ range (2*R.shape.m) := by
  obtain ⟨hm,hk,hf,_⟩ := mem_allLayouts.mp hf
  exact ⟨hm,hk,by rwa [hm]⟩

theorem erase_fields {R : Rep} (hf : R.shape ∈ shapes n d) :
    R.shape.width (n%4) = n ∧ R.shape.cells (n%4) = (actualLayout n).cells (n%4) ∧
    R.shape.capacity (n%4) = (actualLayout n).capacity (n%4) ∧
    R.shape.longRows (n%4) = (actualLayout n).longRows (n%4) := by
  obtain ⟨hm,hk,_⟩ := fields hf
  simp only [Layout.cells, Layout.longRows, Layout.capacity, Layout.width, hm,hk]
  exact ⟨actual_width _,trivial,trivial,trivial⟩

theorem to_actual {R : Rep} (hn : 3 ≤ n) (hf : R.shape ∈ shapes n d)
    (hb : R.extra ∈ fiber d (n%4) R.shape) : R.bits (n%4) ∈ actual n d := by
  obtain ⟨hm,hk,hfull⟩ := fields hf
  obtain ⟨hw,hc,hcap,hl⟩ := erase_fields hf
  obtain ⟨hsub,he,hd⟩ := mem_fiber.mp hb
  rw [actual, mem_filter, mem_powerset, ← hc]
  refine ⟨bits_sub hfull hsub,?_,hd.1.trans (hcap.trans (actual_capacity hn))⟩
  change R.edges (n%4) at he
  unfold Rep.edges at he ⊢
  dsimp only at he ⊢
  rw [actual_bits, actual_width]
  rw [hl, hw, hk] at he
  exact he

theorem roundtrip {R : Rep} (hn : 3 ≤ n) (hf : R.shape ∈ shapes n d)
    (hb : R.extra ∈ fiber d (n%4) R.shape) : classify n (R.bits (n%4)) = R := by
  obtain ⟨hm,hk,hfull⟩ := fields hf
  have hw := (erase_fields hf).1
  have he := recover_rows (R := R) (by rw [hk]; simp only [actualLayout];omega) hfull hb
  have hs := recover_extra (R := R) hfull (mem_fiber.mp hb).1
  unfold rows at he
  unfold classify rows
  dsimp only
  rw [hm, hw] at he
  rw [hw] at hs
  rw [actual_width,he,hs]
  cases R with
  | mk f b =>
    cases f
    simp only at hm hk
    simp only [hm,hk]

def staged (n d : ℕ) := (shapes n d).sigma (fiber d (n%4))

theorem staged_card (hn : 3 ≤ n) (d : ℕ) :
    (staged n d).card = (actual n d).card := by
  unfold staged
  refine card_bij'
    (fun z _ ↦ (Rep.mk z.1 z.2).bits (n%4))
    (fun S _ ↦ ⟨(classify n S).shape,(classify n S).extra⟩) ?_ ?_ ?_ ?_
  · rintro ⟨F,B⟩ h
    rw [mem_sigma] at h
    exact to_actual (R := ⟨F,B⟩) hn h.1 h.2
  · intro S h
    exact mem_sigma.mpr ⟨classify_shapes hn h, classified_mem hn h⟩
  · rintro ⟨F,B⟩ h
    rw [mem_sigma] at h
    have he := roundtrip (R := ⟨F,B⟩) hn h.1 h.2
    exact congrArg (fun R : Rep ↦ (⟨R.shape,R.extra⟩ : Σ _ : Layout, Finset (ℕ × ℕ))) he
  · intro S _
    exact restore n S

theorem graph_sum (hn : 3 ≤ n) (d : ℕ) :
    count n d = ∑ F ∈ shapes n d, (fiber d (n%4) F).card := by
  rw [← actual_count hn, ← staged_card hn, staged, card_sigma]

end P66.Classify

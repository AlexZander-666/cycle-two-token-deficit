import HSum
namespace P66.WidthSum
open Finset Gap HSum
abbrev Triple := Σ _ : ℕ, Σ _ : Finset ℕ, List ℕ
def space (d a k : ℕ) : Finset Triple :=
  (Icc 1 (4*d+4)).sigma fun K ↦
    (reduced d a K).sigma fun M ↦ slotLists k (M.card + 1) (K - 1 - M.card)
def ofCode (c : Code) : Triple := ⟨c.K,c.M,c.w⟩
def toCode (z : Triple) : Code := ⟨z.1,z.2.1,z.2.2⟩
variable {a d k : ℕ} {z : Triple}

theorem space_iff :
    z ∈ space d a k ↔ (toCode z).Valid k ∧
      z.2.1.card ≤ 2*d + if a=3 then 1 else 0 := by
  rcases z with ⟨K,M,w⟩
  simp only [space, mem_sigma, mem_Icc, mem_reduced, mem_bounded, toCode]
  constructor
  · rintro ⟨⟨hk,_⟩,⟨⟨hs,hb⟩,hz⟩,hl⟩
    exact ⟨⟨hk,hs,hz,hl⟩,hb⟩
  · rintro ⟨hv,hb⟩
    have ht : M.card ≤ 2*d+1 := by split at hb <;> omega
    exact ⟨⟨hv.1,hv.bound ht⟩,⟨⟨hv.2.1,hb⟩,hv.2.2.1⟩,hv.2.2.2⟩

theorem sum_stable (d a : ℕ) (hk : 1 ≤ k) {g : ℕ → Finset ℕ → ℕ} (hg : Stable g) :
    ∑ M ∈ bounded d a k, g k M =
    ∑ K ∈ Icc 1 (4*d+4), ∑ M ∈ reduced d a K,
      slots k (M.card+1) (K-1-M.card) * g K M := by
  calc
    _ = ∑ z ∈ space d a k, g z.1 z.2.1 := by
      refine sum_bij' (fun M _ ↦ ofCode (compress k M)) (fun z _ ↦ expand (toCode z))
        ?_ ?_ ?_ ?_ ?_
      · intro M h
        obtain ⟨hs,hb⟩ := mem_bounded.mp h
        exact space_iff.mpr ⟨compress_valid hk M, (compressed_card hs).le.trans hb⟩
      · intro z h
        obtain ⟨hv,hb⟩ := space_iff.mp h
        exact mem_bounded.mpr ⟨expand_subset hv, (expanded_card hv).le.trans hb⟩
      · exact fun M h ↦ expand_compress (mem_bounded.mp h).1
      · intro z h
        rw [compress_expand (space_iff.mp h).1]
        rfl
      · exact fun M h ↦ weight_compress hg hk (mem_bounded.mp h).1
    _ = _ := by
      simp only [space,sum_sigma,sum_const,card_slotLists,smul_eq_mul]

end P66.WidthSum

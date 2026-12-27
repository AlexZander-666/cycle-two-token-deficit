import Partition
import RunCount
import WidthSum
import Join

namespace P66
open Finset LayoutRun HSum Horizontal

theorem enumerate_sum (d a k : ℕ) (f : Layout → ℕ) :
    ∑ F ∈ Layout.enumerate d a, f F =
      ∑ F ∈ bodies d a k, ∑ K ∈ Icc 1 (4*d+4), f {F with k := K} := by
  rw [← sum_product']
  refine sum_bij' (fun F _ ↦ ({ F with k := k }, F.k))
    (fun z _ ↦ { z.1 with k := z.2 }) ?_ ?_ ?_ ?_ ?_
  · intro F h
    obtain ⟨hm,hk,hK,hf,hp⟩ := Layout.mem_enumerate.mp h
    exact mem_product.mpr ⟨mem_bodies.mpr ⟨rfl,hm,hf,hp⟩,mem_Icc.mpr ⟨hk,hK⟩⟩
  · rintro ⟨F,K⟩ h
    obtain ⟨hf,hk⟩ := mem_product.mp h
    obtain ⟨_,hm,hs,hp⟩ := mem_bodies.mp hf
    exact Layout.mem_enumerate.mpr ⟨hm,(mem_Icc.mp hk).1,(mem_Icc.mp hk).2,hs,hp⟩
  · intros; rfl
  · rintro ⟨F,K⟩ h
    have hk : F.k = k := (mem_bodies.mp (mem_product.mp h).1).1
    change ({ F with k := k }, K) = (F,K)
    rw [← hk]
  · intros; rfl

theorem combine (d a m k q : ℕ) (ha : a < 4) (hk : 1 ≤ k)
    (hkm : k = 2*q + a/2) (hqm : q = m + if a=0 then 1 else 0) :
    ∑ F ∈ allLayouts d a m k, (fiber d a F).card =
      tableCount a q (generate d a) Prod.fst Prod.snd := by
  rw [sum_fiber, table_sum, enumerate_sum d a k]
  refine sum_congr rfl ?_
  intro F hF
  obtain ⟨hFk,_,hs,_⟩ := mem_bodies.mp hF
  rw [card_fiber d ha (by omega : 1 ≤ F.k) hs]
  have he := WidthSum.sum_stable d a (hFk.symm ▸ hk : 1 ≤ F.k) (stable d ha F)
  change ∑ M ∈ bounded d a F.k, (fillings d a F M).card = _ at he
  rw [he, mul_sum]
  refine sum_congr rfl ?_
  intro K _
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro M _
  rw [vWeight_eq a m q F hqm, hFk, hkm]
  simp only [Term.weight, tableKey, Layout.numX]
  ac_rfl

theorem complete : Goal generate := by
  intro d
  refine ⟨bounds d, ?_⟩
  intro n hn
  rw [Classify.graph_sum hn d, Classify.shapes, exactValue]
  symm
  apply combine
  · omega
  · omega
  · omega
  · simp only [actualLayout]
    split <;> omega

theorem main (d n : ℕ) (hn : 4*d+4 ≤ n) :
    (tailPoly (generate d) (n%4)).eval (n : ℚ) = (count n d : ℚ) :=
  (complete d).tail_eq hn

theorem early (d n v : ℕ) :
    (n,v) ∈ prefixValues (generate d) d ↔ 3 ≤ n ∧ n < 4*d+4 ∧ v = count n d :=
  (complete d).prefix_iff n v

theorem exception_list (d n v : ℕ) :
    (n,v) ∈ exceptions (generate d) d ↔ 3 ≤ n ∧ v = count n d ∧
      (v : ℚ) ≠ (tailPoly (generate d) (n%4)).eval (n : ℚ) :=
  (complete d).exceptions_iff n v

end P66
#print axioms P66.complete
#print axioms P66.main
#print axioms P66.early
#print axioms P66.exception_list

import P66Bound
import P66Maximum

/-! The coefficient convention, and witnesses testing the boundaries of
the trial domain. Only fixed explicit boards are checked. -/
namespace P66.Controls
open Finset Polynomial Cases Revision LayoutRun LayoutRun.Tag
variable {n d : ℕ}

def allSets (n : ℕ) := (vertices n).powerset.filter (independent n)

noncomputable def independencePoly (n : ℕ) : ℕ[X] := ∑ S ∈ allSets n, Polynomial.X ^ S.card

theorem coefficient (n j : ℕ) :
    (independencePoly n).coeff j = ((allSets n).filter fun S => j = S.card).card := by
  rw [independencePoly,finsetSum_coeff]
  simp only [coeff_X_pow,sum_boole,Nat.cast_id]

theorem at_size (hd : d ≤ alpha n) :
    (independencePoly n).coeff (alpha n-d) = count n d := by
  rw [coefficient,count]
  congr 1
  ext S
  simp only [allSets,family,mem_filter,and_assoc]
  have h : alpha n - d = S.card ↔ S.card+d = alpha n := by omega
  rw [h]

theorem degree (hn : 3 ≤ n) : (independencePoly n).natDegree = alpha n := by
  apply Nat.le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coefficient,card_eq_zero,eq_empty_iff_forall_notMem]
    intro S hs
    obtain ⟨hs0,rfl⟩ := mem_filter.mp hs
    obtain ⟨hv,hi⟩ := mem_filter.mp hs0
    exact (Nat.not_le.mpr hj) (independent_le_alpha hn (mem_powerset.mp hv) hi)
  · apply le_natDegree_of_ne_zero
    have h := at_size (Nat.zero_le (alpha n))
    rw [Nat.sub_zero,Maximum.maximum_count hn] at h
    rw [h]
    split <;> omega

def codegree (p : ℕ[X]) (d : ℕ) := if d ≤ p.natDegree then p.coeff (p.natDegree-d) else 0

theorem all_codegrees (hn : 3 ≤ n) (d : ℕ) :
    codegree (independencePoly n) d = count n d := by
  rw [codegree,degree hn]
  split
  · exact at_size (by assumption)
  · exact (below_zero (by omega)).symm

theorem truncate_fails :
    count 3 2 = 0 ∧ (independencePoly 3).coeff (alpha 3 - 2) = 1 := by
  refine ⟨triangle_counts.2.2,?_⟩
  change (independencePoly 3).coeff (alpha 3 - alpha 3) = 1
  rw [at_size le_rfl,empty_once]

theorem quotient_domain {a q : ℕ} (ha : a < 4) :
    4*d+4 ≤ 4*q+a ↔ d+1 ≤ q := by omega

theorem zero_quotient :
    (0:ℕ) ≤ 0-1 ∧ ¬ (4*(0:ℕ)+4 ≤ 4*0+3) := by decide

/-- Missing all diameters gives identical first two columns, both marked.
Dropping one column takes a legal reduced-width board to a different loss. -/
def onlyLow (k : ℕ) : Rep := ⟨layout k [L],∅⟩

theorem equal_columns :
    (onlyLow 3).bits 2 ∈ actual 6 3 ∧
    decode 6 ((onlyLow 3).bits 2) ∈ family 6 3 ∧
    (∀ j ∈ range 2, ((j,0) ∈ (onlyLow 3).bits 2 ↔ (j,1) ∈ (onlyLow 3).bits 2) ∧
      ((j,3) ∈ (onlyLow 3).bits 2 ↔ (j,4) ∈ (onlyLow 3).bits 2)) ∧
    (2,0) ∉ (onlyLow 3).bits 2 ∧ (2,1) ∉ (onlyLow 3).bits 2 ∧
    (onlyLow 3).marks 2 = {0,1} ∧ (onlyLow 2).edges 2 ∧
    (onlyLow 2).deficits 2 2 ∧ ¬ (onlyLow 2).deficits 3 2 := by
  have h : (onlyLow 3).bits 2 ∈ actual 6 3 := actual_iff.mpr
    ⟨by decide,of_decide_eq_true (inst := Rep.decidableEdges _ _) rfl,by decide⟩
  exact ⟨h,decode_mem (by decide) h,by decide,by decide,by decide,by decide,
    of_decide_eq_true (inst := Rep.decidableEdges _ _) rfl,
    by unfold Rep.deficits; decide,by unfold Rep.deficits; decide⟩

def upperD : Board := ({1} ×ˢ range 8) ∪ ({3} ×ˢ range 4)

theorem omissions_not_loss :
    upperD ∈ actual 8 4 ∧ decode 8 upperD ∈ family 8 4 ∧
    (∀ x ∈ range 8, (1,x) ∈ upperD) ∧
    (eight upperD).missingLow.card = 8 ∧ (eight upperD).tailLoss 0 = 4 := by
  have h : upperD ∈ actual 8 4 := actual_iff.mpr
    ⟨by decide,of_decide_eq_true (inst := Rep.decidableEdges _ _) rfl,by decide⟩
  have hu : ∀ x ∈ range 8, (1,x) ∈ upperD := by simp [upperD]
  exact ⟨h,decode_mem (by decide) h,hu,
    (eight_full_excludes h fun x hx => hu x (mem_range.mpr hx)).2,by decide⟩

def wide : Rep := ⟨layout 2 [],{(0,1),(0,2)}⟩

theorem wrong_width :
    wide ∈ paper 0 3 ∧ wide.topZeros = {3} ∧ wide.key 3 = ⟨0,0,1,0⟩ ∧
    w 3 0 (wide.key 3) = -1 ∧ raw 3 0 (wide.key 3) = 0 ∧ P 0 0 = 1 := by
  have hm : wide ∈ paper 0 3 := by
    apply (paper_iff 0 (by decide) wide).mpr
    refine ⟨2,[],{(0,1),(0,2)},⟨by decide,by decide,by simp,by decide,by trivial,by trivial,?_,?_⟩,rfl⟩
    · rw [mem_fiber]
      exact ⟨by decide,of_decide_eq_true (inst := Rep.decidableEdges _ _) rfl,
        by unfold Rep.deficits; decide⟩
    · intro i hi
      simp [layout] at hi
  have hh : wide.key 3 = ⟨0,0,1,0⟩ := by decide
  rw [hh]
  exact ⟨hm,by decide,rfl,by decide,by decide,by decide⟩


theorem insert_pair {k : ℕ} {xs : List Tag} {B : Board}
    (h : trial d 0 k xs B) (h0 : xs.head? ≠ some L) {p : Prop} (hp : p) :
    Rep.mk (layout k xs) B ∈ representatives d 0 ∧
    prepend (Rep.mk (layout k xs) B) ∈ paper d 0 ∧ p := by
  have hs := (stored_iff d k xs B).mpr ⟨h,h0⟩
  rw [paper, if_pos rfl, mem_union]
  exact ⟨hs, .inr (mem_image_of_mem _ hs),hp⟩

def filling : Board := ({0} ×ˢ ((range 8).erase 1)) ∪ ({4} ×ˢ range 8)
def boundary : Rep := ⟨layout 4 [X,L], filling⟩

theorem test_boundary : trial 1 0 4 [X,L] filling := by
  refine ⟨by decide,by decide,by simp,by decide,?_,?_,mem_fiber.mpr ?_,?_⟩
  · simp [good]
  · simp [Runs.reduced,full]
  · exact ⟨by decide,of_decide_eq_true (inst := Rep.decidableEdges _ _) rfl,
      by unfold Rep.deficits; decide⟩
  · unfold Rep.separated
    decide

theorem cancellation :
    boundary ∈ representatives 1 0 ∧ prepend boundary ∈ paper 1 0 ∧
    boundary.key 0 = ⟨1,1,2,1⟩ ∧ (prepend boundary).key 0 = ⟨1,2,2,1⟩ ∧
    v 0 2 (boundary.key 0) = 0 ∧ w 0 2 (boundary.key 0) = 1 ∧
    raw 0 2 (boundary.key 0) = 0 ∧ raw 0 2 ((prepend boundary).key 0) = 0 ∧
    posEval 0 (boundary.key 0).h = 1 ∧ posEval 0 ((prepend boundary).key 0).h = -1 := by
  unfold boundary
  refine insert_pair test_boundary (by simp) ?_
  have hh : (Rep.mk (layout 4 [X,L]) filling).key 0 = ⟨1,1,2,1⟩ := by decide
  rw [prepend_key,hh]
  refine ⟨rfl,rfl,by decide,by decide,by decide,by decide,?_,?_⟩
  · exact first_boundary.2.2.2
  · change posEval 0 2 = -1
    simpa using sign_at_zero 1

end P66.Controls

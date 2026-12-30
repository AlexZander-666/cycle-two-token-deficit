import Mathlib.Data.List.Sort
import Mathlib.Data.Fintype.Fin

/-!
# Rooted binary cycles and vacancy codes

Bit zero is retained. Each edge is indexed by its initial position, so the seam is tested too.
-/

namespace P66.RingWord

/-- Raw fields stored by the encoder. -/
structure Code where
  b : Bool
  z : List ℕ
  deriving DecidableEq, Repr

/-- Number of distinct marked indices below the current position. -/
def Code.rank (c : Code) (t : ℕ) : ℕ :=
  (List.range t).countP fun i ↦ decide (i ∈ c.z)

/-- On a sorted table the rank counts entries below the given position. -/
theorem Code.rank_eq (c : Code) (hs : c.z.Pairwise (· < ·)) (t : ℕ) :
    c.rank t = (c.z.filter fun i ↦ decide (i < t)).length := by
  unfold rank
  rw [List.countP_eq_length_filter]
  congr 1
  apply List.Pairwise.eq_of_mem_iff (List.pairwise_lt_range.filter _) (hs.filter _)
  intro i
  simp [and_comm]

theorem Code.rank_le (c : Code) (t : ℕ) : c.rank t ≤ t := by
  unfold rank
  exact List.countP_le_length.trans_eq List.length_range

theorem Code.rank_step (c : Code) (t : ℕ) :
    c.rank (t + 1) = c.rank t + if t ∈ c.z then 1 else 0 := by
  simp [rank, List.range_succ, List.countP_cons]

/-- The formula for the decoded bit, including the terminal position. -/
def Code.bit (c : Code) (t : ℕ) : Bool :=
  decide ((c.b.toNat + t - c.rank t) % 2 = 1)

@[simp] theorem Code.bit_zero (c : Code) : c.bit 0 = c.b := by
  unfold bit rank
  cases c.b <;> simp

theorem Code.bit_step (c : Code) (t : ℕ) :
    c.bit (t + 1) = if t ∈ c.z then c.bit t else !(c.bit t) := by
  have h := c.rank_le t
  unfold bit
  rw [c.rank_step]
  apply Bool.eq_iff_iff.mpr
  by_cases ht : t ∈ c.z <;> simp [ht] <;> omega

/-- Legality tests use only the two stored fields. -/
structure Code.Valid (c : Code) (N : ℕ) : Prop where
  sorted : c.z.Pairwise (· < ·)
  bounded : ∀ i ∈ c.z, i < N
  closed : c.bit N = c.b
  empty : ∀ i ∈ c.z, c.bit i = false

variable {N : ℕ} [NeZero N]

def read (w : Fin N → Bool) (t : ℕ) : Bool :=
  w ⟨t % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne N))⟩

@[simp] theorem read_fin (w : Fin N → Bool) (i : Fin N) : read w i.val = w i := by
  simp [read, Nat.mod_eq_of_lt i.isLt]

@[simp] theorem read_end (w : Fin N → Bool) : read w N = read w 0 := by
  simp [read]

def No11 (w : Fin N → Bool) : Prop :=
  ∀ t < N, read w t = true → read w (t + 1) = false

def weight (w : Fin N → Bool) : ℕ := (List.range N).countP (read w)

def encode (w : Fin N → Bool) : Code :=
  ⟨read w 0, (List.range N).filter fun i ↦ !(read w i) && !(read w (i + 1))⟩

def decode (N : ℕ) (c : Code) : Fin N → Bool := fun i ↦ c.bit i.val

theorem mark_iff (w : Fin N → Bool) (i : ℕ) :
    i ∈ (encode w).z ↔ i < N ∧ read w i = false ∧ read w (i + 1) = false := by
  simp [encode]

theorem recover_bit {w : Fin N → Bool} (hw : No11 w) (t : ℕ) (ht : t ≤ N) :
    (encode w).bit t = read w t := by
  induction t with
  | zero => exact (encode w).bit_zero
  | succ t ih =>
    rw [Code.bit_step, ih (by omega)]
    have h := hw t ht
    rw [if_congr (mark_iff w t) rfl rfl]
    have ht' : t < N := ht
    cases hx : read w t <;> cases hy : read w (t + 1) <;> simp_all

theorem valid_encode {w : Fin N → Bool} (hw : No11 w) : (encode w).Valid N where
  sorted := List.pairwise_lt_range.filter _
  bounded i hi := ((mark_iff w i).mp hi).1
  closed := (recover_bit hw N le_rfl).trans (read_end w)
  empty i hi := by
    obtain ⟨hlt, hx, _⟩ := (mark_iff w i).mp hi
    exact (recover_bit hw i hlt.le).trans hx

theorem decode_encode {w : Fin N → Bool} (hw : No11 w) : decode N (encode w) = w := by
  funext i
  exact (recover_bit hw i.val i.isLt.le).trans (read_fin w i)

theorem read_decode {c : Code} (hc : c.Valid N) (t : ℕ) (ht : t ≤ N) :
    read (decode N c) t = c.bit t := by
  rcases lt_or_eq_of_le ht with h | rfl
  · simp [read, decode, Nat.mod_eq_of_lt h]
  · rw [read_end, hc.closed]
    simp [read, decode]

theorem no11_decode {c : Code} (hc : c.Valid N) : No11 (decode N c) := by
  intro t ht
  rw [read_decode hc t ht.le, read_decode hc (t + 1) ht, Code.bit_step]
  intro h
  have hnot : t ∉ c.z := fun hm ↦ by simpa [h] using hc.empty t hm
  simp [hnot, h]

theorem encode_decode {c : Code} (hc : c.Valid N) : encode (decode N c) = c := by
  have hb : read (decode N c) 0 = c.b := by
    rw [read_decode hc 0 (Nat.zero_le _), Code.bit_zero]
  have hz : (encode (decode N c)).z = c.z := by
    apply List.Pairwise.eq_of_mem_iff (valid_encode (no11_decode hc)).sorted hc.sorted
    intro t
    rw [mark_iff]
    constructor
    · rintro ⟨ht, h₁, h₂⟩
      rw [read_decode hc t ht.le] at h₁
      rw [read_decode hc (t + 1) ht, Code.bit_step, h₁] at h₂
      by_contra hm
      simp [hm] at h₂
    · intro hm
      have ht := hc.bounded t hm
      rw [read_decode hc t ht.le, read_decode hc (t + 1) ht, Code.bit_step]
      simp [hm, ht, hc.empty t hm]
  exact congrArg₂ Code.mk hb hz

/-- The bijection preserves the origin. -/
def equiv (N : ℕ) [NeZero N] : {w : Fin N → Bool // No11 w} ≃ {c : Code // c.Valid N} where
  toFun w := ⟨encode w.val, valid_encode w.property⟩
  invFun c := ⟨decode N c.val, no11_decode c.property⟩
  left_inv w := Subtype.ext (decode_encode w.property)
  right_inv c := Subtype.ext (encode_decode c.property)

/-- Summing the edge identity over a prefix leaves just two boundary terms. -/
theorem balance {w : Fin N → Bool} (hw : No11 w) (t : ℕ) (ht : t ≤ N) :
    (encode w).rank t + 2 * (List.range t).countP (read w) + (read w t).toNat =
      t + (read w 0).toNat := by
  induction t with
  | zero => simp [Code.rank]
  | succ t ih =>
    have h := hw t ht
    have ht' : t < N := ht
    specialize ih ht'.le
    rw [Code.rank_step, List.range_succ, List.countP_append]
    cases hx : read w t <;> cases hy : read w (t + 1) <;>
      simp [mark_iff, ht', hx, hy] at h ih ⊢ <;> omega

theorem vacancy_count {w : Fin N → Bool} (hw : No11 w) :
    (encode w).z.length + 2 * weight w = N := by
  have h := balance hw N le_rfl
  have hv := valid_encode hw
  rw [read_end, Code.rank_eq _ hv.sorted,
    List.filter_eq_self.mpr (fun i hi ↦ decide_eq_true (hv.bounded i hi))] at h
  exact Nat.add_right_cancel h

theorem decoded_count {c : Code} (hc : c.Valid N) :
    c.z.length + 2 * weight (decode N c) = N := by
  have h := vacancy_count (no11_decode hc)
  rwa [encode_decode hc] at h

theorem capacity {w : Fin N → Bool} (hw : No11 w) : weight w ≤ N / 2 := by
  have h := vacancy_count hw
  omega

theorem even_defect {w : Fin N → Bool} (hw : No11 w) {n e : ℕ} (hn : N = 2 * n) :
    weight w + e = n ↔ (encode w).z.length = 2 * e := by
  have h := vacancy_count hw
  omega

theorem odd_defect {w : Fin N → Bool} (hw : No11 w) {k e : ℕ} (hn : N = 2 * k + 1) :
    weight w + e = k ↔ (encode w).z.length = 2 * e + 1 := by
  have h := vacancy_count hw
  omega

theorem full_iff_empty {w : Fin N → Bool} (hw : No11 w) {n : ℕ} (hn : N = 2 * n) :
    weight w = n ↔ (encode w).z = [] := by
  simpa using even_defect (e := 0) hw hn

theorem bit_empty {c : Code} (hz : c.z = []) (t : ℕ) :
    c.bit t = decide ((c.b.toNat + t) % 2 = 1) := by
  simp [Code.bit, Code.rank, hz]

/-- On a full ordinary pair there are only the two uniform choices of side. -/
theorem full_sides {w : Fin N → Bool} (hw : No11 w) {n : ℕ} (hn : N = 2 * n)
    (hf : weight w = n) (x : ℕ) (hx : x < n) :
    read w (2 * x) = read w 0 ∧ read w (2 * x + 1) = !(read w 0) := by
  have hz := (full_iff_empty hw hn).mp hf
  rw [← recover_bit hw (2 * x) (by omega), ← recover_bit hw (2 * x + 1) (by omega),
    bit_empty hz, bit_empty hz]
  change decide (((read w 0).toNat + 2 * x) % 2 = 1) = read w 0 ∧
    decide (((read w 0).toNat + (2 * x + 1)) % 2 = 1) = !(read w 0)
  cases read w 0 <;> simp
  omega

theorem all_empty (N : ℕ) [NeZero N] :
    No11 (fun _ : Fin N ↦ false) ∧ encode (fun _ : Fin N ↦ false) = ⟨false, List.range N⟩ ∧
    weight (fun _ : Fin N ↦ false) = 0 := by
  simp [No11, encode, weight, read]

theorem empty_table_iff (b : Bool) (N : ℕ) : (Code.mk b []).Valid N ↔ N % 2 = 0 := by
  constructor
  · intro hv
    have h := hv.closed
    rw [bit_empty rfl] at h
    cases b <;> simp at h <;> omega
  · intro hn
    refine ⟨by simp, by simp, ?_, by simp⟩
    rw [bit_empty rfl]
    cases b <;> simp <;> omega

/-- There are two full choices on every positive even ring. -/
theorem full_choice (b : Bool) {n : ℕ} (hn : N = 2 * n) :
    No11 (decode N ⟨b, []⟩) ∧ weight (decode N ⟨b, []⟩) = n ∧
      encode (decode N ⟨b, []⟩) = ⟨b, []⟩ := by
  have hv := (empty_table_iff b N).mpr (by omega)
  have hw := no11_decode hv
  have he := encode_decode hv
  exact ⟨hw, (full_iff_empty hw hn).mpr (by rw [he]), he⟩

/-- A full word records true at zero precisely for a full lower side. -/
def lower (w : Fin N → Bool) : Bool := read w 0

/-- The interface joins each higher bit to the lower bit above it and its successor. -/
def joinOK (w v : Fin N → Bool) (n : ℕ) : Prop :=
  ∀ x < n, read w (2 * x + 1) = true →
    read v (2 * x) = false ∧ read v (2 * ((x + 1) % n)) = false

theorem join_full {w v : Fin N → Bool} {n : ℕ} (hn : N = 2 * n)
    (hw : No11 w) (fw : weight w = n) (hv : No11 v) (fv : weight v = n) :
    joinOK w v n ↔ lower v ≤ lower w := by
  have hp : 0 < n := by have := NeZero.ne N; omega
  unfold lower
  rw [Bool.le_iff_imp]
  constructor
  · intro hj h
    cases he : read w 0 with
    | true => rfl
    | false =>
      have hu := (full_sides hw hn fw 0 hp).2
      rw [he] at hu
      have hl := (hj 0 hp hu).1
      exact absurd h (by simpa using hl)
  · intro h x hx hx'
    rw [(full_sides hw hn fw x hx).2] at hx'
    have hz : read v 0 = false := by
      cases he : read v 0 with
      | false => rfl
      | true => simp [h he] at hx'
    rw [(full_sides hv hn fv x hx).1,
      (full_sides hv hn fv _ (Nat.mod_lt (x + 1) hp)).1, hz]
    exact ⟨rfl, rfl⟩

/-- Expansion of a run of low choices followed by high choices. Either length may vanish. -/
def expand (p : ℕ × ℕ) : List Bool := List.replicate p.1 true ++ List.replicate p.2 false

def lengths (s : List Bool) : ℕ × ℕ := (s.count true, s.count false)

theorem lengths_expand (p : ℕ × ℕ) : lengths (expand p) = p := by
  simp [expand, lengths, List.count_replicate]

theorem sorted_expand (p : ℕ × ℕ) : (expand p).Pairwise (· ≥ ·) := by
  rw [expand, List.pairwise_append]
  simp [List.pairwise_replicate, List.mem_replicate]

theorem expand_lengths {s : List Bool} (hs : s.IsChain (· ≥ ·)) : expand (lengths s) = s := by
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ Bool.le_antisymm h₂ h₁)
    (sorted_expand _) hs.pairwise
  rw [List.perm_iff_count]
  intro b
  cases b <;> simp [expand, lengths, List.count_replicate]

theorem lengths_total {s : List Bool} (hs : s.IsChain (· ≥ ·)) :
    (lengths s).1 + (lengths s).2 = s.length := by
  simpa [expand] using congrArg List.length (expand_lengths hs)

theorem switch_unique {s : List Bool} (hs : s.IsChain (· ≥ ·)) :
    ∃! p : ℕ × ℕ, expand p = s :=
  ⟨lengths s, expand_lengths hs, fun p hp ↦ by rw [← hp, lengths_expand]⟩

/-- Internal interfaces in a full run are equivalent to a unique pair of lengths. -/
theorem full_run {ws : List (Fin N → Bool)} {n : ℕ} (hn : N = 2 * n)
    (hf : ∀ w ∈ ws, No11 w ∧ weight w = n) :
    ws.IsChain (fun w v ↦ joinOK w v n) ↔ ∃! p : ℕ × ℕ, expand p = ws.map lower := by
  have hc : ws.IsChain (fun w v ↦ joinOK w v n) ↔ (ws.map lower).IsChain (· ≥ ·) := by
    rw [List.isChain_iff_getElem, List.isChain_iff_getElem]
    simp only [List.length_map, List.getElem_map]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro h
    obtain ⟨hw, fw⟩ := hf ws[i] (List.getElem_mem _)
    obtain ⟨hv, fv⟩ := hf ws[i + 1] (List.getElem_mem _)
    exact join_full hn hw fw hv fv
  rw [hc]
  refine ⟨switch_unique, ?_⟩
  rintro ⟨p, hp, _⟩
  rw [← hp]
  exact (sorted_expand p).isChain

/-- Evaluation scans only the stored table, even for a very large coordinate. -/
def Code.atPosition (c : Code) (t : ℕ) : Bool :=
  decide ((c.b.toNat + t - (c.z.filter fun i ↦ decide (i < t)).length) % 2 = 1)

theorem Code.atPosition_eq (c : Code) (hs : c.z.Pairwise (· < ·)) (t : ℕ) :
    c.atPosition t = c.bit t := by
  rw [Code.atPosition, Code.bit, c.rank_eq hs]

/-- Executable tests need no iteration over positions outside the marked table. -/
theorem Code.valid_iff (c : Code) (N : ℕ) :
    c.Valid N ↔ c.z.Pairwise (· < ·) ∧ (∀ i ∈ c.z, i < N) ∧ c.atPosition N = c.b ∧
      ∀ i ∈ c.z, c.atPosition i = false := by
  constructor
  · intro h
    exact ⟨h.sorted, h.bounded, (c.atPosition_eq h.sorted _).trans h.closed,
      fun i hi ↦ (c.atPosition_eq h.sorted i).trans (h.empty i hi)⟩
  · rintro ⟨hs, hb, hc, he⟩
    exact ⟨hs, hb, (c.atPosition_eq hs _).symm.trans hc,
      fun i hi ↦ (c.atPosition_eq hs i).symm.trans (he i hi)⟩

instance (c : Code) (N : ℕ) : Decidable (c.Valid N) :=
  decidable_of_iff' _ (c.valid_iff N)

instance (w : Fin N → Bool) : Decidable (No11 w) := by
  unfold No11
  infer_instance

/-- The weight agrees with ordinary cardinality of the chosen labelled vertices. -/
theorem weight_card (w : Fin N → Bool) :
    weight w = (Finset.univ.filter fun i ↦ w i = true).card := by
  have hr : List.range N = (List.finRange N).map Fin.val := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp
  unfold weight
  rw [hr, List.countP_map]
  have he : read w ∘ Fin.val = w := funext (read_fin w)
  rw [he, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter w),
    List.toFinset_filter, List.toFinset_finRange]

/-- Fixed-weight words correspond to a fixed table length, including infeasible weights. -/
def weightEquiv (N : ℕ) [NeZero N] (r : ℕ) :
    {w : Fin N → Bool // No11 w ∧ weight w = r} ≃
      {c : Code // c.Valid N ∧ c.z.length + 2 * r = N} where
  toFun w := ⟨encode w.val, valid_encode w.property.1, by
    simpa only [w.property.2] using vacancy_count w.property.1⟩
  invFun c := ⟨decode N c.val, no11_decode c.property.1, by
    have h := decoded_count c.property.1
    have h' := c.property.2
    omega⟩
  left_inv w := Subtype.ext (decode_encode w.property.1)
  right_inv c := Subtype.ext (encode_decode c.property.1)

/-- On an odd circle a single marked edge suffices to attain capacity. -/
theorem odd_choice {k : ℕ} (hn : N = 2 * k + 1) :
    No11 (decode N ⟨false, [0]⟩) ∧ weight (decode N ⟨false, [0]⟩) = k ∧
      encode (decode N ⟨false, [0]⟩) = ⟨false, [0]⟩ := by
  have hp : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hv : (Code.mk false [0]).Valid N := by
    refine ⟨by simp, by simp [hp], ?_, ?_⟩
    · unfold Code.bit
      rw [Code.rank_eq _ (by simp)]
      simp [hp]
      omega
    · intro i hi
      simp only [List.mem_singleton] at hi
      rw [hi, Code.bit_zero]
  have h := decoded_count hv
  simp only [List.length_singleton] at h
  exact ⟨no11_decode hv, by omega, encode_decode hv⟩

/-- Capacity is sharp for every positive circumference. -/
theorem capacity_attained (N : ℕ) [NeZero N] :
    ∃ w : Fin N → Bool, No11 w ∧ weight w = N / 2 := by
  rcases Nat.mod_two_eq_zero_or_one N with h | h
  · have hv := full_choice (N := N) (n := N / 2) true (by omega)
    exact ⟨_, hv.1, hv.2.1⟩
  · have hv := odd_choice (N := N) (k := N / 2) (by omega)
    exact ⟨_, hv.1, hv.2.1⟩

/-- All words within one full run, with both internal cross-layer edges checked. -/
def FullRun (ws : List (Fin N → Bool)) (n : ℕ) : Prop :=
  (∀ w ∈ ws, No11 w ∧ weight w = n) ∧ ws.IsChain (fun w v ↦ joinOK w v n)

def unpackRun (N : ℕ) (p : ℕ × ℕ) : List (Fin N → Bool) :=
  (expand p).map fun b ↦ decode N ⟨b, []⟩

def packRun (ws : List (Fin N → Bool)) : ℕ × ℕ := lengths (ws.map lower)

theorem unpack_sides (p : ℕ × ℕ) : (unpackRun N p).map lower = expand p := by
  unfold unpackRun
  rw [List.map_map]
  exact (List.map_congr_left (g := id) (fun b _ ↦ by
    simp [lower, read, decode])).trans (List.map_id _)

theorem pack_unpack (p : ℕ × ℕ) : packRun (unpackRun N p) = p := by
  rw [packRun, unpack_sides, lengths_expand]

theorem unpack_full {n : ℕ} (hn : N = 2 * n) (p : ℕ × ℕ) : FullRun (unpackRun N p) n := by
  have hf : ∀ w ∈ unpackRun N p, No11 w ∧ weight w = n := by
    intro w hw
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hw
    have hv := full_choice b hn
    exact ⟨hv.1, hv.2.1⟩
  refine ⟨hf, (full_run hn hf).mpr ?_⟩
  rw [unpack_sides]
  exact switch_unique (sorted_expand _).isChain

theorem unpack_pack {n : ℕ} (hn : N = 2 * n) {ws : List (Fin N → Bool)} (hw : FullRun ws n) :
    unpackRun N (packRun ws) = ws := by
  obtain ⟨p, hp, _⟩ := (full_run hn hw.1).mp hw.2
  unfold packRun unpackRun
  rw [← hp, lengths_expand, hp, List.map_map]
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro w hmem
  obtain ⟨h₁, h₂⟩ := hw.1 w hmem
  have he : encode w = ⟨lower w, []⟩ :=
    congrArg₂ Code.mk rfl ((full_iff_empty h₁ hn).mp h₂)
  change decode N ⟨lower w, []⟩ = w
  rw [← he, decode_encode h₁]

theorem unpack_size (N : ℕ) (p : ℕ × ℕ) : (unpackRun N p).length = p.1 + p.2 := by
  simp [unpackRun, expand]

/-- The pair of lengths is sufficient, even when one or both parts have length zero. -/
def runEquiv {n : ℕ} (hn : N = 2 * n) :
    {ws : List (Fin N → Bool) // FullRun ws n} ≃ ℕ × ℕ where
  toFun ws := packRun ws.val
  invFun p := ⟨unpackRun N p, unpack_full hn p⟩
  left_inv ws := Subtype.ext (unpack_pack hn ws.property)
  right_inv p := pack_unpack p

end P66.RingWord

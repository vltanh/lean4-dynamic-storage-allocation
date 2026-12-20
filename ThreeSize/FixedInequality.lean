module

public import ThreeSize.FixedRows

/-!
## A joint potential for the pair and triple blocking costs

Each successor gives a row index and the shifts of the pair and triple offsets.
The final rows initialize single-position and empty suffixes. The transition
check includes the slack used by each shift.
-/

@[expose] public section

namespace ThreeSize.Fixed

structure Row where
  constant : ℤ
  pairs : Costs
  triples : Costs
  next : List (ℕ × ℤ × ℤ)

def table : List Row := [
  ⟨12, ⟨some 0, some 0, some 0, none, none⟩,
     ⟨some 0, some 0, some 0, none, none⟩,
     [(0, 0, 0), (0, 0, 0), (0, 2, 0), (0, 1, 0), (6, 0, 3), (2, 0, 1), (7, 2, 2), (3, 1, 1)]⟩,
  ⟨8, ⟨some 0, some (-2), some (-2), some 0, none⟩,
     ⟨some 0, some 0, some 0, some 2, some 2⟩,
     [(0, 0, 0), (2, 0, 0), (0, 0, 0), (2, 0, 0), (7, 0, 2), (10, 0, 1), (7, 0, 2), (10, 0, 1)]⟩,
  ⟨9, ⟨some 0, some 0, some 0, none, none⟩,
     ⟨some 0, some 0, some 0, none, some 1⟩,
     [(0, 0, 0), (0, 0, 0), (1, 2, 0), (1, 2, 0), (8, 0, 1), (3, 0, 1), (5, 2, 1), (5, 1, 1)]⟩,
  ⟨6, ⟨some 0, some 0, some 0, some 1, none⟩,
     ⟨some 0, some 0, some 0, some 1, some 1⟩,
     [(0, 0, 0), (2, 0, 0), (1, 2, 0), (3, 1, 0), (10, 1, 1), (11, 1, 1), (10, 1, 1), (11, 1, 1)]⟩,
  ⟨7, ⟨some 0, some (-1), some (-1), some 1, none⟩,
     ⟨some 0, some 0, some 0, some 2, some 1⟩,
     [(0, 0, 0), (2, 0, 0), (1, 2, 0), (3, 1, 0), (9, 0, 1), (10, 0, 1), (5, 1, 1), (11, 1, 1)]⟩,
  ⟨4, ⟨some 0, some (-1), some (-1), some 0, none⟩,
     ⟨some 0, some 0, some 0, some 1, some 1⟩,
     [(2, 0, 0), (3, 0, 0), (2, 0, 0), (3, 0, 0), (10, 0, 1), (11, 0, 1), (10, 0, 1), (11, 0, 1)]⟩,
  ⟨0, ⟨some 0, some 0, some 0, some 3, none⟩,
     ⟨some 0, some (-3), some (-3), some 0, some 0⟩,
     [(12, 0, 0), (13, 0, 0), (14, 2, -1), (14, 1, -1), (12, 0, 0), (13, 0, 0), (14, 2, -1), (14, 1, -1)]⟩,
  ⟨2, ⟨some 0, some 0, some (-2), some 1, none⟩,
     ⟨some 0, some (-2), some (-2), some 1, some 0⟩,
     [(15, 0, 0), (16, 0, 0), (3, 1, 0), (19, 1, 0), (3, 0, 0), (16, 0, 0), (3, 1, 0), (19, 1, 0)]⟩,
  ⟨9, ⟨some 0, some 0, some 0, some 3, none⟩,
     ⟨some 0, some (-1), some (-1), some 2, some 2⟩,
     [(0, 0, 0), (0, 0, 0), (1, 2, 0), (1, 2, 0), (30, 0, 2), (3, 0, 1), (5, 2, 1), (5, 1, 1)]⟩,
  ⟨7, ⟨some 0, some 0, some (-1), some 2, none⟩,
     ⟨some 0, some (-1), some (-1), some 2, some 1⟩,
     [(0, 0, 0), (2, 0, 0), (1, 2, 0), (3, 1, 0), (16, 1, 1), (11, 1, 1), (11, 2, 1), (11, 1, 1)]⟩,
  ⟨4, ⟨some 0, some 0, some (-1), some 2, none⟩,
     ⟨some 0, some (-1), some (-1), some 2, some 0⟩,
     [(17, 0, 0), (3, 0, 0), (3, 2, 0), (5, 1, 0), (17, 0, 0), (3, 0, 0), (3, 2, 0), (5, 1, 0)]⟩,
  ⟨1, ⟨some 0, some 0, some (-1), some 1, none⟩,
     ⟨some 0, some (-1), some (-1), some 0, some 0⟩,
     [(18, 0, 0), (19, 1, 0), (19, 2, 0), (19, 1, 0), (18, 0, 0), (19, 1, 0), (19, 2, 0), (19, 1, 0)]⟩,
  ⟨6, ⟨some 0, some 0, some 0, none, none⟩,
     ⟨some 0, some 0, some (-3), none, some 0⟩,
     [(0, 0, 0), (2, 0, 0), (1, 2, 0), (3, 1, 0), (0, 0, 0), (2, 0, 0), (1, 2, 0), (3, 1, 0)]⟩,
  ⟨3, ⟨some 0, some 0, some 0, some 1, none⟩,
     ⟨some 0, some 0, some (-3), some 1, some 0⟩,
     [(2, 0, 0), (3, 0, 0), (4, 1, 0), (5, 1, 0), (2, 0, 0), (3, 0, 0), (3, 1, 0), (5, 1, 0)]⟩,
  ⟨7, ⟨some 0, some (-1), some (-1), some 0, none⟩,
     ⟨some 0, some 1, some (-2), some 0, some 0⟩,
     [(20, 0, 0), (21, 0, 0), (20, 0, 0), (21, 0, 0), (20, 0, 0), (21, 0, 0), (3, 0, 1), (21, 0, 0)]⟩,
  ⟨8, ⟨some 0, some 0, some 0, none, none⟩,
     ⟨some 0, some 0, some (-2), none, some 1⟩,
     [(0, 0, 0), (2, 0, 0), (1, 2, 0), (2, 1, 0), (10, 1, 1), (11, 1, 1), (5, 2, 1), (11, 1, 1)]⟩,
  ⟨5, ⟨some 0, some 0, some 0, some 1, none⟩,
     ⟨some 0, some 0, some (-2), some 1, some 1⟩,
     [(2, 0, 0), (3, 0, 0), (2, 1, 0), (3, 1, 0), (11, 2, 1), (22, 1, 1), (11, 1, 1), (22, 1, 1)]⟩,
  ⟨10, ⟨some 0, some 0, some 0, none, none⟩,
     ⟨some 0, some 0, some (-1), none, some 2⟩,
     [(0, 0, 0), (0, 0, 0), (0, 2, 0), (1, 2, 0), (23, 0, 2), (3, 0, 1), (22, 2, 2), (5, 1, 1)]⟩,
  ⟨7, ⟨some 0, some 0, some 0, none, none⟩,
     ⟨some 0, some 0, some (-1), none, some 0⟩,
     [(0, 0, 0), (2, 0, 0), (1, 2, 0), (3, 1, 0), (0, 0, 0), (2, 0, 0), (1, 2, 0), (3, 1, 0)]⟩,
  ⟨2, ⟨some 0, some (-1), some (-1), some 0, none⟩,
     ⟨some 0, some 0, some (-1), some 1, some 0⟩,
     [(24, 0, 0), (25, 0, 0), (24, 0, 0), (25, 0, 0), (24, 0, 0), (25, 0, 0), (24, 0, 0), (25, 0, 0)]⟩,
  ⟨13, ⟨some 0, some 0, some (-1), none, none⟩,
     ⟨some 0, some 0, some 1, none, some 0⟩,
     [(0, 0, 0), (0, 0, 0), (0, 2, 0), (0, 1, 0), (0, 0, 0), (0, 0, 0), (0, 2, 0), (0, 1, 0)]⟩,
  ⟨10, ⟨some 0, some 0, some (-1), some 1, none⟩,
     ⟨some 0, some 0, some 1, some 1, some 0⟩,
     [(0, 0, 0), (0, 0, 0), (0, 1, 0), (1, 2, 0), (0, 0, 0), (0, 0, 0), (0, 1, 0), (1, 2, 0)]⟩,
  ⟨0, ⟨some 0, some (-1), some (-1), some 0, none⟩,
     ⟨some 0, some (-1), some (-1), some 0, some 0⟩,
     [(26, 0, 0), (27, 0, 0), (3, 0, 0), (27, 0, 0), (26, 0, 0), (27, 0, 0), (3, 0, 0), (27, 0, 0)]⟩,
  ⟨4, ⟨some 0, some 0, some 0, some 3, none⟩,
     ⟨some 0, some (-2), some (-2), some 0, some 0⟩,
     [(2, 0, 0), (3, 0, 0), (3, 2, 0), (5, 1, 0), (2, 0, 0), (3, 0, 0), (3, 2, 0), (5, 1, 0)]⟩,
  ⟨8, ⟨some 0, some 0, some (-1), none, none⟩,
     ⟨some 0, some 0, some 0, none, some 1⟩,
     [(0, 0, 0), (2, 0, 0), (1, 2, 0), (2, 1, 0), (28, 0, 1), (11, 1, 1), (5, 2, 1), (11, 1, 1)]⟩,
  ⟨5, ⟨some 0, some 0, some (-1), some 1, none⟩,
     ⟨some 0, some 0, some 0, some 1, some 1⟩,
     [(2, 0, 0), (3, 0, 0), (2, 1, 0), (3, 1, 0), (29, 0, 1), (22, 1, 1), (27, 1, 1), (22, 1, 1)]⟩,
  ⟨6, ⟨some 0, some 0, some (-1), none, none⟩,
     ⟨some 0, some 0, some (-1), none, some 0⟩,
     [(0, 0, 0), (2, 0, 0), (1, 2, 0), (3, 1, 0), (0, 0, 0), (2, 0, 0), (1, 2, 0), (3, 1, 0)]⟩,
  ⟨3, ⟨some 0, some 0, some (-1), some 1, none⟩,
     ⟨some 0, some 0, some (-1), some 1, some 0⟩,
     [(2, 0, 0), (3, 0, 0), (4, 1, 0), (5, 1, 0), (2, 0, 0), (3, 0, 0), (4, 1, 0), (5, 1, 0)]⟩,
  ⟨8, ⟨some 0, some 0, some 0, some 2, none⟩,
     ⟨some 0, some (-1), some (-1), some 2, some 2⟩,
     [(0, 0, 0), (2, 0, 0), (1, 2, 0), (2, 1, 0), (30, 0, 2), (11, 1, 1), (5, 2, 1), (11, 1, 1)]⟩,
  ⟨5, ⟨some 0, some 0, some 0, some 2, none⟩,
     ⟨some 0, some (-1), some (-1), some 2, some 0⟩,
     [(17, 0, 0), (3, 0, 0), (3, 2, 0), (3, 1, 0), (17, 0, 0), (3, 0, 0), (3, 2, 0), (3, 1, 0)]⟩,
  ⟨2, ⟨some 0, some 0, some 0, some 3, none⟩,
     ⟨some 0, some (-2), some (-3), some 0, some 0⟩,
     [(15, 0, 0), (16, 0, 0), (5, 2, 0), (19, 1, 0), (15, 0, 0), (16, 0, 0), (5, 2, 0), (19, 1, 0)]⟩,
  ⟨6, ⟨some 0, some 0, some 0, none, none⟩,
     ⟨some 0, some 0, some 0, none, none⟩,
     [(0, 0, 0), (2, 0, 0), (1, 2, 0), (3, 1, 0)]⟩,
  ⟨3, ⟨some 0, some 0, some 0, some 1, none⟩,
     ⟨some 0, some 0, some 0, some 1, some 1⟩,
     [(2, 0, 0), (3, 0, 0), (4, 1, 0), (5, 1, 0)]⟩,
  ⟨0, ⟨some 0, some 0, some 0, none, none⟩,
     ⟨some 0, some 0, some 0, none, none⟩,
     [(31, 0, 0), (32, 0, 0)]⟩]

def row (i : ℕ) : Row := table[i]?.getD ⟨0, Costs.empty, Costs.empty, []⟩

def level (i : ℕ) : ℕ := if i = 33 then 0 else if i < 31 then 2 else 1

def transition (i a : ℕ) : ℕ × ℤ × ℤ := (row i).next[a]?.getD (0, 0, 0)

def stepOK (i a : ℕ) : Bool :=
  let r := row i
  let (j, s, t) := transition i a
  let r' := row j
  decide (j < table.length) && decide (level j = min 2 (level i + 1)) &&
  (r.pairs.step a 2).fits r'.pairs s && (r.triples.step a 3).fits r'.triples t &&
  decide (r'.constant + 2*s + 6*t + 3*(permits a 1).toNat ≤ r.constant + 6)

def rowOK (i : ℕ) : Bool :=
  let r := row i
  decide (0 ≤ r.constant) && decide (r.pairs.clear = some 0) &&
  decide (r.triples.clear = some 0) && (List.range (2 ^ (level i + 1))).all (stepOK i)

set_option maxHeartbeats 4000000 in
theorem checked : (List.range table.length).all rowOK = true := by decide +kernel

/-- The offsets are upper bounds on the clear costs. The same offsets translate
the entire row, including busy states and outstanding obligations. -/
theorem invariant {x : List ℕ} (hx : Fits x) :
    ∃ (i : ℕ) (u v : ℤ), i < table.length ∧ level i = min 2 x.length ∧
      Above x 2 u (row i).pairs ∧ Above x 3 v (row i).triples ∧
      3*(units x : ℤ) + 2*u + 6*v + (row i).constant ≤ 6*x.length := by
  induction x with
  | nil => exact ⟨33, 0, 0, by decide, rfl, Above.empty _, Above.empty _, by decide⟩
  | cons a x ih =>
    rw [Fits] at hx
    obtain ⟨i, u, v, hi, hl, hp, ht, hc⟩ := ih hx.2
    have ha : a < 2 ^ (level i + 1) := by
      rw [show level i + 1 = min 3 (x.length + 1) by omega]
      exact hx.1
    have h := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
    have hs := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp h).2 a (List.mem_range.mpr ha)
    unfold stepOK at hs
    obtain ⟨j, s, t, he⟩ := (show ∃ j s t, transition i a = (j, s, t) from ⟨_, _, _, rfl⟩)
    rw [he] at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨⟨⟨hj, hl'⟩, hp'⟩, ht'⟩, hc'⟩ := hs
    refine ⟨j, u + s, v + t, hj, ?_, (hp.step (.inl rfl)).shift hp',
      (ht.step (.inr rfl)).shift ht', ?_⟩
    · rw [List.length_cons]
      omega
    · rw [units_cons, List.length_cons]
      omega

/-- **Fixed lists** (`lem:mask`). The inequality holds for every guaranteed
profile, hence for the minimum blocking volumes. -/
theorem weighted {x : List ℕ} {a b c : ℕ} (hx : Fits x) (ha : Safe x 1 a)
    (hb : Safe x 2 b) (hc : Safe x 3 c) : 3*a + 2*b + 6*c ≤ 6*x.length := by
  obtain ⟨i, u, v, hi, _, hp, ht, hcost⟩ := invariant hx
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h₀, h₁⟩, h₂⟩, _⟩ := h
  have := ha.units_le
  have := hp.bound hb h₁
  have := ht.bound hc h₂
  omega

end ThreeSize.Fixed

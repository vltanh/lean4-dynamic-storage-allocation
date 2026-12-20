module

public import ThreeSize.FixedPacking
public import Mathlib.Data.Int.Basic

/-!
## Blocking costs on a suffix

The coordinates of a vector refer to the clear state, an incoming block covering
the next position or the next two positions, and obligations to occupy a position
within the next one or two positions. A missing cost represents infinity.
-/

@[expose] public section

namespace ThreeSize.Fixed

abbrev Price := Option ℤ

structure Costs where
  clear : Price
  first : Price
  second : Price
  due : Price
  soon : Price

def cheapest : Price → Price → Price
  | none, r => r
  | p, none => p
  | some p, some r => some (min p r)

def placeAt (a b : ℕ) (p : Price) : Price :=
  if permits a b then p.map (· + b) else none

def Costs.place (v : Costs) (a : ℕ) : Price :=
  cheapest (placeAt a 1 v.clear) (cheapest (placeAt a 2 v.first) (placeAt a 3 v.second))

def Costs.skip (v : Costs) (a k : ℕ) : Price :=
  if permits a k then (if k = 2 then v.due else v.soon) else v.clear

def Costs.step (v : Costs) (a k : ℕ) : Costs :=
  let z := v.place a
  ⟨cheapest z (v.skip a k), v.clear, v.first, z, cheapest z v.due⟩

def Costs.empty : Costs := ⟨some 0, some 0, some 0, none, none⟩

/-- The upper estimate on a blocking cost carries a packing attaining the estimate
or better. A block entering from the left is charged to the left. -/
def Witness (x : List ℕ) (k q d : ℕ) (c : ℤ) (p : Price) : Prop :=
  ∀ t, p = some t → ∃ y, Packing q x y ∧ Blocks x k y ∧
    (d ≠ 0 → true ∈ y.take d) ∧ (y.count true : ℤ) ≤ q + c + t

structure Above (x : List ℕ) (k : ℕ) (c : ℤ) (v : Costs) : Prop where
  clear : Witness x k 0 0 c v.clear
  first : Witness x k 1 0 c v.first
  second : Witness x k 2 0 c v.second
  due : Witness x k 0 1 c v.due
  soon : Witness x k 0 2 c v.soon

variable {x : List ℕ} {k q d a b : ℕ} {p r : Price} {v : Costs} {c : ℤ}

theorem Above.empty (k : ℕ) : Above [] k 0 Costs.empty := by
  constructor <;> simp only [Witness, Costs.empty, Option.some.injEq, reduceCtorEq, false_implies,
    implies_true, forall_eq'] <;> exact ⟨[], .nil _, by simp [Blocks], by simp, by simp⟩

theorem Witness.min (hp : Witness x k q d c p) (hr : Witness x k q d c r) :
    Witness x k q d c (cheapest p r) := by
  cases p with
  | none => exact hr
  | some i =>
    cases r with
    | none => exact hp
    | some j =>
      change Witness x k q d c (some (min i j))
      rcases Int.le_total i j with h | h
      · rw [Int.min_eq_left h]; exact hp
      · rw [Int.min_eq_right h]; exact hr

theorem Witness.busy (hk : 1 ≤ k) (hp : Witness x k q 0 c p) :
    Witness (a :: x) k (q + 1) 0 c p := by
  intro t h
  obtain ⟨y, hy, hb, _, hcost⟩ := hp t h
  refine ⟨true :: y, .busy hy, Blocks.cons_iff.mpr ⟨?_, hb⟩, by simp, ?_⟩
  · cases k <;> simp_all
  · simp only [List.count_cons, beq_self_eq_true, ite_true]
    omega

theorem Witness.fill (hk : 1 ≤ k) (h₁ : 1 ≤ b) (h₃ : b ≤ 3)
    (hp : Witness x k (b - 1) 0 c p) : Witness (a :: x) k 0 d c (placeAt a b p) := by
  intro t h
  simp only [placeAt] at h
  split at h
  next hperm =>
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨y, hy, hb, _, hcost⟩ := hp s hs
    refine ⟨true :: y, .fill h₁ h₃ hperm hy, Blocks.cons_iff.mpr ⟨?_, hb⟩, ?_, ?_⟩
    · cases k <;> simp_all
    · cases d <;> simp
    · simp only [List.count_cons, beq_self_eq_true, ite_true]
      omega
  next => contradiction

theorem Above.place (h : Above x k c v) (hk : 1 ≤ k) :
    Witness (a :: x) k 0 d c (v.place a) :=
  (h.clear.fill hk (b := 1) (by decide) (by decide)).min
    ((h.first.fill hk (b := 2) (by decide) (by decide)).min
      (h.second.fill hk (b := 3) (by decide) (by decide)))

theorem Above.skip (h : Above x k c v) (hk : k = 2 ∨ k = 3) :
    Witness (a :: x) k 0 0 c (v.skip a k) := by
  intro t ht
  have hskip : Witness x k 0 (if permits a k then k - 1 else 0) c (v.skip a k) := by
    unfold Costs.skip
    split
    · rcases hk with rfl | rfl
      · exact h.due
      · exact h.soon
    · exact h.clear
  obtain ⟨y, hy, hb, hd, hc⟩ := hskip t ht
  refine ⟨false :: y, .skip hy, Blocks.cons_iff.mpr ⟨?_, hb⟩, by simp, by simpa using hc⟩
  intro hp
  simp only [hp, ite_true] at hd
  rcases hk with rfl | rfl <;> simpa using hd (by decide)

theorem Above.skipSoon (h : Above x k c v) (hk : k = 2 ∨ k = 3) :
    Witness (a :: x) k 0 2 c v.due := by
  intro t ht
  obtain ⟨y, hy, hb, hd, hc⟩ := h.due t ht
  have hh := hd (by decide)
  refine ⟨false :: y, .skip hy, Blocks.cons_iff.mpr ⟨?_, hb⟩, by simpa using hh,
    by simpa using hc⟩
  intro _
  rcases hk with rfl | rfl
  · simpa using hh
  · simp only [List.take_succ_cons, List.mem_cons, Bool.true_eq_false, false_or]
    exact List.mem_of_mem_take (by simpa [List.take_take] using hh : true ∈ (y.take 2).take 1)

theorem Above.step (h : Above x k c v) (hk : k = 2 ∨ k = 3) :
    Above (a :: x) k c (v.step a k) := by
  have h₁ : 1 ≤ k := by omega
  exact ⟨(h.place h₁).min (h.skip hk), h.clear.busy h₁, h.first.busy h₁, h.place h₁,
    (h.place h₁).min (h.skipSoon hk)⟩

end ThreeSize.Fixed

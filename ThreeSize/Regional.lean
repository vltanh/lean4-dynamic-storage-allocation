module

public import ThreeSize.RegionalDefs
public import ThreeSize.Balance
public import ThreeSize.Arena
public import ThreeSize.CellExtras

/-! ## The attainable slack of independent regions -/

@[expose] public section

namespace ThreeSize

theorem Regional.feasible {n a b c : ℕ} (h : Regional n a b c) : Feasible n a b c := by
  induction h with
  | single _ hf => exact hf
  | add _ _ i j => exact i.add j

theorem Covers.serves {m n : ℕ} (h : Covers m n) : Serves n m := by
  obtain ⟨a, b, c, h, ha, hb, hc⟩ := h
  exact h.feasible.mono ha hb hc

theorem Regional.copies {n a b c : ℕ} (h : Regional n a b c) (q : ℕ) :
    Regional (n*q) (a*q) (b*q) (c*q) := by
  induction q with
  | zero => simpa using Regional.single (by decide : 0 ≤ 23) Feasible.zero
  | succ q ih => simpa only [Nat.mul_succ] using ih.add h

theorem repeatGroup : Regional 295 164 164 164 :=
  (((Regional.single (by decide : 17 ≤ 23) cell).copies 8).add
    ((Regional.single (by decide : 23 ≤ 23) cellJ).copies 6)).add
    (.single (by decide) cellL)

theorem Covers.raise {m n : ℕ} (h : Covers m n) : Covers (m+164) (n+295) := by
  obtain ⟨a, b, c, h, ha, hb, hc⟩ := h
  exact ⟨_, _, _, h.add repeatGroup, by omega, by omega, by omega⟩

theorem regionalWidth_period {m : ℕ} (hm : 20 ≤ m) :
    regionalWidth (m+164) = regionalWidth m + 295 := by
  simp only [regionalWidth]
  have h : (295*(m+164) - 224) / 164 = (295*m - 224) / 164 + 295 := by omega
  rw [h, show 164*((295*m - 224) / 164 + 295) + 387 - 295*(m+164) =
    164*((295*m - 224) / 164) + 387 - 295*m by omega]
  simp only [show m ≠ 1 by omega, show m ≠ 4 by omega, show m ≠ 19 by omega,
    show m+164 ≠ 1 by omega, show m+164 ≠ 4 by omega, show m+164 ≠ 19 by omega, false_or]
  split_ifs <;> omega

theorem allowed_add {x y : ℕ} (hx : allowed x) (hy : allowed y) : allowed (x+y) := by
  simp only [allowed, decide_eq_true_eq] at *
  omega

theorem Regional.slack
    (localBound : ∀ n a b c, n ≤ 23 → Feasible n a b c →
      ∃ s, allowed s ∧ 70*a + 63*b + 162*c + s = 164*n)
    {n a b c : ℕ} (h : Regional n a b c) :
    ∃ s, allowed s ∧ 70*a + 63*b + 162*c + s = 164*n := by
  induction h with
  | single hn hf => exact localBound _ _ _ _ hn hf
  | add _ _ ih ig =>
    obtain ⟨s, hs, he⟩ := ih
    obtain ⟨t, ht, he'⟩ := ig
    exact ⟨s+t, allowed_add hs ht, by omega⟩

theorem Covers.base
    (localBound : ∀ n a b c, n ≤ 23 → Feasible n a b c →
      ∃ s, allowed s ∧ 70*a + 63*b + 162*c + s = 164*n)
    {m n : ℕ} (h : Covers m n) :
    (295*m - 224) / 164 ≤ n ∧ allowed (164*n + 387 - 295*m) := by
  obtain ⟨a, b, c, hr, ha, hb, hc⟩ := h
  obtain ⟨s, hs, he⟩ := hr.slack localBound
  refine ⟨by omega, ?_⟩
  · by_cases hsmall : 164*n + 387 - 295*m < 15
    · have ha' : a = m := by omega
      have hb' : b + 1 = m := by omega
      have hc' : c + 2 = m := by omega
      rwa [show 164*n + 387 - 295*m = s by omega]
    simp only [allowed, decide_eq_true_eq]
    omega

/-- In a regional arena of width at least nine, a subtree or one leaf
gives a component of width between nine and twenty-three. -/
theorem Regional.cut {n a b c : ℕ} (h : Regional n a b c) (hn : 9 ≤ n) :
    ∃ w i j k u x y z, 9 ≤ w ∧ w ≤ 23 ∧ Feasible w i j k ∧ Feasible u x y z ∧
      n = w + u ∧ a = i + x ∧ b = j + y ∧ c = k + z := by
  induction h with
  | single hs hf => exact ⟨_, _, _, _, _, _, _, _, hn, hs, hf, Feasible.zero, rfl, rfl, rfl, rfl⟩
  | @add n a b c m d e f h g ih ig =>
    by_cases hl : 9 ≤ n
    · obtain ⟨w, i, j, k, u, x, y, z, hw, hw', hf, ht, rfl, rfl, rfl, rfl⟩ := ih hl
      exact ⟨_, _, _, _, _, _, _, _, hw, hw', hf, ht.add g.feasible,
        by omega, by omega, by omega, by omega⟩
    by_cases hr : 9 ≤ m
    · obtain ⟨w, i, j, k, u, x, y, z, hw, hw', hf, ht, rfl, rfl, rfl, rfl⟩ := ig hr
      exact ⟨_, _, _, _, _, _, _, _, hw, hw', hf, ht.add h.feasible,
        by omega, by omega, by omega, by omega⟩
    exact ⟨_, _, _, _, _, _, _, _, hn, by omega, h.feasible.add g.feasible,
      Feasible.zero, rfl, rfl, rfl, rfl⟩

namespace Plan

structure Pack where
  n : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  proof : Regional n a b c

def unitPack {n a b c : ℕ} (h : Feasible n a b c) (hn : n ≤ 23) : Pack :=
  ⟨n, a, b, c, .single hn h⟩

def mask (x : List ℕ) (a b c : ℕ) (hs : Fixed.check x a b c) (hn : x.length ≤ 23) : Pack :=
  let h := Fixed.certified x a b c hs
  unitPack (Fixed.feasible h.1 h.2.1 h.2.2.1 h.2.2.2) hn

def zero := unitPack Feasible.zero (by decide)

def Pack.copies (x : Pack) (q : ℕ) : Pack := ⟨_, _, _, _, x.proof.copies q⟩

def Pack.add (x y : Pack) : Pack := ⟨_, _, _, _, x.proof.add y.proof⟩

def Pack.fits (p : Pack) (m : ℕ) : Bool := decide (m ≤ p.a ∧ m-1 ≤ p.b ∧ m-2 ≤ p.c)

theorem Pack.covers {p : Pack} {m : ℕ} (h : p.fits m) : Covers m p.n :=
  ⟨_, _, _, p.proof, by simpa only [fits, decide_eq_true_eq] using h⟩

end Plan
end ThreeSize

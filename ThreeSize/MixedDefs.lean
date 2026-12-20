module

public import ThreeSize.FixedDefs

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace ThreeSize

/-- Independent regions with guarantees added by size. Use at most p cells
of width 17 with blocking costs (10,10,9), plus a fixed list on the remaining
positions. No start crosses a component boundary. -/
def Mixed (m p n : ℕ) : Prop :=
  ∃ (q : ℕ) (x : List ℕ), q ≤ p ∧ 17*q + x.length = n ∧ Fixed.Fits x ∧
    Fixed.Safe x 1 (m - 10*q) ∧ Fixed.Safe x 2 (m - 1 - 10*q) ∧
    Fixed.Safe x 3 (m - 2 - 9*q)

/-- The larger of the weighted lower bounds, rounded up to a nonnegative integer. -/
def mixedLower (m p : ℕ) : ℕ := max ((11*m - 9 - 2*p) / 6) ((18*m - 14) / 10)

/-- Budgets at which the weighted lower bound misses by one position. -/
def extra (m p : ℕ) : Bool :=
  decide (m = 1 ∨ (m % 10 = 4 ∧ m ≤ 10*p + 4) ∨
    (m % 10 = 9 ∧ m < 10*p) ∨ (m % 30 = 25 ∧ m ≤ 10*p + 5))

end ThreeSize
-- END SHARED DEFINITIONS

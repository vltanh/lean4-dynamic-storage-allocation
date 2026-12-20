module

public import ThreeSize.FixedDefs

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace ThreeSize.Fixed

/-- An aligned list starts each block at a multiple of its length.
Addresses are numbered from zero throughout the arena. -/
def Aligned (x : List ℕ) : Prop :=
  ∀ i a, x[i]? = some a →
    (permits a 2 → i % 2 = 0) ∧ (permits a 3 → i % 3 = 0)

/-- Least weighted slack in a final piece of width `n % 6`. -/
def alignmentCost (n : ℕ) : ℕ := [0, 7, 8, 0, 1, 8][n % 6]?.getD 0

/-- The aligned fixed-list optimum. At the rounded lower bound, the
slack above the final piece's cost must be zero or at least three. -/
def alignedOptimum (m : ℕ) : ℕ :=
  let n := (23 * m - 19) / 12
  let s := 12 * n + 30 - 23 * m
  let t := alignmentCost n
  if m ≠ 1 ∧ (s = t ∨ t + 3 ≤ s) then n else n + 1

end ThreeSize.Fixed
-- END SHARED DEFINITIONS

module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.GroupWithZero.Nat

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace ThreeSize

/-- A zero is one free position. Each positive symbol denotes an entire live block. -/
def width (w : List ℕ) : ℕ := (w.map (max 1)).sum

/-- Live volume. -/
def load (w : List ℕ) : ℕ := w.sum

/-- Replace consecutive holes by a single block. The reverse step releases that block. -/
def Insert (k : ℕ) (x y : List ℕ) : Prop :=
  ∃ l r : List ℕ, x = l ++ List.replicate k 0 ++ r ∧ y = l ++ [k] ++ r

def threshold (a b c k : ℕ) : ℕ := if k = 1 then a else if k = 2 then b else c

/-- A family of boards closed under all releases and admitting each required insertion. -/
structure Safe (n a b c : ℕ) (F : Set (List ℕ)) : Prop where
  empty : List.replicate n 0 ∈ F
  size : ∀ {w}, w ∈ F → width w = n
  release : ∀ {k x y}, 1 ≤ k → k ≤ 3 → y ∈ F → Insert k x y → x ∈ F
  place : ∀ {k x}, 1 ≤ k → k ≤ 3 → x ∈ F → load x < threshold a b c k →
    ∃ y ∈ F, Insert k x y

/-- A history-dependent strategy gives such a family by collecting its reachable boards.
Conversely the allocator can fix a witness to each required insertion. -/
def Feasible (n a b c : ℕ) : Prop := ∃ F, Safe n a b c F

/-- The total volume including the arrival is at most the budget. -/
def Serves (n m : ℕ) : Prop := Feasible n m (m - 1) (m - 2)

end ThreeSize
-- END SHARED DEFINITIONS

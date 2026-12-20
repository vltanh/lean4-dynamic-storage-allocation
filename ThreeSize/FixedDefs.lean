module

public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Data.List.Basic
public import Mathlib.Order.Bounds.Defs

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace ThreeSize.Fixed

/-- Bits of weight 1, 2 and 4 mark starts of units, pairs and triples. -/
def permits (a k : ℕ) : Bool := a.testBit (k - 1)

/-- Every mask describes only starts fitting in the remaining suffix. -/
def Fits : List ℕ → Prop
  | [] => True
  | a :: x => a < 2 ^ min 3 (x.length + 1) ∧ Fits x

/-- Read an occupancy word from left to right. The first argument counts positions
still occupied by a block started on the left. Start with zero. -/
inductive Packing : ℕ → List ℕ → List Bool → Prop
  | nil (q) : Packing q [] []
  | busy {q a x y} : Packing q x y → Packing (q + 1) (a :: x) (true :: y)
  | skip {a x y} : Packing 0 x y → Packing 0 (a :: x) (false :: y)
  | fill {a x y b} : 1 ≤ b → b ≤ 3 → permits a b →
      Packing (b - 1) x y → Packing 0 (a :: x) (true :: y)

/-- Every listed interval of length `k` meets an occupied position. -/
def Blocks (x : List ℕ) (k : ℕ) (y : List Bool) : Prop :=
  ∀ i a, x[i]? = some a → permits a k → true ∈ (y.drop i).take k

/-- Every listed packing below threshold `d` leaves a free listed start of length `k`. -/
def Safe (x : List ℕ) (k d : ℕ) : Prop :=
  ∀ y, Packing 0 x y → Blocks x k y → d ≤ y.count true

end ThreeSize.Fixed
-- END SHARED DEFINITIONS

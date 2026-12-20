module

public import ThreeSize.Defs
public import Mathlib.Data.Finset.Card

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace ThreeSize.Fixed

/-- A block of length `k` occurs at address `i` on some board in the family. -/
def Offered (F : Set (List ℕ)) (i k : ℕ) : Prop :=
  ∃ l r, width l = i ∧ l ++ [k] ++ r ∈ F

/-- Every packing of offered options outside the exceptional starts is admitted
when its volume respects the budget. The set `E k` records addresses for size `k`. -/
def Exceptions (n m : ℕ) (F : Set (List ℕ)) (E : ℕ → Finset ℕ) : Prop :=
  ∀ w, width w = n → load w ≤ m →
    (∀ (l r : List ℕ) (k : ℕ), w = l ++ [k] ++ r → 1 ≤ k →
      Offered F (width l) k ∧ width l ∉ E k) → w ∈ F

end ThreeSize.Fixed
-- END SHARED DEFINITIONS

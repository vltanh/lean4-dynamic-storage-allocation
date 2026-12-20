module

public import ThreeSize.Defs

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace ThreeSize

/-- Place a whole block at a global address divisible by its length. -/
def AlignedInsert (k : ℕ) (x y : List ℕ) : Prop :=
  ∃ l r, width l % k = 0 ∧ x = l ++ List.replicate k 0 ++ r ∧ y = l ++ [k] ++ r

/-- The allocator can choose an aligned insertion at every move. The choice
may depend on the entire board and need not belong to a fixed list. -/
def AlignedFeasible (n a b c : ℕ) : Prop :=
  ∃ F, Safe n a b c F ∧ ∀ {k x}, 1 ≤ k → k ≤ 3 → x ∈ F → load x < threshold a b c k →
    ∃ y ∈ F, AlignedInsert k x y

end ThreeSize
-- END SHARED DEFINITIONS

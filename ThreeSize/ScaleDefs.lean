module

public import ThreeSize.Defs

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace ThreeSize

/-- Online service for positive sizes from `S`. A request must fit the
budget including its arrival. Every whole live block may be released. -/
def Handles (S : Set ℕ) (n M : ℕ) : Prop :=
  ∃ F : Set (List ℕ), List.replicate n 0 ∈ F ∧
    (∀ x ∈ F, width x = n) ∧
    (∀ {k x y}, 0 < k → y ∈ F → Insert k x y → x ∈ F) ∧
    (∀ {k x}, 0 < k → k ∈ S → x ∈ F → load x + k ≤ M → ∃ y ∈ F, Insert k x y)

end ThreeSize
-- END SHARED DEFINITIONS

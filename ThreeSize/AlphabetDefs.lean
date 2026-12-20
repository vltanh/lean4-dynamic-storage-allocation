module

public import ThreeSize.ScaleDefs
public import Mathlib.Basic.Real.Basic

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace ThreeSize

/-- Start with lengths 1, 2, 3 and repeat at powers of the spacing factor `q`. -/
def spaced (q : ℕ) : ℕ → List ℕ
  | 0 => []
  | j + 1 => 1 :: 2 :: 3 :: (spaced q j).map (q * ·)

/-- The Baeza-Yates expression for a sorted list of positive lengths.
Each adjacent pair contributes one minus the ratio of the shorter to the longer. -/
noncomputable def predicted (xs : List ℕ) : ℝ :=
  if xs.isEmpty then 0 else
    1 + (xs.zipWith (fun a b => 1 - (a : ℝ) / b) xs.tail).sum

end ThreeSize
-- END SHARED DEFINITIONS

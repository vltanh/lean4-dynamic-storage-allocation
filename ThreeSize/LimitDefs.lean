module

public import ThreeSize.Defs
public import Mathlib.Order.Lattice.Nat

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace ThreeSize

/-- Least arena width sufficient for every admissible request at budget `m`. -/
noncomputable def arena (m : ℕ) : ℕ := sInf {n | Serves n m}

end ThreeSize
-- END SHARED DEFINITIONS

module

public import ThreeSize.FixedInequality

/-!
## Near equality in the fixed-list bound

A suffix carries a lower bound on the slack in the weighted inequality.
A mark count of six denotes a row where the remaining slack suffices
for every continuation. Other rows track the pair cost and width modulo three.
-/

@[expose] public section

namespace ThreeSize.Fixed.Rounding

structure Entry where
  depth : ℕ
  slack : ℤ
  marks : ℕ
  cost : ℤ
  residue : ℕ
  pairs : Costs
  triples : Costs
  edges : List (ℕ × ℤ × ℤ)

def get (d : List Entry) (i : ℕ) : Entry :=
  d[i]?.getD ⟨0, 0, 0, 0, 0, Costs.empty, Costs.empty, []⟩

def edge (r : Entry) (a : ℕ) := r.edges[a]?.getD (0, 0, 0)

def nextOK (d : List Entry) (r : Entry) (a : ℕ) : Bool :=
  let m := (permits a 1).toNat
  let (j, s, t) := edge r a
  let z := get d j
  decide (r.marks = 5 ∧ m = 1) ||
    (decide (j < d.length ∧ z.depth = min 2 (r.depth + 1)) &&
    (r.pairs.step a 2).fits z.pairs s && (r.triples.step a 3).fits z.triples t &&
    decide (z.slack + 2*s + 6*t + 3*m ≤ r.slack + 6) &&
    decide (z.marks = 6 ∨ (r.marks ≠ 6 ∧ z.marks = r.marks + m ∧
      z.cost = r.cost + s ∧ z.residue = (r.residue + 1) % 3)))

def finalOK (r : Entry) : Bool :=
  decide (r.pairs.clear = some 0 ∧ r.triples.clear = some 0 ∧ 0 ≤ r.slack ∧
    (r.marks = 6 → 2 ≤ r.slack) ∧
    (r.marks = 4 → r.cost = 3 → 0 < r.slack) ∧
    (r.marks = 5 → r.cost = 4 → r.residue = 0 → 1 < r.slack))

def verify (d : List Entry) : Bool :=
  (List.range d.length).all fun i =>
    finalOK (get d i) && (List.range (2 ^ ((get d i).depth + 1))).all (nextOK d (get d i))

end ThreeSize.Fixed.Rounding

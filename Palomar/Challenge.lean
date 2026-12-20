module

public import Mathlib.Analysis.Subadditive
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Finset.Card

/-!
# Online allocation of contiguous blocks

A known budget bounds live volume including the arrival. Allocations are
immediate, blocks never move and future releases are unknown. The reachable
boards of any winning strategy form a safe family, and selecting a witness
per insertion gives a strategy. Width counts payload positions.

For lengths 1, 2 and 3 the limiting ratio lies between 7/4 and 295/164.
This refutes Baeza-Yates's conjectured equality at 11/6. Geometrically
spaced copies give an unbounded additive gap in the predicted factor.
Fixed lists require every free listed choice to work.
Global alignment costs 23/12 even for adaptive play.

The regional upper bound is unconditional. Only regionalMinimum uses
external finite exclusions, stated explicitly as localBound and splitBound.
-/

@[expose] public section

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

namespace ThreeSize

/-- Least arena width sufficient for every admissible request at budget `m`. -/
noncomputable def arena (m : ℕ) : ℕ := sInf {n | Serves n m}

end ThreeSize

namespace ThreeSize

/-- Online service for positive sizes from `S`. A request must fit the
budget including its arrival. Every whole live block may be released. -/
def Handles (S : Set ℕ) (n M : ℕ) : Prop :=
  ∃ F : Set (List ℕ), List.replicate n 0 ∈ F ∧
    (∀ x ∈ F, width x = n) ∧
    (∀ {k x y}, 0 < k → y ∈ F → Insert k x y → x ∈ F) ∧
    (∀ {k x}, 0 < k → k ∈ S → x ∈ F → load x + k ≤ M → ∃ y ∈ F, Insert k x y)

end ThreeSize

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

namespace ThreeSize

/-- Profiles obtained solely by adding the guarantees of independent regions. -/
inductive Regional : ℕ → ℕ → ℕ → ℕ → Prop
  | single {n a b c} : n ≤ 23 → Feasible n a b c → Regional n a b c
  | add {n a b c w i j k} : Regional n a b c → Regional w i j k →
      Regional (n+w) (a+i) (b+j) (c+k)

/-- A budget covered by adding regional guarantees. -/
def Covers (m n : ℕ) : Prop :=
  ∃ a b c, Regional n a b c ∧ m ≤ a ∧ m - 1 ≤ b ∧ m - 2 ≤ c

/-- Small nonnegative slacks generated by 5, 6 and 7, and their cofinite tail. -/
def allowed (s : ℕ) : Bool :=
  decide (s = 0 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ 10 ≤ s)

def regionalWidth (m : ℕ) : ℕ :=
  let w := (295*m - 224) / 164
  if m = 1 ∨ m = 4 ∨ m = 19 ∨ ¬ allowed (164*w + 387 - 295*m) then w+1 else w

end ThreeSize

open ThreeSize Filter
open scoped Topology

namespace Allocation

theorem limit :
    ∃ r : ℝ, Tendsto (fun m : ℕ => (arena m : ℝ) / m) atTop (𝓝 r) ∧
      7/4 ≤ r ∧ r ≤ 295/164 ∧ r < 11/6 ∧
      (r = 295/164 ↔ ∀ n a b c, Feasible n a b c → 70*a + 63*b + 162*c ≤ 164*n) := by sorry

theorem geometric (q j : ℕ) (hq : 4 ≤ q) (hj : 0 < j) :
    (spaced q j).Pairwise (· < ·) ∧ (spaced q j).length = 3 * j ∧
      predicted (spaced q j) = (j : ℝ) * (11/6) - (j - 1 : ℝ) * (3 / q) ∧
      ∀ m : ℕ, ∃ n, Handles {k | k ∈ spaced q j} n m ∧ (n : ℝ) ≤ m * (j * (295/164 : ℝ)) := by sorry

theorem gap (j : ℕ) (hj : 0 < j) :
    (spaced 180 j).Pairwise (· < ·) ∧ (spaced 180 j).length = 3 * j ∧
      ∀ m : ℕ, ∃ n, Handles {k | k ∈ spaced 180 j} n m ∧
        (n : ℝ) ≤ m * (predicted (spaced 180 j) - (j : ℝ) / 60) := by sorry

theorem alphabet (xs : List ℕ) :
    ∃ (f : ℕ → ℕ) (r : ℝ), (∀ m, IsLeast {n | Handles {k | k ∈ xs} n m} (f m)) ∧
      Tendsto (fun m : ℕ => (f m : ℝ) / m) atTop (𝓝 r) := by sorry

theorem unbounded (d : ℝ) :
    ∃ (xs : List ℕ) (f : ℕ → ℕ) (r : ℝ), xs ≠ [] ∧ xs.Pairwise (· < ·) ∧ (∀ k ∈ xs, 0 < k) ∧
      (∀ m, IsLeast {n | Handles {k | k ∈ xs} n m} (f m)) ∧
      Tendsto (fun m : ℕ => (f m : ℝ) / m) atTop (𝓝 r) ∧ r + d < predicted xs := by sorry

theorem finite (m : ℕ) (hm : 2 ≤ m) :
    m ≤ arena m ∧ 7*m ≤ 4*arena m + 9 ∧ 164*arena m + 193 ≤ 295*m := by sorry

theorem profile {n a b c : ℕ} (h : Feasible n a b c) :
    2*a + b + 4*c ≤ 4*n := by sorry

theorem narrowest : IsLeast {n | Feasible n 10 10 9} 17 := by sorry

theorem blocking : ∃ F, Safe 17 10 10 9 F ∧ ∀ k, 1 ≤ k → k ≤ 3 →
    ∃ x ∈ F, load x = threshold 10 10 9 k ∧ ∀ y ∈ F, ¬ ThreeSize.Insert k x y := by sorry

theorem balance {n a b c : ℕ} (h : Feasible n a b c) :
    ∃ q w, 0 < q ∧ Feasible w (164*q) (164*q) (164*q) ∧
      w + 70*a + 63*b + 162*c = 295*q + 164*n := by sorry

theorem fixed {x : List ℕ} {a b c : ℕ} (hx : Fixed.Fits x)
    (ha : Fixed.Safe x 1 a) (hb : Fixed.Safe x 2 b) (hc : Fixed.Safe x 3 c) :
    Feasible x.length a b c ∧ 3*a + 2*b + 6*c ≤ 6*x.length := by sorry

theorem lists (m : ℕ) :
    IsLeast {n | ∃ x : List ℕ, x.length = n ∧ Fixed.Fits x ∧ Fixed.Safe x 1 m ∧
      Fixed.Safe x 2 (m - 1) ∧ Fixed.Safe x 3 (m - 2)}
      (if m = 1 then 1 else if m = 4 then 6 else (11*m - 9) / 6) := by sorry

theorem alignedProfile {n a b c : ℕ} (h : AlignedFeasible n a b c) :
    5*a + 6*b + 12*c ≤ 12*n := by sorry

theorem alignedGame (m : ℕ) :
    AlignedFeasible (Fixed.alignedOptimum m) m (m-1) (m-2) ∧
    ∀ n, AlignedFeasible n m (m-1) (m-2) →
      23*m ≤ 12*n + 30 ∧ Fixed.alignedOptimum m ≤ n+1 := by sorry

theorem aligned (m : ℕ) :
    IsLeast {n | ∃ x : List ℕ, x.length = n ∧ Fixed.Fits x ∧ Fixed.Aligned x ∧
      Fixed.Safe x 1 m ∧ Fixed.Safe x 2 (m - 1) ∧ Fixed.Safe x 3 (m - 2)}
      (Fixed.alignedOptimum m) := by sorry

theorem mixed (m p : ℕ) :
    IsLeast {n | Mixed m p n} (mixedLower m p + (extra m p).toNat) := by sorry

theorem compactWidth (m : ℕ) (hm : 1 ≤ m) :
    ∃ n, Mixed m m n ∧ Serves n m ∧ 5*n + 4 ≤ 9*m ∧ (2 ≤ m → 5*n + 5 ≤ 9*m) := by sorry

theorem exceptions {n a b c m : ℕ} {F : Set (List ℕ)} {E : ℕ → Finset ℕ}
    (hF : Safe n a b c F) (hE : Fixed.Exceptions n m F E)
    (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m) :
    3*a + 2*b + 6*c ≤ 6*n + 3*(E 1).card + 4*(E 2).card + 18*(E 3).card := by sorry

theorem regional (m : ℕ) : Covers m (regionalWidth m) ∧ Serves (regionalWidth m) m := by sorry

theorem regionalMinimum
    (localBound : ∀ n a b c, n ≤ 23 → Feasible n a b c →
      ∃ s, allowed s ∧ 70*a + 63*b + 162*c + s = 164*n)
    (splitBound : ∀ n a b c, 9 ≤ n → n ≤ 23 → a ≤ 19 → b ≤ 18 → c ≤ 17 →
      Feasible n a b c → ¬ Feasible (32-n) (19-a) (18-b) (17-c))
    (m : ℕ) : IsLeast {n | Covers m n} (regionalWidth m) := by sorry

end Allocation

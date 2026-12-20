module

public import ThreeSize

public section

open ThreeSize Filter
open scoped Topology

namespace Allocation

theorem limit :
    ∃ r : ℝ, Tendsto (fun m : ℕ => (arena m : ℝ) / m) atTop (𝓝 r) ∧
      7/4 ≤ r ∧ r ≤ 295/164 ∧ r < 11/6 ∧
      (r = 295/164 ↔ ∀ n a b c, Feasible n a b c → 70*a + 63*b + 162*c ≤ 164*n) :=
  limit_bounds

theorem geometric (q j : ℕ) (hq : 4 ≤ q) (hj : 0 < j) :
    (spaced q j).Pairwise (· < ·) ∧ (spaced q j).length = 3 * j ∧
      predicted (spaced q j) = (j : ℝ) * (11/6) - (j - 1 : ℝ) * (3 / q) ∧
      ∀ m : ℕ, ∃ n, Handles {k | k ∈ spaced q j} n m ∧ (n : ℝ) ≤ m * (j * (295/164 : ℝ)) :=
  geometric_family q j hq hj

theorem gap (j : ℕ) (hj : 0 < j) :
    (spaced 180 j).Pairwise (· < ·) ∧ (spaced 180 j).length = 3 * j ∧
      ∀ m : ℕ, ∃ n, Handles {k | k ∈ spaced 180 j} n m ∧
        (n : ℝ) ≤ m * (predicted (spaced 180 j) - (j : ℝ) / 60) :=
  geometric_gap j hj

theorem alphabet (xs : List ℕ) :
    ∃ (f : ℕ → ℕ) (r : ℝ), (∀ m, IsLeast {n | Handles {k | k ∈ xs} n m} (f m)) ∧
      Tendsto (fun m : ℕ => (f m : ℝ) / m) atTop (𝓝 r) :=
  alphabet_limit xs

theorem unbounded (d : ℝ) :
    ∃ (xs : List ℕ) (f : ℕ → ℕ) (r : ℝ), xs ≠ [] ∧ xs.Pairwise (· < ·) ∧ (∀ k ∈ xs, 0 < k) ∧
      (∀ m, IsLeast {n | Handles {k | k ∈ xs} n m} (f m)) ∧
      Tendsto (fun m : ℕ => (f m : ℝ) / m) atTop (𝓝 r) ∧ r + d < predicted xs :=
  unbounded_gap d

theorem finite (m : ℕ) (hm : 2 ≤ m) :
    m ≤ arena m ∧ 7*m ≤ 4*arena m + 9 ∧ 164*arena m + 193 ≤ 295*m :=
  ⟨le_arena m, finite_bounds m hm⟩

theorem profile {n a b c : ℕ} (h : Feasible n a b c) :
    2*a + b + 4*c ≤ 4*n :=
  profile_lower h

theorem narrowest : IsLeast {n | Feasible n 10 10 9} 17 :=
  ⟨cell, fun n h => by have := profile_lower (show Feasible n 10 10 9 from h); omega⟩

theorem blocking : ∃ F, Safe 17 10 10 9 F ∧ ∀ k, 1 ≤ k → k ≤ 3 →
    ∃ x ∈ F, load x = threshold 10 10 9 k ∧ ∀ y ∈ F, ¬ ThreeSize.Insert k x y :=
  cell_exact

theorem balance {n a b c : ℕ} (h : Feasible n a b c) :
    ∃ q w, 0 < q ∧ Feasible w (164*q) (164*q) (164*q) ∧
      w + 70*a + 63*b + 162*c = 295*q + 164*n :=
  balance_exact h

theorem fixed {x : List ℕ} {a b c : ℕ} (hx : Fixed.Fits x)
    (ha : Fixed.Safe x 1 a) (hb : Fixed.Safe x 2 b) (hc : Fixed.Safe x 3 c) :
    Feasible x.length a b c ∧ 3*a + 2*b + 6*c ≤ 6*x.length :=
  ⟨Fixed.feasible hx ha hb hc, Fixed.weighted hx ha hb hc⟩

theorem lists (m : ℕ) :
    IsLeast {n | ∃ x : List ℕ, x.length = n ∧ Fixed.Fits x ∧ Fixed.Safe x 1 m ∧
      Fixed.Safe x 2 (m - 1) ∧ Fixed.Safe x 3 (m - 2)}
      (if m = 1 then 1 else if m = 4 then 6 else (11*m - 9) / 6) :=
  Fixed.optimal m

theorem alignedProfile {n a b c : ℕ} (h : AlignedFeasible n a b c) :
    5*a + 6*b + 12*c ≤ 12*n :=
  aligned_profile h

theorem alignedGame (m : ℕ) :
    AlignedFeasible (Fixed.alignedOptimum m) m (m-1) (m-2) ∧
    ∀ n, AlignedFeasible n m (m-1) (m-2) →
      23*m ≤ 12*n + 30 ∧ Fixed.alignedOptimum m ≤ n+1 :=
  aligned_game m

theorem aligned (m : ℕ) :
    IsLeast {n | ∃ x : List ℕ, x.length = n ∧ Fixed.Fits x ∧ Fixed.Aligned x ∧
      Fixed.Safe x 1 m ∧ Fixed.Safe x 2 (m - 1) ∧ Fixed.Safe x 3 (m - 2)}
      (Fixed.alignedOptimum m) :=
  Fixed.aligned_optimal m

theorem alignedPeriod :
    ∃ f : ℕ → ℕ, (∀ m, IsLeast {n | AlignedFeasible n m (m-1) (m-2)} (f m)) ∧
      ∃ N : ℕ, ∀ m ≥ N, f (m+72) = f m + 138 :=
  aligned_eventual

theorem mixed (m p : ℕ) :
    IsLeast {n | Mixed m p n} (mixedLower m p + (extra m p).toNat) :=
  mixed_optimal m p

theorem compactWidth (m : ℕ) (hm : 1 ≤ m) :
    ∃ n, Mixed m m n ∧ Serves n m ∧ 5*n + 4 ≤ 9*m ∧ (2 ≤ m → 5*n + 5 ≤ 9*m) :=
  compact m hm

theorem exceptions {n a b c m : ℕ} {F : Set (List ℕ)} {E : ℕ → Finset ℕ}
    (hF : Safe n a b c F) (hE : Fixed.Exceptions n m F E)
    (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m) :
    3*a + 2*b + 6*c ≤ 6*n + 3*(E 1).card + 4*(E 2).card + 18*(E 3).card :=
  Fixed.exceptions_profile hF hE ha hb hc

theorem regional (m : ℕ) : Covers m (regionalWidth m) ∧ Serves (regionalWidth m) m :=
  ⟨regional_upper m, (regional_upper m).serves⟩

theorem regionalMinimum
    (localBound : ∀ n a b c, n ≤ 23 → Feasible n a b c →
      ∃ s, allowed s ∧ 70*a + 63*b + 162*c + s = 164*n)
    (splitBound : ∀ n a b c, 9 ≤ n → n ≤ 23 → a ≤ 19 → b ≤ 18 → c ≤ 17 →
      Feasible n a b c → ¬ Feasible (32-n) (19-a) (18-b) (17-c))
    (m : ℕ) : IsLeast {n | Covers m n} (regionalWidth m) :=
  regional_optimal localBound splitBound m

end Allocation

module

public import ThreeSize.AlphabetDefs
public import ThreeSize.Scale
public import ThreeSize.Finite
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Geometrically spaced request lengths

Independent arenas give the same leading upper bound at every scale.
In the Baeza-Yates expression the transition between successive scales
costs one minus three divided by the spacing factor.
-/

public section

namespace ThreeSize

variable {q : ℕ}

theorem spaced_length (q j : ℕ) : (spaced q j).length = 3 * j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [spaced, ih]; omega

theorem spaced_pos (hq : 0 < q) (j : ℕ) : ∀ k ∈ spaced q j, 0 < k := by
  induction j with
  | zero => simp [spaced]
  | succ j ih =>
    intro k hk
    simp only [spaced, List.mem_cons, List.mem_map] at hk
    rcases hk with rfl | rfl | rfl | ⟨x, hx, rfl⟩
    · decide
    · decide
    · decide
    · exact Nat.mul_pos hq (ih _ hx)

theorem spaced_order (hq : 4 ≤ q) (j : ℕ) : (spaced q j).Pairwise (· < ·) := by
  have hpos : 0 < q := by omega
  induction j with
  | zero => exact .nil
  | succ j ih =>
    have gap : ∀ k ∈ (spaced q j).map (q * ·), 3 < k := by
      intro k hk
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
      have h := Nat.mul_le_mul_left q (show 1 ≤ x from spaced_pos hpos j x hx)
      omega
    rw [spaced, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, gap, ih.map _ (fun _ _ h => Nat.mul_lt_mul_of_pos_left h hpos)⟩
    · intro k hk
      simp only [List.mem_cons] at hk
      rcases hk with rfl | rfl | hk
      · decide
      · decide
      · exact lt_trans (by decide) (gap _ hk)
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · decide
      · exact lt_trans (by decide) (gap _ hk)

private theorem predicted_step (a b : ℕ) (xs : List ℕ) :
    predicted (a :: b :: xs) = 1 - (a : ℝ) / b + predicted (b :: xs) := by
  simp [predicted]
  ring

theorem predicted_mul (hq : 0 < q) (xs : List ℕ) :
    predicted (xs.map (q * ·)) = predicted xs := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    cases t with
    | nil => simp [predicted]
    | cons y t =>
      rw [List.map_cons, List.map_cons, predicted_step, predicted_step x y]
      rw [List.map_cons] at ih
      rw [ih, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hq.ne')]

theorem predicted_spaced (hq : 0 < q) (j : ℕ) (hj : 0 < j) :
    predicted (spaced q j) = (j : ℝ) * (11/6) - (j - 1 : ℝ) * (3 / q) := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      norm_num [spaced, predicted]
    | succ j =>
      have hm := predicted_mul hq (spaced q (j+1))
      rw [spaced, List.map_cons, Nat.mul_one] at hm
      rw [spaced] at ih
      rw [spaced, predicted_step, predicted_step]
      rw [spaced, List.map_cons, Nat.mul_one, predicted_step, hm, ih (by omega)]
      push_cast
      ring

private theorem combine_alphabets (q j : ℕ) :
    {k | k ∈ spaced q (j + 1)} =
      {1, 2, 3} ∪ ((q * ·) '' {k | k ∈ spaced q j}) := by
  ext k
  change k ∈ spaced q (j+1) ↔
    (k = 1 ∨ k = 2 ∨ k = 3) ∨ ∃ i ∈ spaced q j, q * i = k
  simp only [spaced, List.mem_cons, List.mem_map, or_assoc]

private theorem width_for_scales (hq : 0 < q)
    (base : ∀ m : ℕ, ∃ n, Serves n m ∧ 164*n ≤ 295*m) (j m : ℕ) :
    ∃ n, Handles {k | k ∈ spaced q j} n m ∧ 164*n ≤ 295*m*j := by
  induction j generalizing m with
  | zero =>
    refine ⟨0, ?_, by simp⟩
    simpa [spaced] using Handles.empty m
  | succ j ih =>
    obtain ⟨u, hu, wu⟩ := base m
    obtain ⟨v, hv, wv⟩ := ih (m / q)
    rw [combine_alphabets]
    refine ⟨_, hu.handles.union (hv.scale hq), ?_⟩
    calc
      164 * (u + q*v) = 164*u + q*(164*v) := by ring
      _ ≤ 295*m + q*(295*(m/q)*j) := Nat.add_le_add wu (Nat.mul_le_mul_left q wv)
      _ = 295*m + 295*(q*(m/q))*j := by ring
      _ ≤ 295*m + 295*m*j := Nat.add_le_add_left
        (Nat.mul_le_mul_right j (Nat.mul_le_mul_left 295 (Nat.mul_div_le m q))) _
      _ = 295*m*(j+1) := by ring

private theorem all_budgets (m : ℕ) : ∃ n, Serves n m ∧ 164*n ≤ 295*m := by
  by_cases hm : 2 ≤ m
  · have h := (finite_bounds m hm).2
    exact ⟨_, arena_spec m, by omega⟩
  have : m = 0 ∨ m = 1 := by omega
  rcases this with rfl | rfl
  · exact ⟨0, Feasible.zero, by decide⟩
  · obtain ⟨h, ha, hb, hc⟩ := Fixed.certified [1] 1 0 0 (by decide)
    exact ⟨1, Fixed.feasible h ha hb hc, by decide⟩

theorem spaced_arenas (hq : 0 < q) (j m : ℕ) :
    ∃ n, Handles {k | k ∈ spaced q j} n m ∧ (n : ℝ) ≤ m * (j * (295/164 : ℝ)) := by
  obtain ⟨n, hn, hw⟩ := width_for_scales hq all_budgets j m
  refine ⟨n, hn, ?_⟩
  have hr : 164 * (n : ℝ) ≤ 295 * (m : ℝ) * j := by exact_mod_cast hw
  linarith

/-- The Baeza-Yates expression and an achievable width for every spacing.
Each transition between successive triples subtracts `3 / q` from the sum
of their separate expressions. -/
theorem geometric_family (q j : ℕ) (hq : 4 ≤ q) (hj : 0 < j) :
    (spaced q j).Pairwise (· < ·) ∧ (spaced q j).length = 3 * j ∧
      predicted (spaced q j) = (j : ℝ) * (11/6) - (j - 1 : ℝ) * (3 / q) ∧
      ∀ m : ℕ, ∃ n, Handles {k | k ∈ spaced q j} n m ∧ (n : ℝ) ≤ m * (j * (295/164 : ℝ)) :=
  ⟨spaced_order hq j, spaced_length q j, predicted_spaced (by omega) j hj,
    spaced_arenas (by omega) j⟩

/-- With spacing 180 the violation of the Baeza-Yates equality conjecture
grows at least linearly in the number of scales, for every positive budget. -/
theorem geometric_gap (j : ℕ) (hj : 0 < j) :
    (spaced 180 j).Pairwise (· < ·) ∧ (spaced 180 j).length = 3 * j ∧
      ∀ m : ℕ, ∃ n, Handles {k | k ∈ spaced 180 j} n m ∧
        (n : ℝ) ≤ m * (predicted (spaced 180 j) - (j : ℝ) / 60) := by
  obtain ⟨ho, hl, hp, hu⟩ := geometric_family 180 j (by decide) hj
  refine ⟨ho, hl, ?_⟩
  intro m
  obtain ⟨n, hn, hw⟩ := hu m
  refine ⟨n, hn, hw.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  rw [hp]
  norm_num
  linarith [Nat.cast_nonneg (α := ℝ) j]

end ThreeSize

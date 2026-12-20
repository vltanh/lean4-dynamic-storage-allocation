module

public import ThreeSize.Alphabet
public import ThreeSize.Limit

/-!
# Limiting ratio for an arbitrary finite alphabet

Splitting the budget between arenas may leave a block that fits neither.
An extra arena of fixed capacity absorbs this loss and gives a subadditive bound.
-/

public section

namespace ThreeSize

open Filter
open scoped Topology

private theorem provision (xs : List ℕ) (m : ℕ) :
    ∃ n, Handles {k | k ∈ xs} n m := by
  induction xs with
  | nil => exact ⟨0, by simpa using Handles.empty m⟩
  | cons b t ih =>
    obtain ⟨n, hn⟩ := ih
    have hs : ∃ u, Handles {b} u m := by
      by_cases hb : b = 0
      · obtain ⟨F, he, hw, hr, _⟩ := Handles.empty m
        refine ⟨0, F, he, hw, hr, ?_⟩
        rintro k x hk (rfl : k = b)
        omega
      obtain ⟨F, he, hw, hr, hp⟩ :=
        (arena_spec (m / b)).handles.scale (M := m) (Nat.pos_of_ne_zero hb)
      refine ⟨_, F, he, hw, hr, ?_⟩
      rintro k x hk (rfl : k = b)
      exact hp hk ⟨1, by simp, Nat.mul_one _⟩
    obtain ⟨u, hu⟩ := hs
    have he : {k | k ∈ b :: t} = {b} ∪ {k | k ∈ t} := by ext; simp
    rw [he]
    exact ⟨_, hu.union hn⟩

private theorem fuse {S : Set ℕ} {M L m n u B : ℕ}
    (h : Handles S n M) (g : Handles S u L) (hb : ∀ k ∈ S, k ≤ B)
    (hm : m + B ≤ M + L) : Handles S (n + u) m := by
  apply h.combine g
  intro k hk a b hl
  have := hb k hk
  by_cases h : a+k ≤ M
  · exact Or.inl ⟨hk, h⟩
  exact Or.inr ⟨hk, by omega⟩

theorem alphabet_limit (xs : List ℕ) :
    ∃ (f : ℕ → ℕ) (r : ℝ), (∀ m, IsLeast {n | Handles {k | k ∈ xs} n m} (f m)) ∧
      Tendsto (fun m : ℕ => (f m : ℝ) / m) atTop (𝓝 r) := by
  let f (m : ℕ) := sInf {n | Handles {k | k ∈ xs} n m}
  have best (m : ℕ) : IsLeast {n | Handles {k | k ∈ xs} n m} (f m) :=
    ⟨Nat.sInf_mem (provision xs m), fun _ hn => Nat.sInf_le hn⟩
  have bound : ∀ k ∈ {k | k ∈ xs}, k ≤ xs.sum := by
    intro k hk
    exact List.single_le_sum (fun a _ => Nat.zero_le a) k hk
  let c := f (2*xs.sum)
  have add (m n : ℕ) : f (m+n) ≤ f m + c + f n := by
    have h : Handles {k | k ∈ xs} (f m + c) (m+xs.sum) :=
      fuse (best m).1 (best (2*xs.sum)).1 bound (by omega)
    exact (best _).2 (fuse h (best n).1 bound (by omega))
  have hs : Subadditive (fun m : ℕ => (f m : ℝ) + c) := by
    intro m n
    change (f (m+n) : ℝ) + c ≤ (f m : ℝ) + c + ((f n : ℝ) + c)
    exact_mod_cast (show f (m+n) + c ≤ f m + c + (f n + c) by have := add m n; omega)
  have hb : BddBelow (Set.range fun m : ℕ => ((f m : ℝ) + c) / m) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact div_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hz : Tendsto (fun m : ℕ => (c : ℝ) / m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨f, hs.lim, best, ?_⟩
  simpa only [sub_zero, ← sub_div, add_sub_cancel_right] using (hs.tendsto_lim hb).sub hz

/-- The conjectured factor exceeds the true limiting optimum by more
than any prescribed real constant on some increasing positive alphabet. -/
theorem unbounded_gap (d : ℝ) :
    ∃ (xs : List ℕ) (f : ℕ → ℕ) (r : ℝ), xs ≠ [] ∧ xs.Pairwise (· < ·) ∧ (∀ k ∈ xs, 0 < k) ∧
      (∀ m, IsLeast {n | Handles {k | k ∈ xs} n m} (f m)) ∧
      Tendsto (fun m : ℕ => (f m : ℝ) / m) atTop (𝓝 r) ∧ r + d < predicted xs := by
  obtain ⟨j, hj⟩ := exists_nat_gt (max 0 (60*d))
  have hpos : (0 : ℝ) < j := lt_of_le_of_lt (le_max_left _ _) hj
  obtain ⟨ho, hlen, hg⟩ := geometric_gap j (by exact_mod_cast hpos)
  obtain ⟨f, r, hf, hr⟩ := alphabet_limit (spaced 180 j)
  have hne : spaced 180 j ≠ [] := by
    intro he
    rw [he, List.length_nil] at hlen
    have : 0 < j := by exact_mod_cast hpos
    omega
  refine ⟨_, f, r, hne, ho, spaced_pos (by decide) j, hf, hr, ?_⟩
  have h : r ≤ predicted (spaced 180 j) - (j : ℝ)/60 := by
    apply le_of_tendsto hr
    filter_upwards [eventually_ge_atTop 1] with m hm
    obtain ⟨n, hn, hwidth⟩ := hg m
    apply (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr
    rw [mul_comm]
    exact (Nat.cast_le.mpr ((hf m).2 hn)).trans hwidth
  linarith [lt_of_le_of_lt (le_max_right _ _) hj]

end ThreeSize

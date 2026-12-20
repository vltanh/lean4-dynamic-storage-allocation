module

public import ThreeSize.AlignedGame
public import ThreeSize.Composition
public import Mathlib.Order.Lattice.Nat

/-! ## Eventual periodicity of the adaptive aligned optimum -/

public section

namespace ThreeSize

private theorem extend {n m : ℕ} (hm : 2 ≤ m)
    (h : AlignedFeasible n m (m-1) (m-2)) :
    AlignedFeasible (n+138) (m+72) (m+72-1) (m+72-2) := by
  obtain ⟨x, hw, hx, hal, ha, hb, hc⟩ := Fixed.aligned_period 1
  have hg : AlignedFeasible 138 72 72 72 := by
    have := Fixed.aligned_feasible hx hal ha hb hc
    rwa [hw] at this
  obtain ⟨F, hf, pf⟩ := hg
  obtain ⟨G, hg, pg⟩ := h
  rw [Nat.add_comm n, show m+72-1 = 72+(m-1) by omega,
    show m+72-2 = 72+(m-2) by omega, Nat.add_comm m]
  refine ⟨product F G, hf.product hg, ?_⟩
  rintro k _ lo hi ⟨x, hx, y, hy, rfl⟩ hl
  have he : threshold (72+m) (72+(m-1)) (72+(m-2)) k =
      threshold 72 72 72 k + threshold m (m-1) (m-2) k := by
    unfold threshold
    split_ifs <;> rfl
  rw [he, show load (x ++ y) = load x + load y by simp [load]] at hl
  by_cases he' : load x < threshold 72 72 72 k
  · obtain ⟨z, hz, l, r, he, rfl, rfl⟩ := pf lo hi hx he'
    exact ⟨_, ⟨_, hz, y, hy, rfl⟩, l, r ++ y, he, by simp, by simp⟩
  obtain ⟨z, hz, l, r, he, rfl, rfl⟩ := pg lo hi hy (by omega)
  refine ⟨_, ⟨x, hx, _, hz, rfl⟩, x ++ l, r, ?_, by simp, by simp⟩
  rw [Fixed.w_append, hf.size hx]
  rcases show k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl | rfl | rfl <;> omega

/-- Along each progression a nonincreasing natural number reaches its minimum.
A common threshold follows by taking the maximum over the residues. -/
private theorem stabilizes (s : ℕ → ℕ) (step : ∀ m ≥ 2, s (m+72) ≤ s m) :
    ∃ N : ℕ, ∀ m ≥ N, 2 ≤ m ∧ s (m+72) = s m := by
  have one (r : ℕ) : ∃ N : ℕ, ∀ m ≥ N, m % 72 = r % 72 → s (m+72) = s m := by
    let A := {x | ∃ i : ℕ, 2 ≤ i ∧ i % 72 = r % 72 ∧ s i = x}
    have hn : A.Nonempty := ⟨s (r+72), r+72, by omega, by omega, rfl⟩
    obtain ⟨i, hi, hr, he⟩ := Nat.sInf_mem hn
    have mono (j : ℕ) : s (i+72*j) ≤ s i := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc]
        exact (step _ (by omega)).trans ih
    refine ⟨i, fun m hm hmod => le_antisymm (step m (by omega)) ?_⟩
    have ht : s m ≤ s i := by
      convert mono (m/72-i/72) using 2
      omega
    exact ht.trans (he.le.trans (Nat.sInf_le (s := A)
      ⟨m+72, by omega, by omega, rfl⟩))
  have many (k : ℕ) : ∃ N : ℕ, 2 ≤ N ∧ ∀ m ≥ N, m % 72 < k → s (m+72) = s m := by
    induction k with
    | zero => exact ⟨2, le_rfl, fun _ _ h => by omega⟩
    | succ k ih =>
      obtain ⟨a, ha, fa⟩ := ih
      obtain ⟨b, fb⟩ := one k
      refine ⟨max a b, by omega, fun m hm hr => ?_⟩
      by_cases h : m % 72 < k
      · exact fa m (by omega) h
      exact fb m (by omega) (by omega)
  obtain ⟨N, hN, h⟩ := many 72
  exact ⟨N, fun m hm => ⟨by omega, h m hm (by omega)⟩⟩

theorem aligned_eventual :
    ∃ f : ℕ → ℕ, (∀ m, IsLeast {n | AlignedFeasible n m (m-1) (m-2)} (f m)) ∧
      ∃ N : ℕ, ∀ m ≥ N, f (m+72) = f m + 138 := by
  let f (m : ℕ) := sInf {n | AlignedFeasible n m (m-1) (m-2)}
  have best (m : ℕ) : IsLeast {n | AlignedFeasible n m (m-1) (m-2)} (f m) :=
    ⟨Nat.sInf_mem ⟨_, (aligned_game m).1⟩, fun _ h => Nat.sInf_le h⟩
  let s (m : ℕ) := 12*f m + 30 - 23*m
  have step (m : ℕ) (hm : 2 ≤ m) : s (m+72) ≤ s m := by
    have := (best (m+72)).2 (extend hm (best m).1)
    unfold s
    omega
  obtain ⟨N, hn⟩ := stabilizes s step
  refine ⟨f, best, N, fun m hm => ?_⟩
  have he := (hn m hm).2
  have lb (i : ℕ) := ((aligned_game i).2 _ (best i).1).1
  unfold s at he
  have := lb m
  have := lb (m+72)
  omega

end ThreeSize

module

public import ThreeSize.Aligned

/-!
## The exact aligned optimum

When the weighted lower bound cannot be attained, one extra position
suffices. Each initial list consists of aligned cells and a final piece.
Prepending a complete group preserves the residue and slack tests.
-/

@[expose] public section

namespace ThreeSize.Fixed

theorem aligned_minimum {x : List ℕ} {m : ℕ} (hx : Fits x) (hal : Aligned x)
    (ha : Safe x 1 m) (hb : Safe x 2 (m - 1)) (hc : Safe x 3 (m - 2)) :
    alignedOptimum m ≤ x.length := by
  have hs := aligned_slack hx hal ha hb hc
  have hu := ha.units_le
  have hm : units x ≤ x.length := List.countP_le_length
  by_cases h : m < 2
  · have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl
    · exact Nat.zero_le _
    · change 1 ≤ x.length
      omega
  have hle : (23 * m - 19) / 12 ≤ x.length := by omega
  rcases Nat.eq_or_lt_of_le hle with he | hlt
  · unfold alignedOptimum
    simp only [he]
    split <;> omega
  · unfold alignedOptimum
    dsimp only
    split <;> omega

/-- The letters denote cells. Each row concatenates the cells in address order. -/
private def templates : List (List (List ℕ)) :=
  let A := [4, 0, 0, 4, 0, 0]
  let B := [4, 0, 0, 4, 2, 0]
  let C := [6, 0, 0, 4, 2, 0]
  let D := [6, 0, 0, 5, 2, 0]
  let E := [6, 0, 0, 5, 3, 1]
  let F := [6, 0, 3, 5, 2, 0]
  let G := [6, 0, 3, 5, 3, 1]
  let H := [7, 1, 3, 5, 3, 1]
  let I := [4, 0, 0, 1, 1]
  let J := [6, 0, 2, 1, 1]
  let K := [4, 0, 0, 1]
  let L := [6, 0, 2, 1]
  let M := [7, 1, 3, 1]
  let N := [4, 0, 0]
  let O := [6, 0, 0]
  let P := [2, 0]
  let Q := [3, 1]
  let R := [1]
  [[],
   [R],
   [Q],
   [M],
   [H],
   [E, Q],
   [H, O],
   [H, E],
   [H, C, Q],
   [H, E, O],
   [H, H, C],
   [H, H, B, P],
   [H, H, C, O],
   [H, H, G, B],
   [H, H, F, A, P],
   [H, H, G, C, N],
   [H, H, H, D, B],
   [H, H, G, C, B, R],
   [H, H, H, D, C, N],
   [H, H, H, C, B, L],
   [H, H, H, D, C, B, R],
   [H, H, H, H, C, C, N],
   [H, H, H, E, C, B, L],
   [H, H, H, H, C, C, B],
   [H, H, H, H, F, C, B, N],
   [H, H, H, H, C, C, C, K],
   [H, H, H, H, F, C, C, A],
   [H, H, H, H, H, C, C, C, N],
   [H, H, H, H, E, C, C, C, K],
   [H, H, H, H, H, C, C, C, B],
   [H, H, H, H, H, C, C, C, A, P],
   [H, H, H, H, H, C, C, C, C, K],
   [H, H, H, H, H, G, C, C, C, A],
   [H, H, H, H, H, E, C, C, C, A, P],
   [H, H, H, H, H, G, C, C, C, B, N],
   [H, H, H, H, H, H, D, C, C, C, A],
   [H, H, H, H, H, H, C, C, C, C, A, P],
   [H, H, H, H, H, H, D, C, C, C, B, N],
   [H, H, H, H, H, H, C, C, C, C, A, J],
   [H, H, H, H, H, H, G, C, C, C, B, A, P],
   [H, H, H, H, H, H, H, C, C, C, C, B, N],
   [H, H, H, H, H, H, E, C, C, C, C, A, J],
   [H, H, H, H, H, H, H, C, C, C, C, C, A],
   [H, H, H, H, H, H, H, F, C, C, C, C, A, N],
   [H, H, H, H, H, H, H, C, C, C, C, C, B, I],
   [H, H, H, H, H, H, H, E, C, C, C, C, C, A],
   [H, H, H, H, H, H, H, H, C, C, C, C, C, B, N],
   [H, H, H, H, H, H, H, G, C, C, C, C, B, A, L],
   [H, H, H, H, H, H, H, H, C, C, C, C, C, C, A],
   [H, H, H, H, H, H, H, H, G, C, C, C, C, C, A, N],
   [H, H, H, H, H, H, H, H, D, C, C, C, C, B, A, L],
   [H, H, H, H, H, H, H, H, G, C, C, C, C, C, B, A],
   [H, H, H, H, H, H, H, H, H, D, C, C, C, C, C, A, N],
   [H, H, H, H, H, H, H, H, G, C, C, C, C, C, C, A, K],
   [H, H, H, H, H, H, H, H, H, D, C, C, C, C, C, B, A],
   [H, H, H, H, H, H, H, H, H, C, C, C, C, C, C, B, A, Q],
   [H, H, H, H, H, H, H, H, H, D, C, C, C, C, C, C, A, K],
   [H, H, H, H, H, H, H, H, H, H, C, C, C, C, C, C, B, A],
   [H, H, H, H, H, H, H, H, H, G, C, C, C, C, C, C, A, A, P],
   [H, H, H, H, H, H, H, H, H, H, C, C, C, C, C, C, C, A, N],
   [H, H, H, H, H, H, H, H, H, H, F, C, C, C, C, C, C, A, A],
   [H, H, H, H, H, H, H, H, H, H, C, C, C, C, C, C, C, B, A, R],
   [H, H, H, H, H, H, H, H, H, H, F, C, C, C, C, C, C, B, A, N],
   [H, H, H, H, H, H, H, H, H, H, H, C, C, C, C, C, C, C, B, A],
   [H, H, H, H, H, H, H, H, H, H, E, C, C, C, C, C, C, C, B, A, R],
   [H, H, H, H, H, H, H, H, H, H, H, C, C, C, C, C, C, C, C, A, N],
   [H, H, H, H, H, H, H, H, H, H, G, C, C, C, C, C, C, C, A, A, J],
   [H, H, H, H, H, H, H, H, H, H, H, C, C, C, C, C, C, C, C, B, A, R],
   [H, H, H, H, H, H, H, H, H, H, H, G, C, C, C, C, C, C, C, B, A, N],
   [H, H, H, H, H, H, H, H, H, H, H, D, C, C, C, C, C, C, C, A, A, J],
   [H, H, H, H, H, H, H, H, H, H, H, G, C, C, C, C, C, C, C, C, A, A],
   [H, H, H, H, H, H, H, H, H, H, H, H, D, C, C, C, C, C, C, C, B, A, N],
   [H, H, H, H, H, H, H, H, H, H, H, H, C, C, C, C, C, C, C, C, A, A, L],
   [H, H, H, H, H, H, H, H, H, H, H, H, D, C, C, C, C, C, C, C, C, A, A]]

private def initialWord (m : ℕ) : List ℕ := (templates[m]?.getD []).flatten

set_option maxRecDepth 2048 in
set_option maxHeartbeats 10000000 in
private theorem initialOK : (List.range 74).all (fun m =>
    let x := initialWord m
    decide (x.length = alignedOptimum m) && gridCheck x &&
      check x m (m - 1) (m - 2)) = true := by decide +kernel

private theorem periodic {m : ℕ} (hm : 2 ≤ m) :
    alignedOptimum (m + 72) = 138 + alignedOptimum m := by
  have h : (23 * (m + 72) - 19) / 12 = 138 + (23 * m - 19) / 12 := by omega
  have hc (n : ℕ) : alignmentCost (138 + n) = alignmentCost n := by
    unfold alignmentCost
    rw [show (138 + n) % 6 = n % 6 by omega]
  unfold alignedOptimum
  simp only [h, hc]
  split <;> split <;> omega

theorem aligned_construction (m : ℕ) :
    ∃ x : List ℕ, x.length = alignedOptimum m ∧ Fits x ∧ Aligned x ∧
      Safe x 1 m ∧ Safe x 2 (m - 1) ∧ Safe x 3 (m - 2) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m < 74
    · have h := List.all_eq_true.mp initialOK m (List.mem_range.mpr hm)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hl, hg⟩, hk⟩ := h
      obtain ⟨hf, hu, hp, ht⟩ := certified _ _ _ _ hk
      exact ⟨initialWord m, hl, hf, gridCheck_sound hg, hu, hp, ht⟩
    · obtain ⟨x, hlen, hx, ha, hu, hp, ht⟩ := ih (m - 72) (by omega)
      obtain ⟨y, hylen, hy, hg, h₁, h₂, h₃⟩ := aligned_period 1
      have h := periodic (m := m - 72) (by omega)
      rw [show m - 72 + 72 = m by omega] at h
      refine ⟨y ++ x, ?_, hy.append hx, hg.append ha (by omega), ?_, ?_, ?_⟩
      · rw [List.length_append, hylen, hlen, h]
      · have := Safe.append hy h₁ hu
        rwa [show 72 * 1 + (m - 72) = m by omega] at this
      · have := Safe.append hy h₂ hp
        rwa [show 72 * 1 + (m - 72 - 1) = m - 1 by omega] at this
      · have := Safe.append hy h₃ ht
        rwa [show 72 * 1 + (m - 72 - 2) = m - 2 by omega] at this

/-- Least width for all choices from lists aligned to their respective sizes. -/
theorem aligned_optimal (m : ℕ) :
    IsLeast {n | ∃ x : List ℕ, x.length = n ∧ Fits x ∧ Aligned x ∧
      Safe x 1 m ∧ Safe x 2 (m - 1) ∧ Safe x 3 (m - 2)} (alignedOptimum m) := by
  refine ⟨aligned_construction m, ?_⟩
  rintro _ ⟨x, rfl, hx, hal, ha, hb, hc⟩
  exact aligned_minimum hx hal ha hb hc

end ThreeSize.Fixed

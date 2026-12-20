module

public import ThreeSize.LimitDefs
public import ThreeSize.FixedGame
public import ThreeSize.FixedCheck
public import ThreeSize.Composition
public import ThreeSize.Lower

/-! ## Minimum widths and the cost of equalizing thresholds -/

@[expose] public section

namespace ThreeSize

/-- Least width when all request sizes have the same threshold. -/
noncomputable def diagonal (m : ℕ) : ℕ := sInf {n | Feasible n m m m}

theorem diagonal_spec (m : ℕ) : Feasible (diagonal m) m m m := by
  obtain ⟨h, ha, hb, hc⟩ := Fixed.certified [7,1,1] 1 1 1 (by decide)
  have hf : Feasible 3 1 1 1 := Fixed.feasible h ha hb hc
  exact Nat.sInf_mem (s := {n | Feasible n m m m}) ⟨3*m, by simpa using hf.copies m⟩

theorem diagonal_min {n m : ℕ} (h : Feasible n m m m) : diagonal m ≤ n :=
  Nat.sInf_le (s := {n | Feasible n m m m}) h

theorem arena_spec (m : ℕ) : Serves (arena m) m :=
  Nat.sInf_mem (s := {n | Serves n m})
    ⟨diagonal m, (diagonal_spec m).mono le_rfl (by omega) (by omega)⟩

theorem arena_min {n m : ℕ} (h : Serves n m) : arena m ≤ n :=
  Nat.sInf_le (s := {n | Serves n m}) h

theorem load_le_width (w : List ℕ) : load w ≤ width w := by
  induction w with
  | nil => exact le_rfl
  | cons b w ih => exact Nat.add_le_add (le_max_right 1 b) ih

theorem Feasible.caps {n a b c : ℕ} (h : Feasible n a b c) : a ≤ n ∧ b ≤ n ∧ c ≤ n := by
  obtain ⟨F, hf⟩ := h
  have step (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 3) : threshold a b c k ≤ n := by
    obtain ⟨w, hw, _, hload⟩ := hf.fill lo hi (P := fun _ => True)
      (fun _ _ => trivial) hf.empty trivial
    exact hload.trans ((load_le_width w).trans_eq (hf.size hw))
  exact ⟨step 1 (by decide) (by decide), step 2 (by decide) (by decide),
    step 3 (by decide) (by decide)⟩

theorem le_arena (m : ℕ) : m ≤ arena m := (arena_spec m).caps.1

theorem arena_le_diagonal (m : ℕ) : arena m ≤ diagonal m :=
  arena_min ((diagonal_spec m).mono le_rfl (by omega) (by omega))

/-- A dedicated cell at the end of the arena supplies the missing pair
and triple capacity. -/
theorem diagonal_le_arena_add (m : ℕ) : diagonal m ≤ arena m + 3 := by
  obtain ⟨h, ha, hb, hc⟩ := Fixed.certified [4,2,0] 0 2 2 (by decide)
  have hf : Feasible 3 0 2 2 := Fixed.feasible h ha hb hc
  exact diagonal_min (((arena_spec m).add hf).mono le_rfl (by omega) (by omega))

theorem diagonal_subadditive (m n : ℕ) : diagonal (m + n) ≤ diagonal m + diagonal n :=
  diagonal_min ((diagonal_spec m).add (diagonal_spec n))

end ThreeSize

module

public import ThreeSize.Cell

/-!
# Sharp blocking thresholds for the cell

The words in the proof are the boards ADHIJKLMNQ, XCHJLNY and ADCHKLY
of Section 7. Each physically obstructs all listed starts of its target size.
-/

@[expose] public section

namespace ThreeSize
namespace Cell

open Trie

/-- Test all possible single insertions without assuming a particular choice rule. -/
def options (k : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | b :: t =>
    let later := (options k t).map (b :: ·)
    if (b :: t).take k = List.replicate k 0 then
      (k :: (b :: t).drop k) :: later
    else later

theorem mem_options {k : ℕ} (lo : 1 ≤ k) {x y : List ℕ} (h : Insert k x y) :
    y ∈ options k x := by
  obtain ⟨l, r, rfl, rfl⟩ := h
  induction l with
  | nil =>
    cases k with
    | zero => omega
    | succ k =>
      have htake : (List.replicate (k + 1) 0 ++ r).take (k + 1) =
          List.replicate (k + 1) 0 := by simp
      have hdrop : (List.replicate (k + 1) 0 ++ r).drop (k + 1) = r := by simp
      rw [List.replicate_succ, List.cons_append] at htake hdrop
      simp only [List.nil_append, List.replicate_succ, List.cons_append, options]
      rw [ite_eq_left htake, hdrop]
      simp
  | cons b l ih =>
    rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, options]
    have h := List.mem_map_of_mem (f := (b :: ·)) ih
    split
    · exact List.mem_cons_of_mem _ h
    · exact h

def accepts : Trie → List ℕ → Bool
  | final, [] => true
  | _, [] => false
  | d, b :: x => accepts (child d b) x

theorem accepts_iff {d : Trie} {x : List ℕ} : accepts d x = true ↔ Accepts d x := by
  induction x generalizing d with
  | nil => cases d <;> simp [accepts, Accepts]
  | cons b t ih => simp [accepts, Accepts, ih]

theorem block (k : ℕ) (lo : 1 ≤ k) (x : List ℕ)
    (hw : width x = 17) (ha : accepts z119 x = true)
    (hl : load x = threshold 10 10 9 k)
    (ho : (options k x).any (accepts z119) = false) :
    ∃ x ∈ boards, load x = threshold 10 10 9 k ∧ ∀ y ∈ boards, ¬ Insert k x y := by
  refine ⟨x, ⟨hw, accepts_iff.mp ha⟩, hl, ?_⟩
  intro y hy hins
  have h := List.any_eq_true.mpr ⟨y, mem_options lo hins, accepts_iff.mpr hy.2⟩
  simp [ho] at h

end Cell

theorem Cell.blocked (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 3) :
    ∃ x ∈ Cell.boards, load x = threshold 10 10 9 k ∧ ∀ y ∈ Cell.boards, ¬ Insert k x y := by
  have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl
  · exact Cell.block 1 lo [1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1]
      rfl rfl rfl (by decide +kernel)
  · exact Cell.block 2 lo [0, 2, 0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 2, 0]
      rfl rfl rfl (by decide +kernel)
  · exact Cell.block 3 lo [1, 0, 0, 1, 2, 0, 1, 0, 0, 1, 1, 0, 0, 2, 0]
      rfl rfl rfl (by decide +kernel)

/-- **Exact cell costs**. The same safe family admits witnesses of failure at each threshold. -/
theorem cell_exact : ∃ F, Safe 17 10 10 9 F ∧ ∀ k, 1 ≤ k → k ≤ 3 →
    ∃ x ∈ F, load x = threshold 10 10 9 k ∧ ∀ y ∈ F, ¬ Insert k x y := by
  exact ⟨_, Cell.guarantees, Cell.blocked⟩

end ThreeSize

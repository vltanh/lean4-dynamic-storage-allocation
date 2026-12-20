module

public import ThreeSize.Survivors

/-!
# Suffix certificates for the survivor lemma

Each row guarantees score bounds simultaneously for every incoming scan
state. A pending pair has already contributed its whole load and scan
increment, but requires the first position of the suffix to be free.
-/

@[expose] public section

namespace ThreeSize
namespace Survivor

/-- Clear columns followed by pending columns for incoming shapes 0, 2, 5. -/
def row (r : Fin 9) : List ℤ :=
  match r with
  | 0 => [0, 0, -4, 0, -6, -2, -2, 0, -4, 2, -2, 0]
  | 1 => [4, -2, -4, 2, -8, 0, -4, 0, -6, 0, -4, -2]
  | 2 => [2, -4, -2, 0, -4, 0, -4, -2, -4, 4, -4, 0]
  | 3 => [1, -1, -5, -1, -7, -3, -3, -1, -5, 1, -3, -1]
  | 4 => [2, -4, -6, 0, -10, -2, -6, -2, -8, -2, -6, -4]
  | 5 => [0, -6, -4, -2, -6, -2, -6, -4, -6, 2, -6, -2]
  | 6 => [3, -3, -5, 1, -7, -1, -5, -1, -7, 1, -5, -3]
  | 7 => [-2, -2, -6, -2, -8, -4, -4, -2, -6, 0, -4, -2]
  | 8 => [1, -3, -3, -1, -5, -1, -5, -3, -5, 3, -5, -1]

def bound (r i : Fin 9) : ℤ := (row r).getD i 0

def waiting (r : Fin 9) (i : Fin 3) : ℤ := (row r).getD (9 + i.val) 0

/-- A single subboard works regardless of which pairs are subsequently placed. -/
def Realizes (r : Fin 9) (u : List ℕ) : Prop :=
  ∃ s, Reduces u s ∧ ∀ x, (∀ b ∈ x, b ≤ 2) →
    (pairBase x = s → ∀ i, bound r i ≤ 4 * scan i x - load x - 2 * (load u : ℤ)) ∧
    (0 :: pairBase x = s → ∀ i, waiting r i ≤ 4 * scan (clear i) x - load x - 2 * (load u : ℤ))

private theorem start : Realizes 0 [] := by
  refine ⟨[], .nil, ?_⟩
  intro x _
  cases x with
  | nil =>
    have h : ∀ i, bound 0 i ≤ 0 := by decide +kernel
    simp [h, scan, load]
  | cons b t => by_cases hb : b = 2 <;> simp [pairBase, hb]

private theorem keep {u : List ℕ} {r r' : Fin 9} (hr : Realizes r u)
    (h : ∀ i, bound r' i ≤ 4 * max (shape i 1) 0 - 3 + bound r (unit i)) :
    Realizes r' (1 :: u) := by
  obtain ⟨s, hs, hcert⟩ := hr
  refine ⟨1 :: s, .keep 1 hs, ?_⟩
  intro x hx
  refine ⟨?_, by simp⟩
  cases x with
  | nil => simp [pairBase]
  | cons b t =>
    obtain ⟨hb, ht⟩ := List.forall_mem_cons.mp hx
    intro hbase i
    have : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [pairBase] at hbase
    have score := (hcert t ht).1 hbase (unit i)
    have step := h i
    simp only [scan, load, List.sum_cons] at score ⊢
    omega

private theorem skip {u : List ℕ} {r r' : Fin 9} {v : ℕ} (hr : Realizes r u)
    (hv : v = 0 ∨ v = 1)
    (h : (∀ i, bound r' i ≤ 4 * shape i 1 - 2 * (v : ℤ) + bound r (hole i)) ∧
      (∀ i, bound r' i ≤ 4 * max (shape i 2) 0 - 2 - 2 * (v : ℤ) + waiting r (pending i)) ∧
      (∀ i, waiting r' i ≤ bound r (clear i) - 2 * (v : ℤ))) :
    Realizes r' (v :: u) := by
  obtain ⟨s, hs, hcert⟩ := hr
  have hred : Reduces (v :: u) (0 :: s) := by
    rcases hv with rfl | rfl
    · exact .keep 0 hs
    · exact .drop (by decide) (by decide) hs
  refine ⟨0 :: s, hred, ?_⟩
  intro x hx
  constructor
  · cases x with
    | nil => simp [pairBase]
    | cons b t =>
      obtain ⟨hb, ht⟩ := List.forall_mem_cons.mp hx
      intro hbase i
      have : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [pairBase] at hbase
      · have score := (hcert t ht).1 hbase (hole i)
        have step := h.1 i
        simp only [scan, load, List.sum_cons] at score ⊢
        omega
      · have score := (hcert t ht).2 hbase (pending i)
        have step := h.2.1 i
        simp only [scan, load, List.sum_cons] at score ⊢
        omega
  · intro hbase i
    have score := (hcert x hx).1 (List.cons.inj hbase).2 (clear i)
    have step := h.2.2 i
    simp only [load, List.sum_cons] at score ⊢
    omega

/-- A suffix carries one of the row families in Section 3 of the manuscript. -/
private inductive Family (u : List ℕ) : Prop
  | A : Realizes 0 u → Family u
  | B : Realizes 1 u → Family u
  | C : Realizes 2 u → Family u
  | D : Realizes 3 u → Realizes 4 u → Family u
  | E : Realizes 5 u → Realizes 6 u → Family u
  | F : Realizes 7 u → Realizes 8 u → Family u

private theorem suffix {u : List ℕ} (hu : ∀ b ∈ u, b ≤ 1) : Family u := by
  induction u with
  | nil => exact .A start
  | cons v t ih =>
    obtain ⟨hv, ht⟩ := List.forall_mem_cons.mp hu
    have : v = 0 ∨ v = 1 := by omega
    rcases this with rfl | rfl
    · cases ih ht with
      | A p => exact .B (skip p (.inl rfl) (by decide +kernel))
      | B p => exact .C (skip p (.inl rfl) (by decide +kernel))
      | C p => exact .A (skip p (.inl rfl) (by decide +kernel))
      | D p q =>
        exact .E (skip q (.inl rfl) (by decide +kernel))
          (skip p (.inl rfl) (by decide +kernel))
      | E p q =>
        exact .F (skip p (.inl rfl) (by decide +kernel))
          (skip q (.inl rfl) (by decide +kernel))
      | F p q =>
        exact .D (skip q (.inl rfl) (by decide +kernel))
          (skip p (.inl rfl) (by decide +kernel))
    · cases ih ht with
      | A p => exact .D (keep p (by decide +kernel)) (skip p (.inr rfl) (by decide +kernel))
      | B p => exact .A (keep p (by decide +kernel))
      | C p => exact .A (keep p (by decide +kernel))
      | D p q => exact .F (keep p (by decide +kernel)) (keep q (by decide +kernel))
      | E _ q => exact .A (keep q (by decide +kernel))
      | F _ q => exact .A (keep q (by decide +kernel))

private theorem choose {u : List ℕ} (hu : ∀ b ∈ u, b ≤ 1) :
    ∃ r, Realizes r u ∧ 0 ≤ bound r 0 := by
  cases suffix hu with
  | A p => exact ⟨0, p, by decide⟩
  | B p => exact ⟨1, p, by decide⟩
  | C p => exact ⟨2, p, by decide⟩
  | D p _ => exact ⟨3, p, by decide⟩
  | E p _ => exact ⟨5, p, by decide⟩
  | F _ q => exact ⟨8, q, by decide⟩

end Survivor

/-- **Survivors** (`lem:survivor`). Choose unit survivors before the pair placements.
After seeing the pairs, a further release produces the stated waste. -/
theorem survivors {u : List ℕ} (hu : ∀ b ∈ u, b ≤ 1) :
    ∃ s, Reduces u s ∧ ∀ x, (∀ b ∈ x, b ≤ 2) → pairBase x = s →
      ∃ y, Reduces x y ∧ 2 * (load u : ℤ) + load x ≤ 4 * residue y 0 := by
  obtain ⟨r, ⟨s, hs, hcert⟩, hr⟩ := Survivor.choose hu
  refine ⟨s, hs, ?_⟩
  intro x hx hbase
  have hscore := (hcert x hx).1 hbase 0
  obtain ⟨y, hy, hres⟩ := Survivor.realize_scan hx
  exact ⟨y, hy, by omega⟩

end ThreeSize

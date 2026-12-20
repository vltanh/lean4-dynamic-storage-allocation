module

public import ThreeSize.Defs

/-!
# Selecting survivors before the pairs arrive

A scan from the left finds a deletion with large gap residues. The suffix
induction runs from the right, so one choice of units works for all ways
of filling the remaining positions with pairs.
-/

@[expose] public section

namespace ThreeSize

/-- Release any subset of the live blocks, leaving the others at their addresses. -/
inductive Reduces : List ℕ → List ℕ → Prop
  | nil : Reduces [] []
  | keep {x y : List ℕ} (b : ℕ) : Reduces x y → Reduces (b :: x) (b :: y)
  | drop {x y : List ℕ} {b : ℕ} : 1 ≤ b → b ≤ 3 → Reduces x y →
      Reduces (b :: x) (List.replicate b 0 ++ y)

theorem Reduces.append {x y s t : List ℕ} (h : Reduces x y) (g : Reduces s t) :
    Reduces (x ++ s) (y ++ t) := by
  induction h with
  | nil => exact g
  | keep b _ ih => exact .keep b ih
  | drop lo hi _ ih =>
    rw [List.cons_append, List.append_assoc]
    exact .drop lo hi ih

/-- Read a reversed board with a free run of length `j` on its right. -/
def residueAux : List ℕ → ℕ → ℤ
  | [], j => ↑(j % 3)
  | 0 :: xs, j => residueAux xs (j + 1)
  | (_ + 1) :: xs, j => residueAux xs 0 + ↑(j % 3)

/-- Sum of free gap lengths modulo three, counting `j` extra trailing holes. -/
def residue (x : List ℕ) (j : ℕ) : ℤ := residueAux x.reverse j

/-- Remove the pairs from a packing. -/
def pairBase (x : List ℕ) : List ℕ := x.flatMap fun b => if b = 2 then [0, 0] else [b]

namespace Survivor

/-- Differences from the value at zero trailing holes, indexed by the incoming shape. -/
def shape (i : Fin 9) (j : ℕ) : ℤ :=
  let values : ℤ × ℤ := match i with
    | 0 => (1, 2) | 1 => (1, -1) | 2 => (-1, 0) | 3 => (1, 1) | 4 => (-2, -1)
    | 5 => (0, 1) | 6 => (0, -1) | 7 => (1, 0) | 8 => (-1, -1)
  match j % 3 with
  | 0 => 0
  | 1 => values.1
  | _ => values.2

def hole : Fin 9 → Fin 9
  | 0 => 1 | 1 => 4 | 2 => 3 | 3 => 6 | 4 => 0 | 5 => 7 | 6 => 2 | 7 => 8 | 8 => 5

def unit : Fin 9 → Fin 9
  | 0 => 3 | 1 => 5 | 2 => 0 | 3 => 5 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 5 | 8 => 0

def pending : Fin 9 → Fin 3
  | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 2 | 4 => 0 | 5 => 2 | 6 => 0 | 7 => 0 | 8 => 0

def clear : Fin 3 → Fin 9
  | 0 => 0 | 1 => 2 | 2 => 5

/-- Scan increment, relative to an incoming shape. -/
def scan (i : Fin 9) : List ℕ → ℤ
  | [] => 0
  | 0 :: xs => shape i 1 + scan (hole i) xs
  | 1 :: xs => max (shape i 1) 0 + scan (unit i) xs
  | _ :: xs => max (shape i 2) 0 + scan (clear (pending i)) xs

/-- A deletion witnessing the bound may depend on the trailing gap. -/
def Attain (x : List ℕ) (i : Fin 9) (z : ℤ) : Prop :=
  ∀ j, ∃ y, Reduces x y ∧ z + shape i j ≤ residue y j

private theorem holeStep : ∀ (i : Fin 9) (j : Fin 3),
    shape i 1 + shape (hole i) j = shape i (j.val + 1) := by decide +kernel

private theorem unitStep : ∀ (i : Fin 9) (j : Fin 3),
    max (shape i 1) 0 + shape (unit i) j = max (shape i (j.val + 1)) (↑j.val) := by
  decide +kernel

private theorem pairStep : ∀ (i : Fin 9) (j : Fin 3),
    max (shape i 2) 0 + shape (clear (pending i)) j = max (shape i (j.val + 2)) (↑j.val) := by
  decide +kernel

private theorem shape_mod (i : Fin 9) (j a : ℕ) :
    shape i (j % 3 + a) = shape i (j + a) := by simp [shape, Nat.mod_add_mod]

private theorem shape_period (i : Fin 9) (j : ℕ) : shape i (j % 3) = shape i j := by
  simp [shape]

private theorem Attain.hole {x : List ℕ} {i : Fin 9} {z : ℤ} (h : Attain x i z) :
    Attain (x ++ [0]) (hole i) (z + shape i 1) := by
  intro j
  obtain ⟨y, hy, hres⟩ := h (j + 1)
  refine ⟨y ++ [0], hy.append (.keep _ .nil), ?_⟩
  have eq := holeStep i ⟨j % 3, by omega⟩
  dsimp only at eq
  rw [shape_mod, shape_period] at eq
  rw [add_assoc, eq]
  simpa [residue, residueAux] using hres

private theorem Attain.block {x : List ℕ} {i i' : Fin 9} {z w : ℤ} (h : Attain x i z)
    {b : ℕ} (hb : b = 1 ∨ b = 2)
    (step : ∀ j : Fin 3, w + shape i' j = max (shape i (j.val + b)) (↑j.val)) :
    Attain (x ++ [b]) i' (z + w) := by
  intro j
  have eq := step ⟨j % 3, by omega⟩
  dsimp only at eq
  rw [shape_mod, shape_period] at eq
  rw [add_assoc, eq]
  rcases le_total (shape i (j + b)) (↑(j % 3) : ℤ) with hle | hle
  · rw [max_eq_right hle]
    obtain ⟨y, hy, hres⟩ := h 0
    refine ⟨y ++ [b], hy.append (.keep _ .nil), ?_⟩
    have eq0 : shape i 0 = 0 := by simp [shape]
    rw [eq0] at hres
    rcases hb with rfl | rfl <;> simp [residue, residueAux] at hres ⊢ <;> omega
  · rw [max_eq_left hle]
    obtain ⟨y, hy, hres⟩ := h (j + b)
    have hd : Reduces [b] (List.replicate b 0) := by
      simpa using (Reduces.drop (b := b) (by omega) (by omega) .nil)
    refine ⟨y ++ List.replicate b 0, hy.append hd, ?_⟩
    rcases hb with rfl | rfl <;> simpa [residue, residueAux, List.replicate_succ] using hres

private theorem realize {p : List ℕ} {i : Fin 9} {z : ℤ} (h : Attain p i z)
    (x : List ℕ) (hx : ∀ b ∈ x, b ≤ 2) : ∃ y, Reduces (p ++ x) y ∧
      z + scan i x ≤ residue y 0 := by
  induction x generalizing p i z with
  | nil =>
    simpa [scan, shape] using h 0
  | cons b t ih =>
    obtain ⟨hb, ht⟩ := List.forall_mem_cons.mp hx
    have : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases this with rfl | rfl | rfl
    · simpa [scan, add_assoc] using ih h.hole ht
    · simpa [scan, add_assoc] using ih (h.block (.inl rfl) (unitStep i)) ht
    · simpa [scan, add_assoc] using ih (h.block (.inr rfl) (pairStep i)) ht

theorem realize_scan {x : List ℕ} (hx : ∀ b ∈ x, b ≤ 2) :
    ∃ y, Reduces x y ∧ scan 0 x ≤ residue y 0 := by
  have h : Attain [] 0 0 := by
    intro j
    refine ⟨[], .nil, ?_⟩
    have start : ∀ k : Fin 3, shape 0 k = ↑k.val := by decide +kernel
    have eq := start ⟨j % 3, by omega⟩
    dsimp only at eq
    rw [shape_period] at eq
    simp [eq, residue, residueAux]
  simpa using realize h x hx

end Survivor

end ThreeSize

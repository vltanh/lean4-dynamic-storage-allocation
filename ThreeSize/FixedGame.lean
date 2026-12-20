module

public import ThreeSize.Defs
public import ThreeSize.FixedPacking

/-!
## Fixed masks as a family of game boards

The occupancy vector expands every block into its physical positions. A listed
packing records the same choices as a word of the allocation game.
-/

@[expose] public section

namespace ThreeSize.Fixed

def bits (w : List ℕ) : List Bool :=
  w.flatMap fun k => List.replicate (max 1 k) (k != 0)

def Starts (x : List ℕ) (i k : ℕ) : Prop :=
  ∃ a, x[i]? = some a ∧ permits a k

def Listed (x : List ℕ) (i : ℕ) (w : List ℕ) : Prop :=
  ∀ (l r : List ℕ) (k : ℕ), w = l ++ [k] ++ r → 1 ≤ k →
    k ≤ 3 ∧ Starts x (i + width l) k

def boards (x : List ℕ) : Set (List ℕ) := {w | width w = x.length ∧ Listed x 0 w}

variable {x w l r : List ℕ} {y : List Bool} {i k q : ℕ}

theorem w_append (l r : List ℕ) : width (l ++ r) = width l + width r := by simp [width]

theorem w_holes (n : ℕ) : width (List.replicate n 0) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_add, w_append, ih]; rfl

theorem bits_append (l r : List ℕ) : bits (l ++ r) = bits l ++ bits r := by simp [bits]

theorem bits_holes (n : ℕ) : bits (List.replicate n 0) = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_add, bits_append, ih, List.replicate_add]; rfl

theorem bits_length (w : List ℕ) : (bits w).length = width w := by
  induction w <;> simp_all [bits, width]

theorem bits_count (w : List ℕ) : (bits w).count true = load w := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    cases k <;> simp_all [bits, load]

theorem Listed.nil : Listed x i [] := by
  intro l r k h
  simp at h

theorem Listed.cons :
    Listed x i (k :: w) ↔ (1 ≤ k → k ≤ 3 ∧ Starts x i k) ∧ Listed x (i + max 1 k) w := by
  constructor
  · intro h
    refine ⟨h [] w k rfl, ?_⟩
    intro l r b he hb
    have := h (k :: l) r b (by simp [he]) hb
    simpa [width, Nat.add_assoc] using this
  · rintro ⟨hk, h⟩ (_ | ⟨a,l⟩) r b he hb
    · simp at he
      obtain ⟨rfl, rfl⟩ := he
      exact hk hb
    · simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      simpa [width, Nat.add_assoc] using h l r b he hb

theorem Listed.append :
    Listed x i (l ++ r) ↔ Listed x i l ∧ Listed x (i + width l) r := by
  induction l generalizing i with
  | nil => simp [width, Listed.nil]
  | cons a l ih =>
    rw [List.cons_append, Listed.cons, ih, Listed.cons]
    simp [width, Nat.add_assoc, and_assoc]

theorem Listed.holes (n : ℕ) : Listed x i (List.replicate n 0) := by
  induction n generalizing i with
  | zero => exact Listed.nil
  | succ n ih => rw [List.replicate_succ, Listed.cons]; exact ⟨by simp, ih⟩

theorem Listed.hole_iff (n : ℕ) :
    Listed x 0 (l ++ List.replicate n 0 ++ r) ↔ Listed x 0 l ∧ Listed x (width l + n) r := by
  simp only [Listed.append, Listed.holes, w_append, w_holes, and_true, zero_add]

theorem Listed.block_iff (hk : 1 ≤ k) (hk' : k ≤ 3) :
    Listed x 0 (l ++ [k] ++ r) ↔
      (Listed x 0 l ∧ Starts x (width l) k) ∧ Listed x (width l + k) r := by
  have hw : width [k] = k := by simp [width, max_eq_right hk]
  simp only [Listed.append, Listed.cons, Listed.nil, w_append, hw, hk, hk', zero_add,
    and_true, true_and, true_implies]

theorem Listed.drop (h : Listed x i w) : Listed (x.drop i) 0 w := by
  intro p s b he hb
  obtain ⟨h₃, a, ha, hp⟩ := h p s b he hb
  exact ⟨h₃, a, by simpa using ha, hp⟩

theorem Packing.reserve (h : Packing 0 (x.drop q) y) (hq : q ≤ x.length) :
    Packing q x (List.replicate q true ++ y) := by
  induction q generalizing x with
  | zero => exact h
  | succ q ih =>
    cases x with
    | nil => simp at hq
    | cons a t =>
      rw [List.replicate_succ, List.cons_append]
      exact .busy (ih h (Nat.le_of_succ_le_succ hq))

theorem Listed.pack (h : Listed x 0 w) (hw : width w = x.length) : Packing 0 x (bits w) := by
  induction w generalizing x with
  | nil =>
    have : x = [] := List.length_eq_zero_iff.mp hw.symm
    subst x
    exact .nil _
  | cons k w ih =>
    obtain ⟨hk, ht⟩ := Listed.cons.mp h
    have hlen : max 1 k + width w = x.length := hw
    have hp := ih ht.drop (by simp only [List.length_drop]; omega)
    cases x with
    | nil => simp at hlen
    | cons a x =>
      cases k with
      | zero => exact .skip hp
      | succ k =>
        obtain ⟨h₃, b, hb, hy⟩ := hk (by omega)
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
        subst b
        simp only [max_eq_right (show 1 ≤ k + 1 by omega), zero_add,
          List.drop_succ_cons] at hp hlen
        change Packing 0 (a :: x) (List.replicate (max 1 (k + 1)) true ++ bits w)
        rw [max_eq_right (by omega), List.replicate_succ, List.cons_append]
        exact .fill (by omega) h₃ hy (Packing.reserve hp (by simp at hlen; omega))

theorem Packing.word (hf : Fits x) (h : Packing q x y) (hq : q ≤ x.length) :
    ∃ w, y = List.replicate q true ++ bits w ∧ q + width w = x.length ∧ Listed x q w := by
  induction h with
  | nil q =>
    have : q = 0 := by simpa using hq
    subst q
    exact ⟨[], rfl, rfl, Listed.nil⟩
  | @busy q a x y _ ih =>
    obtain ⟨w, rfl, hw, hl⟩ := ih (by rw [Fits] at hf; exact hf.2) (Nat.le_of_succ_le_succ hq)
    refine ⟨w, by rw [List.replicate_succ, List.cons_append], by simp; omega, ?_⟩
    intro p s b he hb
    obtain ⟨h₃, d, hd, hp⟩ := hl p s b he hb
    exact ⟨h₃, d, by rw [Nat.succ_add, List.getElem?_cons_succ]; exact hd, hp⟩
  | @skip a x y _ ih =>
    obtain ⟨w, rfl, hw, hl⟩ := ih (by rw [Fits] at hf; exact hf.2) (Nat.zero_le _)
    refine ⟨0 :: w, rfl, ?_, Listed.cons.mpr ⟨by simp, ?_⟩⟩
    · have h₀ : width (0 :: w) = 1 + width w := rfl
      rw [h₀, List.length_cons]
      omega
    · intro p s b he hb
      obtain ⟨h₃, d, hd, hp⟩ := hl p s b he hb
      exact ⟨h₃, d, by rw [show 0 + max 1 0 + width p = (0 + width p).succ by omega, List.getElem?_cons_succ]; exact hd, hp⟩
  | @fill a x y b h₁ h₃ hp hy ih =>
    have hlen : b - 1 ≤ x.length := by
      have := hf.first hp; omega
    obtain ⟨w, rfl, hw, hl⟩ := ih (by rw [Fits] at hf; exact hf.2) hlen
    refine ⟨b :: w, ?_, ?_, Listed.cons.mpr ⟨fun _ => ⟨h₃, a, rfl, hp⟩, ?_⟩⟩
    · simp only [bits, List.flatMap_cons, max_eq_right h₁,
        bne_iff_ne.mpr (show b ≠ 0 by omega)]
      rw [← List.cons_append, ← List.replicate_succ, Nat.sub_add_cancel h₁]; rfl
    · have h₀ : width (b :: w) = max 1 b + width w := rfl
      rw [h₀, List.length_cons]
      omega
    · intro p s k he hk
      obtain ⟨h₃', d, hd, hp'⟩ := hl p s k he hk
      refine ⟨h₃', d, ?_, hp'⟩
      rw [show 0 + max 1 b + width p = (b - 1 + width p).succ by omega,
        List.getElem?_cons_succ, hd]

theorem free_prefix (hw : k ≤ width w) (hf : true ∉ (bits w).take k) :
    ∃ r, w = List.replicate k 0 ++ r := by
  induction k generalizing w with
  | zero => exact ⟨w, rfl⟩
  | succ k ih =>
    cases w with
    | nil => simp [width] at hw
    | cons a w =>
      cases a with
      | zero =>
        have h₀ : k + 1 ≤ 1 + width w := hw
        change true ∉ (false :: bits w).take (k + 1) at hf
        obtain ⟨r, rfl⟩ := ih (by omega : k ≤ width w) (by simpa using hf)
        exact ⟨r, by rw [List.replicate_succ, List.cons_append]⟩
      | succ a =>
        exfalso
        apply hf
        change true ∈ (List.replicate (max 1 (a + 1)) true ++ bits w).take (k + 1)
        rw [max_eq_right (by omega), List.replicate_succ, List.cons_append]
        simp

theorem free_interval (hk : 1 ≤ k) (hw : i + k ≤ width w)
    (hf : true ∉ ((bits w).drop i).take k) :
    ∃ l r, w = l ++ List.replicate k 0 ++ r ∧ width l = i := by
  induction w generalizing i with
  | nil => simp [width] at hw; omega
  | cons a w ih =>
    have hsize : i + k ≤ max 1 a + width w := hw
    by_cases hi : i = 0
    · subst i
      obtain ⟨r, hr⟩ := free_prefix (by simpa using hw : k ≤ width (a :: w)) (by simpa using hf)
      exact ⟨[], r, hr, rfl⟩
    have hi' : max 1 a ≤ i := by
      by_contra hn
      have ha : a ≠ 0 := by omega
      exfalso
      apply hf
      rw [List.mem_iff_getElem?]
      refine ⟨0, ?_⟩
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero]
      simp only [bits, List.flatMap_cons, bne_iff_ne.mpr ha]
      rw [List.getElem?_append_left (by rw [List.length_replicate]; omega),
        List.getElem?_replicate, ite_eq_left (by omega)]
    change true ∉ ((List.replicate (max 1 a) (a != 0) ++ bits w).drop i).take k at hf
    rw [List.drop_append, List.length_replicate, List.drop_replicate, Nat.sub_eq_zero_of_le hi',
      List.replicate_zero, List.nil_append] at hf
    obtain ⟨l, r, rfl, hl⟩ := ih (by omega : i - max 1 a + k ≤ width w) hf
    refine ⟨a :: l, r, rfl, ?_⟩
    change max 1 a + width l = i
    omega

theorem insert_free (l r : List ℕ) (k : ℕ) :
    true ∉ ((bits (l ++ List.replicate k 0 ++ r)).drop (width l)).take k := by
  rw [bits_append, bits_append, bits_holes, List.append_assoc,
    List.drop_left' (bits_length _), List.take_left' (List.length_replicate ..)]
  simp

theorem available (hx : Fits x) (hs : Safe x k q) (hk : 1 ≤ k) (hk' : k ≤ 3)
    (hw : w ∈ boards x) (hc : load w < q) :
    ∃ z ∈ boards x, Insert k w z := by
  obtain ⟨hw, hl⟩ := hw
  have hn : ¬ Blocks x k (bits w) := by
    intro hb
    have := hs _ (hl.pack hw) hb
    rw [bits_count] at this
    omega
  unfold Blocks at hn
  push Not at hn
  obtain ⟨i, a, hi, hp, hf⟩ := hn
  obtain ⟨p, s, rfl, rfl⟩ := free_interval hk (by rw [hw]; exact hx.bound hi hp) hf
  refine ⟨p ++ [k] ++ s, ⟨?_, ?_⟩, p, s, rfl, rfl⟩
  · have hwk : width [k] = k := by simp [width, max_eq_right hk]
    simpa only [w_append, w_holes, hwk] using hw
  · obtain ⟨hl, hr⟩ := (Listed.hole_iff k).mp hl
    exact (Listed.block_iff hk hk').mpr ⟨⟨hl, a, hi, hp⟩, hr⟩

theorem mandatory (hx : Fits x)
    (he : ∀ {w}, w ∈ boards x → load w < q → ∃ z ∈ boards x, Insert k w z)
    (hk : 1 ≤ k) (hk' : k ≤ 3) : Safe x k q := by
  intro y hy hb
  obtain ⟨w, hw, hlen, hl⟩ := hy.word hx (Nat.zero_le _)
  simp only [List.replicate_zero, List.nil_append] at hw
  subst y
  rw [bits_count]
  by_contra hn
  obtain ⟨z, ⟨_, hz⟩, p, s, rfl, rfl⟩ := he ⟨by simpa using hlen, hl⟩ (by omega)
  obtain ⟨⟨_, a, ha, hp⟩, _⟩ := (Listed.block_iff hk hk').mp hz
  exact insert_free p s k (hb _ _ ha hp)

theorem game_iff {a b c : ℕ} (hx : Fits x) :
    ThreeSize.Safe x.length a b c (boards x) ↔ Safe x 1 a ∧ Safe x 2 b ∧ Safe x 3 c := by
  constructor
  · intro h
    let h₁ : 1 ≤ 1 := by decide
    let h₂ : 1 ≤ 2 := by decide
    let h₃ : 1 ≤ 3 := by decide
    exact ⟨mandatory hx (h.place h₁ h₃) h₁ h₃,
      mandatory hx (h.place h₂ (by decide)) h₂ (by decide),
      mandatory hx (h.place h₃ (by decide)) h₃ (by decide)⟩
  · rintro ⟨ha, hb, hc⟩
    refine ⟨⟨w_holes _, Listed.holes _⟩, fun h => h.1, ?_, ?_⟩
    · rintro k w z hk hk' ⟨hw, hl⟩ ⟨p, s, rfl, rfl⟩
      obtain ⟨⟨hl, _⟩, hr⟩ := (Listed.block_iff hk hk').mp hl
      refine ⟨?_, (Listed.hole_iff k).mpr ⟨hl, hr⟩⟩
      have hwk : width [k] = k := by simp [width, max_eq_right hk]
      simpa only [w_append, w_holes, hwk] using hw
    · intro k w hk hk' hw hcst
      have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl
      · exact available hx ha hk hk' hw hcst
      · exact available hx hb hk hk' hw hcst
      · exact available hx hc hk hk' hw hcst

theorem feasible {a b c : ℕ} (hx : Fits x) (ha : Safe x 1 a) (hb : Safe x 2 b)
    (hc : Safe x 3 c) : Feasible x.length a b c :=
  ⟨boards x, (game_iff hx).mpr ⟨ha, hb, hc⟩⟩

end ThreeSize.Fixed

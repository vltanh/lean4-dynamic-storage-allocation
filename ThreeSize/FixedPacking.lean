module

public import ThreeSize.FixedDefs

/-! ## Cutting an arena between independent lists -/

public section

namespace ThreeSize.Fixed

theorem Fits.append {x y : List ℕ} (hx : Fits x) (hy : Fits y) : Fits (x ++ y) := by
  induction x with
  | nil => exact hy
  | cons a x ih =>
    rw [Fits] at hx
    rw [List.cons_append, Fits, List.length_append]
    exact ⟨Nat.lt_of_lt_of_le hx.1 (Nat.pow_le_pow_right (by decide) (by omega)), ih hx.2⟩

theorem Fits.first {x : List ℕ} {a k : ℕ} (hx : Fits (a :: x)) (h : permits a k) :
    k ≤ x.length + 1 := by
  rw [Fits] at hx
  by_contra hn
  have ha : a < 2 ^ (k - 1) :=
    Nat.lt_of_lt_of_le hx.1 (Nat.pow_le_pow_right (by decide) (by omega))
  unfold permits at h
  rw [Nat.testBit_lt_two_pow ha] at h
  contradiction

theorem Fits.bound {x : List ℕ} {a k i : ℕ} (hx : Fits x)
    (he : x[i]? = some a) (h : permits a k) : i + k ≤ x.length := by
  induction x generalizing i with
  | nil => simp at he
  | cons b x ih =>
    cases i with
    | zero =>
      simp at he
      subst b
      simpa using hx.first h
    | succ i =>
      rw [Fits] at hx
      have := ih hx.2 (by simpa using he)
      simp only [List.length_cons]
      omega

theorem Packing.length {x : List ℕ} {y : List Bool} {q : ℕ}
    (h : Packing q x y) : y.length = x.length := by
  induction h <;> simp_all

theorem Packing.split {x y : List ℕ} {w : List Bool} {q : ℕ}
    (hx : Fits x) (hq : q ≤ x.length) (h : Packing q (x ++ y) w) :
    ∃ u v, w = u ++ v ∧ Packing q x u ∧ Packing 0 y v := by
  induction x generalizing w q with
  | nil =>
    have : q = 0 := by simpa using hq
    subst q
    exact ⟨[], w, rfl, .nil 0, h⟩
  | cons a x ih =>
    have ht : Fits x := (Fits.eq_2 .. ▸ hx : _ ∧ Fits x).2
    cases h with
    | busy h =>
      obtain ⟨u, v, rfl, h₁, h₂⟩ := ih ht (Nat.le_of_succ_le_succ hq) h
      exact ⟨true :: u, v, rfl, .busy h₁, h₂⟩
    | skip h =>
      obtain ⟨u, v, rfl, h₁, h₂⟩ := ih ht (Nat.zero_le _) h
      exact ⟨false :: u, v, rfl, .skip h₁, h₂⟩
    | fill h₀ h₃ hp h =>
      have := hx.first hp
      obtain ⟨u, v, rfl, h₁, h₂⟩ := ih ht (by omega) h
      exact ⟨true :: u, v, rfl, .fill h₀ h₃ hp h₁, h₂⟩

theorem Blocks.cons_iff {x : List ℕ} {y : List Bool} {a k : ℕ} {b : Bool} :
    Blocks (a :: x) k (b :: y) ↔
      (permits a k → true ∈ (b :: y).take k) ∧ Blocks x k y := by
  constructor
  · intro h
    exact ⟨h 0 a rfl, fun i c hc => h (i + 1) c hc⟩
  · rintro ⟨h, ht⟩ (_ | i) c hc
    · simp at hc
      subst c
      exact h
    · exact ht i c hc

/-- A valid left mask has no targets or blocks crossing the cut. -/
theorem Safe.append {x y : List ℕ} {k a b : ℕ} (hx : Fits x) (ha : Safe x k a)
    (hb : Safe y k b) : Safe (x ++ y) k (a + b) := by
  intro w hw h
  obtain ⟨u, v, rfl, hu, hv⟩ := Packing.split hx (Nat.zero_le _) hw
  rw [List.count_append]
  apply Nat.add_le_add (ha u hu ?_) (hb v hv ?_)
  · intro i c hc hp
    have hi := (List.getElem?_eq_some_iff.mp hc).choose
    have hs := hx.bound hc hp
    have hl := hu.length
    have := h i c (by rw [List.getElem?_append_left hi, hc]) hp
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp only [List.length_drop]; omega)] at this
    exact this
  · intro i c hc hp
    have h' := h (x.length + i) c (by rw [List.getElem?_append_right (by omega)]; simpa) hp
    rw [← hu.length] at h'
    simpa using h'

end ThreeSize.Fixed

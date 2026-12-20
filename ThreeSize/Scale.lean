module

public import ThreeSize.ScaleDefs
public import ThreeSize.Composition

/-!
# Combining sets of request sizes

A dilation replaces a hole by a run of holes and keeps a live block
indivisible. Thus every release on the expanded board has an original
release inducing it. Separate arenas can serve a union of alphabets.
-/

@[expose] public section

namespace ThreeSize

variable {S T : Set ℕ} {n n' M k d : ℕ} {x y : List ℕ}

theorem Handles.empty (M : ℕ) : Handles ∅ 0 M := by
  refine ⟨{[]}, rfl, ?_, ?_, ?_⟩
  · rintro _ (rfl : _ = [])
    rfl
  · rintro k x y _ (rfl : y = []) ⟨l, r, _, he⟩
    simp at he
  · intro k _ _ hk
    exact hk.elim

/-- Route each legal arrival to a component whose local budget admits it. -/
theorem Handles.combine {U : Set ℕ} {L m : ℕ}
    (h : Handles S n M) (g : Handles T n' L)
    (route : ∀ k ∈ U, ∀ a b : ℕ, a+b+k ≤ m →
      (k ∈ S ∧ a+k ≤ M) ∨ (k ∈ T ∧ b+k ≤ L)) :
    Handles U (n + n') m := by
  obtain ⟨F, ef, wf, rf, pf⟩ := h
  obtain ⟨G, eg, wg, rg, pg⟩ := g
  refine ⟨product F G, ?_, ?_, ?_, ?_⟩
  · exact ⟨_, ef, _, eg, List.replicate_add _ _ _⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [show width (x ++ y) = width x + width y by simp [width], wf x hx, wg y hy]
  · rintro k t _ lo ⟨x, hx, y, hy, rfl⟩ hi
    rcases hi.cut with ⟨z, rfl, hz⟩ | ⟨z, rfl, hz⟩
    · exact ⟨_, rf lo hx hz, y, hy, rfl⟩
    · exact ⟨x, hx, _, rg lo hy hz, rfl⟩
  · rintro k _ lo hk ⟨x, hx, y, hy, rfl⟩ hl
    rw [show load (x ++ y) = load x + load y by simp [load]] at hl
    rcases route k hk _ _ hl with ⟨hs, hl⟩ | ⟨ht, hl⟩
    · obtain ⟨z, hz, hi⟩ := pf lo hs hx hl
      exact ⟨_, ⟨z, hz, y, hy, rfl⟩, hi.left y⟩
    · obtain ⟨z, hz, hi⟩ := pg lo ht hy hl
      exact ⟨_, ⟨x, hx, z, hz, rfl⟩, hi.right x⟩

/-- A conservative choice routes each legal size to a dedicated subarena. -/
theorem Handles.union (h : Handles S n M) (g : Handles T n' M) :
    Handles (S ∪ T) (n + n') M := by
  apply h.combine g
  rintro k (hs | ht) a b hl
  · exact Or.inl ⟨hs, by omega⟩
  · exact Or.inr ⟨ht, by omega⟩

namespace Scale

def symbol (d b : ℕ) : List ℕ := if b = 0 then List.replicate d 0 else [d * b]

def expand (d : ℕ) (x : List ℕ) : List ℕ := x.flatMap (symbol d)

@[simp] theorem expand_cons (b d : ℕ) (x : List ℕ) :
    expand d (b :: x) = symbol d b ++ expand d x := by simp [expand]

@[simp] theorem expand_append (d : ℕ) (x y : List ℕ) :
    expand d (x ++ y) = expand d x ++ expand d y := by simp [expand]

@[simp] theorem holes (d n : ℕ) :
    expand d (List.replicate n 0) = List.replicate (d * n) 0 := by
  induction n with
  | zero => simp [expand]
  | succ n ih =>
    rw [List.replicate_succ, expand_cons, ih, Nat.mul_succ, Nat.add_comm (d * n) d,
      List.replicate_add]
    simp [symbol]

@[simp] theorem load_expand (d : ℕ) (x : List ℕ) : load (expand d x) = d * load x := by
  induction x with
  | nil => simp [load, expand]
  | cons b t ih =>
    rw [expand_cons]
    by_cases hb : b = 0 <;> simp [symbol, hb, load, Nat.mul_add] at ih ⊢ <;> omega

theorem width_expand (hd : 0 < d) (x : List ℕ) : width (expand d x) = d * width x := by
  induction x with
  | nil => simp [width, expand]
  | cons b t ih =>
    rw [expand_cons, show width (symbol d b ++ expand d t) =
      width (symbol d b) + width (expand d t) by simp [width], ih]
    by_cases hb : b = 0
    · simp [symbol, hb, width, Nat.mul_add]
    · have hp := Nat.pos_of_ne_zero hb
      simp [symbol, hb, width, Nat.mul_add, max_eq_right (show 1 ≤ b from hp),
        max_eq_right (show 1 ≤ d * b from Nat.mul_pos hd hp)]

theorem place (lo : 0 < k) (hi : Insert k x y) (d : ℕ) :
    Insert (d * k) (expand d x) (expand d y) := by
  obtain ⟨l, r, rfl, rfl⟩ := hi
  exact ⟨expand d l, expand d r, by simp, by simp [symbol, lo.ne', expand]⟩

theorem release (lo : 0 < k) (hi : Insert k x (expand d y)) :
    ∃ i z, 0 < i ∧ Insert i z y ∧ x = expand d z := by
  induction y generalizing x with
  | nil =>
    obtain ⟨l, r, _, he⟩ := hi
    simp [expand] at he
  | cons b t ih =>
    rw [expand_cons] at hi
    rcases hi.cut with ⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩
    · obtain ⟨l, r, rfl, he⟩ := hu
      by_cases hb : b = 0
      · have hk : k ∈ symbol d b := by simp [he]
        simp [symbol, hb, List.mem_replicate, lo.ne'] at hk
      simp [symbol, hb] at he
      cases l with
      | nil =>
        simp at he
        obtain ⟨he, rfl⟩ := he
        refine ⟨b, List.replicate b 0 ++ t, Nat.pos_of_ne_zero hb,
          ⟨[], t, by simp, by simp⟩, ?_⟩
        simp [he]
      | cons a l => simp at he
    · obtain ⟨i, z, ipos, hstep, rfl⟩ := ih hu
      exact ⟨i, b :: z, ipos, hstep.right [b], (expand_cons _ _ _).symm⟩

end Scale

/-- Dilation works with a partially occupied final group in the budget.
The original allocator only needs to handle the integer quotient. -/
theorem Handles.scale (h : Handles S n (M / d)) (hd : 0 < d) :
    Handles ((d * ·) '' S) (d * n) M := by
  obtain ⟨F, ef, wf, rf, pf⟩ := h
  refine ⟨Scale.expand d '' F, ⟨_, ef, Scale.holes d n⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [Scale.width_expand hd, wf _ hx]
  · rintro k x _ lo ⟨y, hy, rfl⟩ hs
    obtain ⟨i, z, hi, hstep, rfl⟩ := Scale.release lo hs
    exact ⟨z, rf hi hy hstep, rfl⟩
  · rintro k _ lo ⟨i, hi, rfl⟩ ⟨x, hx, rfl⟩ hl
    have hp : 0 < i := Nat.pos_of_ne_zero fun he => by simp [he] at lo
    rw [Scale.load_expand, ← Nat.mul_add, Nat.mul_comm] at hl
    obtain ⟨y, hy, hs⟩ := pf hp hi hx ((Nat.le_div_iff_mul_le hd).mpr hl)
    exact ⟨_, ⟨y, hy, rfl⟩, Scale.place hp hs d⟩

theorem Serves.handles (h : Serves n M) : Handles {1, 2, 3} n M := by
  obtain ⟨F, hf⟩ := h
  refine ⟨{x | x ∈ F ∧ ∀ b ∈ x, b ≤ 3}, ⟨hf.empty, ?_⟩, fun _ hx => hf.size hx.1, ?_, ?_⟩
  · intro b hb
    rw [(List.mem_replicate.mp hb).2]
    decide
  · rintro k x y lo ⟨hy, hb⟩ ⟨l, r, rfl, rfl⟩
    have hk := hb k (by simp)
    refine ⟨hf.release lo hk hy ⟨l, r, rfl, rfl⟩, ?_⟩
    intro b hmem
    simp only [List.mem_append, List.mem_replicate] at hmem
    rcases hmem with (hl | ⟨_, rfl⟩) | hr
    · exact hb b (by simp [hl])
    · decide
    · exact hb b (by simp [hr])
  · rintro k x lo hk ⟨hx, hb⟩ hl
    change k = 1 ∨ k = 2 ∨ k = 3 at hk
    have hi : k ≤ 3 := by omega
    obtain ⟨y, hy, hs⟩ := hf.place lo hi hx (by unfold threshold; split_ifs <;> omega)
    refine ⟨y, ⟨hy, ?_⟩, hs⟩
    obtain ⟨l, r, rfl, rfl⟩ := hs
    intro b hmem
    simp only [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with (hl | rfl) | hr
    · exact hb b (by simp [hl])
    · exact hi
    · exact hb b (by simp [hr])

theorem Serves.scale (h : Serves n (M / d)) (hd : 0 < d) :
    Handles {d, 2 * d, 3 * d} (d * n) M := by
  have he : ((d * ·) '' ({1, 2, 3} : Set ℕ)) = {d, 2 * d, 3 * d} := by
    ext k
    change (∃ i, (i = 1 ∨ i = 2 ∨ i = 3) ∧ d * i = k) ↔ k = d ∨ k = 2 * d ∨ k = 3 * d
    constructor
    · rintro ⟨i, (rfl | rfl | rfl), rfl⟩ <;> simp [Nat.mul_comm]
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, by simp⟩
      · exact ⟨2, by simp [Nat.mul_comm]⟩
      · exact ⟨3, by simp [Nat.mul_comm]⟩
  rw [← he]
  exact h.handles.scale hd

end ThreeSize

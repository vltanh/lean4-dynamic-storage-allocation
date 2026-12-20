module

public import ThreeSize.FixedExceptionDefs
public import ThreeSize.FixedGame
public import ThreeSize.FixedInequality

/-!
## The cost of exceptions

List the offered starts outside the exception sets. A blocking packing for this
list can be extended by equal-size requests only at distinct exceptional starts.
-/

public section

namespace ThreeSize.Fixed

/-- Encode an arbitrary set of permitted sizes as an octal digit. -/
theorem digit (A : ℕ → Prop) (n : ℕ) (h : ∀ k, A k → k ≤ n + 1) :
    ∃ a, a < 2 ^ min 3 (n + 1) ∧ ∀ k, 1 ≤ k → k ≤ 3 → (permits a k ↔ A k) := by
  classical
  let a := (decide (A 1)).toNat + 2*(decide (A 2)).toNat + 4*(decide (A 3)).toNat
  have bits : ∀ b c d : Bool,
      let v := b.toNat + 2*c.toNat + 4*d.toNat
      permits v 1 = b ∧ permits v 2 = c ∧ permits v 3 = d := by decide
  refine ⟨a, ?_, ?_⟩
  · have h₁ := Bool.toNat_le (decide (A 1))
    have h₂ := Bool.toNat_le (decide (A 2))
    have h₃ := Bool.toNat_le (decide (A 3))
    dsimp only [a]
    by_cases h2 : 2 ≤ n
    · rw [min_eq_left (by omega)]
      omega
    have h3 : ¬ A 3 := fun hh => by have := h 3 hh; omega
    simp only [h3, decide_false, Bool.toNat_false]
    by_cases h1 : 1 ≤ n
    · rw [show min 3 (n + 1) = 2 by omega]
      omega
    have h2' : ¬ A 2 := fun hh => by have := h 2 hh; omega
    simp only [h2', decide_false, Bool.toNat_false]
    rw [show min 3 (n + 1) = 1 by omega]
    omega
  · intro k hk hk'
    obtain ⟨h₁, h₂, h₃⟩ := bits (decide (A 1)) (decide (A 2)) (decide (A 3))
    have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl <;> simp [a, h₁, h₂, h₃]

/-- Each predicate on starts that fits the arena has a mask with precisely
those starts among lengths one through three. -/
theorem encode (n : ℕ) (A : ℕ → ℕ → Prop) (h : ∀ i k, A i k → i + k ≤ n) :
    ∃ x, x.length = n ∧ Fits x ∧ ∀ i k, 1 ≤ k → k ≤ 3 → (Starts x i k ↔ A i k) := by
  induction n generalizing A with
  | zero =>
    refine ⟨[], rfl, trivial, ?_⟩
    intro i k hk _
    have : ¬ A i k := fun ha => by have := h _ _ ha; omega
    simp [Starts, this]
  | succ n ih =>
    obtain ⟨x, hx, hf, he⟩ := ih (fun i => A (i + 1)) (by
      intro i k ha
      have := h _ _ ha
      omega)
    obtain ⟨a, ha, hp⟩ := digit (A 0) n (by intro k hh; simpa using h 0 k hh)
    refine ⟨a :: x, by simp [hx], by rw [Fits, hx]; exact ⟨ha, hf⟩, ?_⟩
    rintro (_ | i) k hk hk'
    · simpa [Starts] using hp k hk hk'
    · simpa [Starts] using he i k hk hk'

variable {n m a b c i k : ℕ} {x l r w : List ℕ}
  {F : Set (List ℕ)} {E : ℕ → Finset ℕ}

theorem offered_fits (hF : ThreeSize.Safe n a b c F) (h : Offered F i k) : i + k ≤ n := by
  obtain ⟨l, r, rfl, hl⟩ := h
  have hw := hF.size hl
  rw [w_append, w_append] at hw
  have hk : width [k] = max 1 k := by simp [width]
  omega

theorem bits_changed (hk : 1 ≤ k) (l r : List ℕ) (i : ℕ) :
    (bits (l ++ [k] ++ r))[i]? = (bits (l ++ List.replicate k 0 ++ r))[i]? ∨
    (bits (l ++ [k] ++ r))[i]? = some true ∧
      (bits (l ++ List.replicate k 0 ++ r))[i]? = some false := by
  have hk' : bits [k] = List.replicate k true := by
    simp [bits, max_eq_right hk, show k ≠ 0 by omega]
  simp only [bits_append, bits_holes, hk', List.append_assoc]
  by_cases hi : i < (bits l).length
  · left
    rw [List.getElem?_append_left hi, List.getElem?_append_left hi]
  simp only [List.getElem?_append_right (l₁ := bits l) (show (bits l).length ≤ i by omega)]
  by_cases hi' : i - (bits l).length < k
  · right
    simp only [List.getElem?_append_left (l₁ := List.replicate k true) (by simpa using hi'),
      List.getElem?_append_left (l₁ := List.replicate k false) (by simpa using hi'),
      List.getElem?_replicate, hi', ite_true, and_self]
  · left
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
    simp

theorem Blocks.insert (h : Blocks x k (bits (l ++ List.replicate k 0 ++ r))) (hk : 1 ≤ k) :
    Blocks x k (bits (l ++ [k] ++ r)) := by
  intro i a hi hp
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (h i a hi hp)
  rw [List.getElem?_take] at hj
  split at hj
  next hlt =>
    rw [List.getElem?_drop] at hj
    rw [List.mem_iff_getElem?]
    refine ⟨j, ?_⟩
    rw [List.getElem?_take_of_lt hlt, List.getElem?_drop]
    rcases bits_changed hk l r (i + j) with he | ⟨he, _⟩
    · exact he.trans hj
    · exact he
  next => contradiction

theorem bits_head (hk : 1 ≤ k) (l r : List ℕ) :
    (bits (l ++ [k] ++ r))[width l]? = some true ∧
      (bits (l ++ List.replicate k 0 ++ r))[width l]? = some false := by
  have hk' : bits [k] = List.replicate k true := by
    simp [bits, max_eq_right hk, show k ≠ 0 by omega]
  simp only [bits_append, bits_holes, hk', List.append_assoc]
  rw [← bits_length, List.getElem?_append_right (l₁ := bits l) (by omega),
    List.getElem?_append_right (l₁ := bits l) (by omega), Nat.sub_self]
  cases k with
  | zero => omega
  | succ k => simp [List.replicate_succ]

theorem fill_bound (hF : ThreeSize.Safe n a b c F) (hk : 1 ≤ k) (hk' : k ≤ 3)
    (he : ∀ i, Offered F i k → i ∉ E k → Starts x i k)
    (hw : w ∈ F) (hb : Blocks x k (bits w)) :
    threshold a b c k ≤ load w + k * (E k).card := by
  suffices ∀ (t : ℕ) (e : Finset ℕ), e.card = t →
      (∀ i, i ∈ E k → (bits w)[i]? = some false → i ∈ e) →
      threshold a b c k ≤ load w + k * t by
    exact this _ (E k) rfl (fun _ hi _ => hi)
  intro t
  induction t using Nat.strongRecOn generalizing w with
  | ind t ih =>
    intro e ht hfree
    by_cases hfull : threshold a b c k ≤ load w
    · omega
    obtain ⟨z, hz, p, s, rfl, rfl⟩ := hF.place hk hk' hw (by omega)
    have hused : width p ∈ E k := by
      by_contra hn
      obtain ⟨d, hd, hp⟩ := he _ ⟨p, s, rfl, hz⟩ hn
      exact insert_free p s k (hb _ _ hd hp)
    have hmem := hfree _ hused (bits_head hk p s).2
    have he' := Finset.card_erase_add_one hmem
    have hcost := ih _ (by omega : (e.erase (width p)).card < t) hz
      (hb.insert hk) _ rfl (by
        intro i hi hfalse
        apply Finset.mem_erase.mpr
        constructor
        · rintro rfl
          rw [(bits_head hk p s).1] at hfalse
          contradiction
        · apply hfree i hi
          rcases bits_changed hk p s i with hh | ⟨hh, _⟩
          · exact hh.symm.trans hfalse
          · rw [hh] at hfalse
            contradiction)
    rw [← ht, ← he', Nat.mul_succ]
    simp only [load, List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil] at hcost ⊢
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcost

theorem safe_without_exceptions (hF : ThreeSize.Safe n a b c F) (hE : Exceptions n m F E)
    (hb : threshold a b c k ≤ m) (hk : 1 ≤ k) (hk' : k ≤ 3)
    (hx : x.length = n) (hf : Fits x)
    (he : ∀ i j, 1 ≤ j → j ≤ 3 → (Starts x i j ↔ Offered F i j ∧ i ∉ E j)) :
    Safe x k (threshold a b c k - k * (E k).card) := by
  intro y hy ht
  obtain ⟨w, rfl, hlen, hl⟩ := hy.word hf (Nat.zero_le _)
  simp only [List.replicate_zero, List.nil_append] at ht ⊢
  rw [bits_count]
  by_cases hlarge : m ≤ load w
  · omega
  have hw : w ∈ F := by
    apply hE w (by omega) (by omega)
    intro p s j hw hj
    obtain ⟨hj', hp⟩ := hl p s j hw hj
    rw [Nat.zero_add] at hp
    exact (he _ _ hj hj').mp hp
  have := fill_bound (E := E) hF hk hk'
    (fun i ho hn => (he i k hk hk').mpr ⟨ho, hn⟩) hw ht
  omega

/-- A profile version of the exception bound. Only boards below a required
insertion threshold need to be covered by the hypothesis on exceptions. -/
theorem exceptions_profile (hF : ThreeSize.Safe n a b c F) (hE : Exceptions n m F E)
    (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m) :
    3*a + 2*b + 6*c ≤ 6*n + 3*(E 1).card + 4*(E 2).card + 18*(E 3).card := by
  obtain ⟨x, hx, hf, he⟩ := encode n (fun i j => Offered F i j ∧ i ∉ E j)
    (fun _ _ h => offered_fits hF h.1)
  have h₁ := safe_without_exceptions (k := 1) hF hE ha (by decide) (by decide) hx hf he
  have h₂ := safe_without_exceptions (k := 2) hF hE hb (by decide) (by decide) hx hf he
  have h₃ := safe_without_exceptions (k := 3) hF hE hc (by decide) (by decide) hx hf he
  have h := weighted hf h₁ h₂ h₃
  simp [threshold] at h
  omega

/-- **Exceptions** (`thm:exceptions`). Count exceptional starts separately
for each allowed length. -/
theorem exceptions (hF : ThreeSize.Safe n m (m - 1) (m - 2) F) (hE : Exceptions n m F E) :
    11*m ≤ 6*n + 3*(E 1).card + 4*(E 2).card + 18*(E 3).card + 14 := by
  have := exceptions_profile hF hE (by omega) (by omega) (by omega)
  omega

end ThreeSize.Fixed

module

public import ThreeSize.Defs

/-! ## Independent arenas -/

public section

namespace ThreeSize

variable {n a b c m u v w k : ℕ} {x y z : List ℕ}

/-- A released block is wholly inside one of the original words. -/
theorem Insert.cut (h : Insert k z (x ++ y)) :
    (∃ t, z = t ++ y ∧ Insert k t x) ∨ (∃ t, z = x ++ t ∧ Insert k t y) := by
  obtain ⟨l, r, rfl, he⟩ := h
  rw [List.append_assoc, List.singleton_append] at he
  rcases List.append_eq_append_iff.mp he with ⟨p, hl, hy⟩ | ⟨p, hx, hr⟩
  · subst l y
    exact Or.inr ⟨p ++ List.replicate k 0 ++ r, by simp, p, r, rfl, by simp⟩
  · cases p with
    | nil =>
      simp only [List.append_nil, List.nil_append] at hx hr
      subst x y
      exact Or.inr ⟨List.replicate k 0 ++ r, by simp, [], r, by simp, by simp⟩
    | cons head tail =>
      simp only [List.cons_append, List.cons.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      subst x
      exact Or.inl ⟨l ++ List.replicate k 0 ++ tail, by simp, l, tail, rfl, by simp⟩

theorem Insert.left (h : Insert k x y) (t : List ℕ) : Insert k (x ++ t) (y ++ t) := by
  obtain ⟨l, r, rfl, rfl⟩ := h
  exact ⟨l, r ++ t, by simp, by simp⟩

theorem Insert.right (h : Insert k x y) (t : List ℕ) : Insert k (t ++ x) (t ++ y) := by
  obtain ⟨l, r, rfl, rfl⟩ := h
  exact ⟨t ++ l, r, by simp, by simp⟩

/-- Adjacent board families, with every choice of a word from each side. -/
@[expose] def product (F G : Set (List ℕ)) : Set (List ℕ) :=
  {t | ∃ x ∈ F, ∃ y ∈ G, t = x ++ y}

theorem Safe.product {F G : Set (List ℕ)} (hf : Safe n a b c F) (hg : Safe m u v w G) :
    Safe (n + m) (a + u) (b + v) (c + w) (ThreeSize.product F G) := by
  constructor
  · exact ⟨_, hf.empty, _, hg.empty, List.replicate_add _ _ _⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact (show width (x ++ y) = width x + width y by simp [width]).trans
      (congrArg₂ (· + ·) (hf.size hx) (hg.size hy))
  · rintro k t _ lo hi ⟨x, hx, y, hy, rfl⟩ h
    rcases h.cut with ⟨z, rfl, hz⟩ | ⟨z, rfl, hz⟩
    · exact ⟨_, hf.release lo hi hx hz, y, hy, rfl⟩
    · exact ⟨x, hx, _, hg.release lo hi hy hz, rfl⟩
  · rintro k _ lo hi ⟨x, hx, y, hy, rfl⟩ h
    have he : threshold (a+u) (b+v) (c+w) k = threshold a b c k + threshold u v w k := by
      unfold threshold
      split_ifs <;> rfl
    rw [he, show load (x ++ y) = load x + load y by simp [load]] at h
    by_cases ht : load x < threshold a b c k
    · obtain ⟨z, hz, hi⟩ := hf.place lo hi hx ht
      exact ⟨_, ⟨z, hz, y, hy, rfl⟩, hi.left y⟩
    obtain ⟨z, hz, hi⟩ := hg.place lo hi hy (by omega)
    exact ⟨_, ⟨x, hx, z, hz, rfl⟩, hi.right x⟩

theorem Feasible.add (h : Feasible n a b c) (g : Feasible m u v w) :
    Feasible (n + m) (a + u) (b + v) (c + w) := by
  obtain ⟨F, hf⟩ := h
  obtain ⟨G, hg⟩ := g
  exact ⟨_, hf.product hg⟩

theorem Feasible.zero : Feasible 0 0 0 0 := by
  refine ⟨{[]}, rfl, ?_, ?_, ?_⟩
  · rintro w (rfl : w = [])
    rfl
  · rintro k x y _ _ (rfl : y = []) ⟨l, r, _, h⟩
    simp at h
  · intros k x _ _ _ h
    simp [threshold] at h

theorem Safe.weaken {F : Set (List ℕ)} (hf : Safe n a b c F) (ha : u ≤ a)
    (hb : v ≤ b) (hc : w ≤ c) : Safe n u v w F := by
  refine ⟨hf.empty, hf.size, hf.release, ?_⟩
  intro k x lo hi hx hl
  apply hf.place lo hi hx
  unfold threshold at *
  split_ifs at * <;> omega

theorem Feasible.mono (h : Feasible n a b c) (ha : u ≤ a) (hb : v ≤ b) (hc : w ≤ c) :
    Feasible n u v w := by
  obtain ⟨F, hf⟩ := h
  exact ⟨F, hf.weaken ha hb hc⟩

theorem Feasible.copies (h : Feasible n a b c) (q : ℕ) :
    Feasible (n*q) (a*q) (b*q) (c*q) := by
  induction q with
  | zero => simpa using Feasible.zero
  | succ q ih => simpa only [Nat.mul_succ] using ih.add h

end ThreeSize

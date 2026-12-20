module

public import ThreeSize.Lower

@[expose] public section

namespace ThreeSize

private theorem eraseUnit {x y : List ℕ} {k : ℕ} (hk : k ≤ 1) (h : Reduces x y) :
    Reduces (k :: x) (0 :: y) := by
  rcases show k = 0 ∨ k = 1 by omega with rfl | rfl
  · exact .keep 0 h
  · exact .drop (b := 1) (by decide) (by decide) h

/-- In width five the middle unit meets every triple. If it is absent
after four unit arrivals, the second and fourth units meet every pair. -/
theorem four : ¬ Feasible 5 4 3 2 := by
  rintro ⟨F, h⟩
  obtain ⟨u, hu, hb, ha⟩ := h.units
  have hn : u.length = 5 := by
    have hw : width u = u.length := by
      clear hu ha
      induction u with
      | nil => rfl
      | cons k u ih =>
        obtain ⟨hk, ht⟩ := List.forall_mem_cons.mp hb
        specialize ih ht
        simp [width, max_eq_left hk] at ih ⊢
        omega
    exact hw.symm.trans (h.size hu)
  obtain ⟨a, _, rfl, h1⟩ := List.length_eq_succ_iff.mp hn
  obtain ⟨b, _, rfl, h2⟩ := List.length_eq_succ_iff.mp h1
  obtain ⟨c, _, rfl, h3⟩ := List.length_eq_succ_iff.mp h2
  obtain ⟨d, _, rfl, h4⟩ := List.length_eq_succ_iff.mp h3
  obtain ⟨e, t, rfl, h5⟩ := List.length_eq_succ_iff.mp h4
  have : t = [] := List.length_eq_zero_iff.mp h5
  subst t
  simp at hb
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hb
  by_cases he : c = 1
  · subst c
    have hs : [0,0,1,0,0] ∈ F := h.reduce
      (eraseUnit h₁ (eraseUnit h₂ (.keep 1 (eraseUnit h₄ (eraseUnit h₅ .nil))))) hu
    have ht := h.triples hs
    exact (by decide : ¬ ((2 : ℕ) : ℤ) + residue [0,0,1,0,0] 0 ≤ (5 : ℕ)) ht
  · simp [load] at ha
    have hl : b = 1 := by omega
    have hr : d = 1 := by omega
    subst b d
    have hs : [0,1,0,1,0] ∈ F := h.reduce
      (eraseUnit h₁ (.keep 1 (eraseUnit h₃ (.keep 1 (eraseUnit h₅ .nil))))) hu
    obtain ⟨_, _, p, q, hp, _⟩ := h.place (k := 2) (by decide) (by decide) hs (by decide)
    have hl := congrArg List.length hp
    rcases p with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, p⟩⟩⟩⟩ <;>
      simp [List.replicate_succ] at hp hl
    omega

end ThreeSize

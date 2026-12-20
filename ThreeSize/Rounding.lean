module

public import ThreeSize.RoundingData

/-! ## Obstructions for the fixed part of a mixed arena -/

public section

namespace ThreeSize.Fixed.Rounding

set_option maxRecDepth 4096 in
private theorem reachable {x : List ℕ} (hx : Fits x) (hu : units x ≤ 5) :
    ∃ (i : ℕ) (u v : ℤ), i < data.length ∧ (get data i).depth = min 2 x.length ∧
      Above x 2 u (get data i).pairs ∧ Above x 3 v (get data i).triples ∧
      3*(units x : ℤ) + 2*u + 6*v + (get data i).slack ≤ 6*x.length ∧
      ((get data i).marks ≠ 6 → (get data i).marks = units x ∧
        (get data i).cost = u ∧ (get data i).residue = x.length % 3) := by
  induction x with
  | nil =>
    exact ⟨0, 0, 0, Nat.zero_lt_succ _, rfl, Above.empty _, Above.empty _, by decide,
      fun _ => ⟨rfl, rfl, rfl⟩⟩
  | cons a x ih =>
    rw [Fits] at hx
    rw [units_cons] at hu
    obtain ⟨i, u, v, hi, hl, hp, ht, hc, hinfo⟩ := ih hx.2 (by omega)
    have ha : a < 2 ^ ((get data i).depth + 1) := by
      rw [show (get data i).depth + 1 = min 3 (x.length + 1) by omega]
      exact hx.1
    have h := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
    have hs := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h).2 a (List.mem_range.mpr ha)
    unfold nextOK at hs
    obtain ⟨j, s, t, he⟩ := (show ∃ j s t, edge (get data i) a = (j, s, t) from ⟨_, _, _, rfl⟩)
    rw [he] at hs
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases hs with bad | ⟨⟨⟨⟨⟨hj, hl'⟩, hp'⟩, ht'⟩, hc'⟩, hm⟩
    · have := hinfo (by omega)
      omega
    refine ⟨j, u + s, v + t, hj, ?_, (hp.step (.inl rfl)).shift hp',
      (ht.step (.inr rfl)).shift ht', ?_, ?_⟩
    · rw [List.length_cons]
      omega
    · rw [units_cons, List.length_cons]
      omega
    · intro hne
      obtain ⟨hr, hm, hcost, hz⟩ := hm.resolve_left hne
      obtain ⟨hu', he', hv'⟩ := hinfo hr
      rw [units_cons, List.length_cons, hm, hcost, hz, hu', he', hv']
      exact ⟨rfl, rfl, by omega⟩

/-- Near equality forces a missing residue or an extra position. -/
theorem sharpen {x : List ℕ} {a c : ℕ} (hx : Fits x)
    (ha : Safe x 1 a) (hb : Safe x 2 (a - 1)) (hc : Safe x 3 c)
    (hs : a = 4 ∨ (a = 5 ∧ x.length % 3 = 0)) : a + c ≤ x.length := by
  by_contra hbad
  have hu := ha.units_le
  have hw := weighted hx (safe_units x) hb hc
  obtain ⟨i, u, v, hi, _, hp, ht, hc', hinfo⟩ := reachable hx (by omega)
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
  have hf := ((Bool.and_eq_true _ _).mp h).1
  simp only [finalOK, decide_eq_true_eq] at hf
  obtain ⟨hp', ht', h₀, h₆, h₄, h₅⟩ := hf
  have := hp.bound hb hp'
  have := ht.bound hc ht'
  obtain ⟨hmarks, hcost, hz⟩ := hinfo (by omega)
  rcases hs with rfl | ⟨rfl, hmod⟩
  · have := h₄ (by omega) (by omega)
    omega
  · have := h₅ (by omega) (by omega) (by omega)
    omega

end ThreeSize.Fixed.Rounding

module

public import ThreeSize.FixedCheck

/-! ## Shifting the cost vectors on a common suffix -/

@[expose] public section

namespace ThreeSize.Fixed

def fitsPrice (p r : Price) (c : ℤ) : Bool :=
  match r, p with
  | none, _ => true
  | some _, none => false
  | some t, some s => decide (s ≤ t + c)

/-- Every required coordinate of `w` dominates the corresponding coordinate
of `v` after shifting the origin by `c`. -/
def Costs.fits (v w : Costs) (c : ℤ) : Bool :=
  fitsPrice v.clear w.clear c && fitsPrice v.first w.first c &&
  fitsPrice v.second w.second c && fitsPrice v.due w.due c && fitsPrice v.soon w.soon c

theorem Witness.shift {x : List ℕ} {k q d : ℕ} {u c : ℤ} {p r : Price}
    (h : Witness x k q d u p) (hf : fitsPrice p r c = true) : Witness x k q d (u + c) r := by
  intro t ht
  subst r
  cases p with
  | none => contradiction
  | some s =>
    obtain ⟨y, hy, hb, hd, hc⟩ := h s rfl
    simp only [fitsPrice, decide_eq_true_eq] at hf
    exact ⟨y, hy, hb, hd, by omega⟩

theorem Above.shift {x : List ℕ} {k : ℕ} {u c : ℤ} {v w : Costs}
    (h : Above x k u v) (hfit : v.fits w c = true) : Above x k (u + c) w := by
  simp only [Costs.fits, Bool.and_eq_true] at hfit
  obtain ⟨⟨⟨⟨hc, hf⟩, hs⟩, hd⟩, ht⟩ := hfit
  exact ⟨h.clear.shift hc, h.first.shift hf, h.second.shift hs, h.due.shift hd, h.soon.shift ht⟩

theorem Above.bound {x : List ℕ} {k d : ℕ} {u t : ℤ} {v : Costs}
    (h : Above x k u v) (hs : Safe x k d) (hc : v.clear = some t) : (d : ℤ) ≤ u + t := by
  obtain ⟨y, hy, hb, _, hcost⟩ := h.clear _ hc
  have := hs y hy hb
  omega

end ThreeSize.Fixed

module

public import ThreeSize.Cell
public import ThreeSize.CellJ
public import ThreeSize.CellL
public import ThreeSize.Composition

/-! ## Balancing arbitrary profiles against the equal-threshold construction -/

public section

namespace ThreeSize

/-- The repeating region for the unrestricted upper bound. -/
theorem group : Feasible 295 164 164 164 :=
  ((cell.copies 8).add (cellJ.copies 6)).add cellL

/-- The excess in the weighted inequality is exactly the saving in a balanced group. -/
theorem balance_exact {n a b c : ℕ} (h : Feasible n a b c) :
    ∃ q w, 0 < q ∧ Feasible w (164*q) (164*q) (164*q) ∧
      w + 70*a + 63*b + 162*c = 295*q + 164*n := by
  let q := 1 + 32*a + 104*b + 60*c
  let d := 8 + 268*a + 728*b + 564*c
  let j := 6 + 160*a + 710*b + 300*c
  let l := 1 + 54*a + 91*b + 50*c
  have hf := (((h.copies 164).add (cell.copies d)).add (cellJ.copies j)).add (cellL.copies l)
  have ha : a*164 + 10*d + 13*j + 6*l = 164*q := by unfold d j l q; omega
  have hb : b*164 + 10*d + 12*j + 12*l = 164*q := by unfold d j l q; omega
  have hc : c*164 + 9*d + 13*j + 14*l = 164*q := by unfold d j l q; omega
  rw [ha, hb, hc] at hf
  exact ⟨q, _, by unfold q; omega, hf, by unfold d j l q; omega⟩

theorem balance {n a b c : ℕ} (h : Feasible n a b c)
    (hv : 164*n < 70*a + 63*b + 162*c) :
    ∃ m w, 0 < m ∧ Feasible w m m m ∧ 164*w < 295*m := by
  obtain ⟨q, w, hq, hf, he⟩ := balance_exact h
  exact ⟨164*q, w, by omega, hf, by omega⟩

end ThreeSize

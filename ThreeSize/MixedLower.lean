module

public import ThreeSize.MixedDefs
public import ThreeSize.Rounding
public import ThreeSize.Fixed

/-! ## Lower bound for a mixture of cells and fixed lists -/

public section

namespace ThreeSize

theorem Mixed.lower {m p n : ℕ} (h : Mixed m p n) :
    mixedLower m p + (extra m p).toNat ≤ n := by
  obtain ⟨q, x, hq, rfl, hx, ha, hb, hc⟩ := h
  have hw := Fixed.weighted hx ha hb hc
  have hbase : mixedLower m p ≤ 17*q + x.length := by
    unfold mixedLower
    omega
  by_cases he : extra m p = true
  · rw [he, Bool.toNat_true]
    by_contra hbad
    simp only [extra, decide_eq_true_eq] at he
    unfold mixedLower at hbase hbad
    rcases he with h | ⟨h, hp⟩ | ⟨h, hp⟩ | ⟨h, hp⟩
    · omega
    · have hm : m - 10*q = 4 := by omega
      rw [show m - 1 - 10*q = m - 10*q - 1 by omega] at hb
      have := Fixed.Rounding.sharpen hx ha hb hc (.inl hm)
      omega
    · omega
    · have hm : m - 10*q = 5 := by omega
      have hmod : x.length % 3 = 0 := by omega
      rw [show m - 1 - 10*q = m - 10*q - 1 by omega] at hb
      have := Fixed.Rounding.sharpen hx ha hb hc (.inr ⟨hm, hmod⟩)
      omega
  · simpa [he] using hbase

end ThreeSize

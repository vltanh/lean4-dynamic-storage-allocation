module

public import ThreeSize.Plans
public import ThreeSize.Lower
public import ThreeSize.Four
public import ThreeSize.MixedUpper

/-! ## Bounds at every budget and the regional optimum -/

public section

namespace ThreeSize

open Plan

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
private theorem tail_check : (List.range 184).all (fun m =>
    let p := tails[m]?.getD zero
    p.fits m && decide (p.n = regionalWidth m)) = true := by
  decide +kernel

/-- An explicit upper bound realized with regions of width at most 23. -/
theorem regional_upper (m : ℕ) : Covers m (regionalWidth m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m < 184
    · have ht := List.all_eq_true.mp tail_check m (List.mem_range.mpr h)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      rw [← ht.2]
      exact Pack.covers ht.1
    have hh := (ih (m-164) (by omega)).raise
    rwa [← regionalWidth_period (by omega : 20 ≤ m-164), Nat.sub_add_cancel (by omega : 164 ≤ m)] at hh

theorem finite_construction (m : ℕ) (hm : 2 ≤ m) :
    ∃ n, Covers m n ∧ 164*n + 193 ≤ 295*m := by
  refine ⟨_, regional_upper m, ?_⟩
  simp only [regionalWidth, allowed, decide_eq_true_eq]
  split_ifs <;> omega

theorem finite_bounds (m : ℕ) (hm : 2 ≤ m) :
    7*m ≤ 4*arena m + 9 ∧ 164*arena m + 193 ≤ 295*m := by
  have hl := profile_lower (arena_spec m)
  obtain ⟨n, hn, hw⟩ := finite_construction m hm
  have hu := arena_min hn.serves
  omega

/-- Matching lower bound conditional on the finite regional exclusions. -/
theorem regional_optimal
    (localBound : ∀ n a b c, n ≤ 23 → Feasible n a b c →
      ∃ s, allowed s ∧ 70*a + 63*b + 162*c + s = 164*n)
    (splitBound : ∀ n a b c, 9 ≤ n → n ≤ 23 → a ≤ 19 → b ≤ 18 → c ≤ 17 →
      Feasible n a b c → ¬ Feasible (32-n) (19-a) (18-b) (17-c))
    (m : ℕ) : IsLeast {n | Covers m n} (regionalWidth m) := by
  refine ⟨regional_upper m, ?_⟩
  intro n (h : Covers m n)
  obtain ⟨hb, hs⟩ := h.base localBound
  simp only [regionalWidth]
  split
  · next hh =>
      by_contra hbad
      have he : (295*m - 224) / 164 = n := by omega
      rw [he] at hh
      rcases hh with rfl | rfl | rfl | ha
      · have := h.serves.caps
        omega
      · have hw : n = 5 := by omega
        subst n
        exact four h.serves
      · have hw : n = 32 := by omega
        subst n
        obtain ⟨a, b, c, hr, ha, hb, hc⟩ := h
        obtain ⟨w, i, j, k, u, x, y, z, hw, hw', hf, ht, hsum, rfl, rfl, rfl⟩ :=
          hr.cut (by decide)
        rw [show u = 32-w by omega] at ht
        exact splitBound w (min i 19) (min j 18) (min k 17) hw hw' (by omega) (by omega)
          (by omega) (hf.mono (by omega) (by omega) (by omega))
          (ht.mono (by omega) (by omega) (by omega))
      · exact ha hs
  · exact hb

theorem Mixed.serves {n p m : ℕ} (h : Mixed m p n) : Serves n m := by
  obtain ⟨q, x, _, rfl, hx, hu, hv, hw⟩ := h
  exact ((cell.copies q).add (Fixed.feasible hx hu hv hw)).mono (by omega) (by omega) (by omega)

theorem compact (m : ℕ) (hm : 1 ≤ m) :
    ∃ n, Mixed m m n ∧ Serves n m ∧ 5*n + 4 ≤ 9*m ∧ (2 ≤ m → 5*n + 5 ≤ 9*m) := by
  have h := Mixed.construct m m
  refine ⟨_, h, h.serves, ?_⟩
  unfold Mixed.widthAt mixedLower
  by_cases h : extra m m = true
  · rw [h, Bool.toNat_true]
    simp only [extra, decide_eq_true_eq] at h
    omega
  · rw [Bool.eq_false_iff.mpr h, Bool.toNat_false]
    omega

end ThreeSize

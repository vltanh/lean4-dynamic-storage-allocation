module

public import ThreeSize.Arena
public import ThreeSize.Lower
public import ThreeSize.Balance
public import Mathlib.Analysis.Subadditive

/-! ## The limiting ratio and a criterion for optimality -/

@[expose] public section

namespace ThreeSize

open Filter
open scoped Topology

theorem subadditive_real : Subadditive (fun m : ℕ => (diagonal m : ℝ)) := by
  intro m n
  change (diagonal (m+n) : ℝ) ≤ diagonal m + (diagonal n : ℝ)
  exact_mod_cast diagonal_subadditive m n

theorem diagonal_bdd : BddBelow (Set.range fun m : ℕ => (diagonal m : ℝ) / m) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The infimum of the width ratios over positive equal thresholds. -/
noncomputable def ratio : ℝ := subadditive_real.lim

theorem ratio_eq : ratio = sInf ((fun m : ℕ => (diagonal m : ℝ) / m) '' Set.Ici 1) := by
  rw [ratio, Subadditive.lim]

theorem ratio_le {m w : ℕ} (hm : 0 < m) (h : Feasible w m m m) :
    ratio ≤ (w : ℝ) / m :=
  (subadditive_real.lim_le_div diagonal_bdd hm.ne').trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (diagonal_min h)) (Nat.cast_nonneg _))

theorem le_ratio {p q : ℕ} (hq : 0 < q) (h : ∀ m, p*m ≤ q*diagonal m) :
    (p : ℝ) / q ≤ ratio := by
  rw [ratio_eq]
  apply le_csInf
  · exact ⟨_, 1, Set.mem_Ici.mpr le_rfl, rfl⟩
  · rintro _ ⟨m, hm, rfl⟩
    have hm' : 0 < m := hm
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hm')]
    exact_mod_cast (h m).trans_eq (Nat.mul_comm _ _)

/-- Fekete's lemma applies to equal thresholds. Ordinary thresholds save
at most three positions at every budget. -/
theorem arena_tendsto : Tendsto (fun m : ℕ => (arena m : ℝ) / m) atTop (𝓝 ratio) := by
  have hd : Tendsto (fun m : ℕ => (diagonal m : ℝ) / m) atTop (𝓝 ratio) :=
    subadditive_real.tendsto_lim diagonal_bdd
  have hzero : Tendsto (fun m : ℕ => (3 : ℝ) / m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlow := hd.sub hzero
  rw [sub_zero] at hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hd
  · intro m
    simp only [← sub_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [sub_le_iff_le_add]
    exact_mod_cast diagonal_le_arena_add m
  · intro m
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (arena_le_diagonal m)) (Nat.cast_nonneg _)

theorem ratio_lower : 7/4 ≤ ratio := by
  have h := le_ratio (p := 7) (q := 4) (by decide) (fun m => by
    have := profile_lower (diagonal_spec m)
    omega)
  simpa using h

theorem ratio_upper : ratio ≤ 295/164 := by
  simpa using ratio_le (by decide) group

/-- Optimality at the proposed endpoint is equivalent to a linear inequality
over feasible profiles of all widths, including asymmetric ones. -/
theorem ratio_eq_iff :
    ratio = 295/164 ↔ ∀ n a b c, Feasible n a b c → 70*a + 63*b + 162*c ≤ 164*n := by
  constructor
  · intro he n a b c h
    by_contra! hbad
    obtain ⟨m, w, hm, hf, hw⟩ := balance h hbad
    have hlt : (w : ℝ) / m < 295/164 := by
      rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hm) (by norm_num)]
      exact_mod_cast (Nat.mul_comm _ _).trans_lt hw
    exact (ratio_le hm hf).not_gt (hlt.trans_eq he.symm)
  · intro h
    refine le_antisymm ratio_upper ?_
    have hle := le_ratio (p := 295) (q := 164) (by decide) (fun m => by
      have := h _ _ _ _ (diagonal_spec m)
      omega)
    simpa using hle

theorem limit_bounds :
    ∃ r : ℝ, Tendsto (fun m : ℕ => (arena m : ℝ) / m) atTop (𝓝 r) ∧
      7/4 ≤ r ∧ r ≤ 295/164 ∧ r < 11/6 ∧
      (r = 295/164 ↔ ∀ n a b c, Feasible n a b c → 70*a + 63*b + 162*c ≤ 164*n) :=
  ⟨ratio, arena_tendsto, ratio_lower, ratio_upper,
    lt_of_le_of_lt ratio_upper (by norm_num), ratio_eq_iff⟩

end ThreeSize

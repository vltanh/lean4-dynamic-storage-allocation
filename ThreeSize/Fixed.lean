module

public import ThreeSize.FixedInequality

/-! ## The least width for a fixed list at every budget -/

@[expose] public section

namespace ThreeSize.Fixed

/-- At width five either the middle unit blocks all triples, or the second
and fourth units together block all pairs. -/
theorem four_not_five {x : List ℕ} (hx : Fits x) (ha : Safe x 1 4)
    (hb : Safe x 2 3) (hc : Safe x 3 2) (h : x.length = 5) : False := by
  obtain ⟨a, _, rfl, h1⟩ := List.length_eq_succ_iff.mp h
  obtain ⟨b, _, rfl, h2⟩ := List.length_eq_succ_iff.mp h1
  obtain ⟨c, _, rfl, h3⟩ := List.length_eq_succ_iff.mp h2
  obtain ⟨d, _, rfl, h4⟩ := List.length_eq_succ_iff.mp h3
  obtain ⟨e, t, rfl, h5⟩ := List.length_eq_succ_iff.mp h4
  have : t = [] := List.length_eq_zero_iff.mp h5
  subst t
  by_cases hmid : permits c 1
  · have hblock : Blocks [a,b,c,d,e] 3 [false,false,true,false,false] := by
      intro i j hj hp
      have hi : i + 3 ≤ 5 := hx.bound hj hp
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    have := hc _ (.skip (.skip (.fill (by decide) (by decide) hmid (.skip (.skip (.nil 0))))))
      hblock
    contradiction
  · have hu := ha.units_le
    simp only [units_cons, show units [] = 0 by rfl, Bool.eq_false_iff.mpr hmid,
      Bool.toNat_false] at hu
    have h₁ := Bool.toNat_le (permits a 1)
    have h₂ := Bool.toNat_le (permits b 1)
    have h₄ := Bool.toNat_le (permits d 1)
    have h₅ := Bool.toNat_le (permits e 1)
    have hleft : permits b 1 := by
      by_contra hn
      rw [Bool.eq_false_iff.mpr hn, Bool.toNat_false] at hu
      omega
    have hright : permits d 1 := by
      by_contra hn
      rw [Bool.eq_false_iff.mpr hn, Bool.toNat_false] at hu
      omega
    have hblock : Blocks [a,b,c,d,e] 2 [false,true,false,true,false] := by
      intro i j hj hp
      have hi : i + 2 ≤ 5 := hx.bound hj hp
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    have := hb _ (.skip (.fill (by decide) (by decide) hleft
      (.skip (.fill (by decide) (by decide) hright (.skip (.nil 0)))))) hblock
    contradiction

def optimum (m : ℕ) : ℕ := if m = 1 then 1 else if m = 4 then 6 else (11*m - 9) / 6

theorem minimum {m : ℕ} {x : List ℕ} (hx : Fits x) (ha : Safe x 1 m)
    (hb : Safe x 2 (m - 1)) (hc : Safe x 3 (m - 2)) : optimum m ≤ x.length := by
  have hw := weighted hx ha hb hc
  have h₄ : m = 4 → x.length ≠ 5 := by
    rintro rfl
    exact four_not_five hx ha hb hc
  unfold optimum
  split_ifs <;> omega

/-- Initial lists and the repeating list, using the digit convention of Appendix B. -/
def layouts : List (List ℕ) :=
  let A := [1]
  let B := [3,1]
  let C := [4,0,0]
  let D := [4,2,0]
  let E := [7,1,1]
  let F := [7,2,1]
  let G := [5,6,0,1]
  let H := [7,1,3,1]
  let I := [6,0,4,3,1]
  let J := [7,1,3,5,3,1]
  let K := [7,1,3,5,6,0,1]
  let L := [7,1,3,5,3,4,3,1]
  let M := [7,1,3,5,6,0,3,5,3,1]
  let N := [7,1,3,5,3,6,3,3,5,3,1]
  let O := [7,1,3,5,6,0,3,5,3,6,3,3,5,3,1]
  let P := [7,1,3,5,6,0,3,5,3,6,3,3,5,6,0,3,5,3,1]
  [[], A, B, A ++ F, E ++ F, K, H ++ I, E ++ F ++ I, H ++ G ++ I, D ++ E ++ H ++ I,
   I ++ I ++ J, I ++ I ++ L, G ++ I ++ I ++ J, E ++ H ++ I ++ I ++ I,
   E ++ E ++ F ++ I ++ I ++ I, E ++ H ++ G ++ I ++ I ++ I, C ++ I ++ P,
   E ++ I ++ I ++ I ++ I ++ J, I ++ I ++ I ++ I ++ N, E ++ G ++ I ++ I ++ I ++ I ++ J,
   E ++ E ++ H ++ I ++ I ++ I ++ I ++ I, E ++ E ++ E ++ F ++ I ++ I ++ I ++ I ++ I,
   C ++ I ++ I ++ I ++ M ++ M, C ++ I ++ I ++ I ++ O]

def layout (m : ℕ) := layouts[m]?.getD []

set_option maxHeartbeats 2000000 in
theorem initial : (List.range 23).all (fun m =>
    decide ((layout m).length = optimum m) && check (layout m) m (m - 1) (m - 2)) = true := by
  decide +kernel

theorem period : (layout 23).length = 33 ∧ Fits (layout 23) ∧ Safe (layout 23) 1 18 ∧
    Safe (layout 23) 2 18 ∧ Safe (layout 23) 3 18 :=
  ⟨by decide +kernel, certified _ _ _ _ (by decide +kernel)⟩

theorem Safe.mono {x : List ℕ} {k a b : ℕ} (h : Safe x k a) (hle : b ≤ a) : Safe x k b :=
  fun y hy hb => Nat.le_trans hle (h y hy hb)

theorem construction (m : ℕ) :
    ∃ x : List ℕ, x.length = optimum m ∧ Fits x ∧ Safe x 1 m ∧
        Safe x 2 (m - 1) ∧ Safe x 3 (m - 2) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m < 23
    · have h := List.all_eq_true.mp initial m (List.mem_range.mpr hm)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨layout m, h.1, certified _ _ _ _ h.2⟩
    · obtain ⟨x, hl, hx, ha, hb, hc⟩ := ih (m - 18) (by omega)
      obtain ⟨hn, hy, hu, hv, hw⟩ := period
      refine ⟨x ++ layout 23, ?_, hx.append hy,
        (Safe.append hx ha hu).mono (by omega), (Safe.append hx hb hv).mono (by omega),
        (Safe.append hx hc hw).mono (by omega)⟩
      rw [List.length_append, hl, hn]
      unfold optimum
      split_ifs <;> omega

/-- **Fixed-list optimum** (`thm:unres`). Every free listed choice must be safe. -/
theorem optimal (M : ℕ) :
    IsLeast {n | ∃ x : List ℕ, x.length = n ∧ Fits x ∧ Safe x 1 M ∧
      Safe x 2 (M - 1) ∧ Safe x 3 (M - 2)}
      (if M = 1 then 1 else if M = 4 then 6 else (11*M - 9) / 6) := by
  refine ⟨construction M, ?_⟩
  rintro _ ⟨x, rfl, hx, ha, hb, hc⟩
  exact minimum hx ha hb hc

end ThreeSize.Fixed

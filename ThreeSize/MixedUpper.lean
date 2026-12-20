module

public import ThreeSize.MixedLower

/-!
## Attaining the mixed lower bound with its residue correction

The finite table specifies the number of cells and the mask for the rest
of the arena. Each mask is checked by the blocking recurrence.
-/

@[expose] public section

namespace ThreeSize
namespace Mixed

def widthAt (m p : ℕ) := mixedLower m p + (extra m p).toNat

def bases : List (List (ℕ × List ℕ)) :=
  let A := [1]
  let B := [3, 1]
  let C := [4, 0, 0]
  let D := [4, 2, 0]
  let E := [7, 1, 1]
  let F := [7, 2, 1]
  let G := [5, 6, 0, 1]
  let H := [7, 1, 3, 1]
  let I := [6, 0, 4, 3, 1]
  let J := [7, 1, 3, 5, 3, 1]
  let K := [7, 1, 3, 5, 6, 0, 1]
  let L := [7, 1, 3, 5, 3, 4, 3, 1]
  let M := [7, 1, 3, 5, 6, 0, 3, 5, 3, 1]
  let N := [7, 1, 3, 5, 3, 6, 3, 3, 5, 3, 1]
  let O := [7, 1, 3, 5, 6, 0, 3, 5, 3, 6, 3, 3, 5, 3, 1]
  let P := [7, 1, 3, 5, 6, 0, 3, 5, 3, 6, 3, 3, 5, 6, 0, 3, 5, 3, 1]
  let Q := [7, 1, 3, 5, 6, 0, 3, 5, 6, 0, 3, 5, 3, 1]
  let R := [7, 1, 3, 5, 3, 6, 1, 3, 5, 6, 0, 3, 5, 6, 0, 1]
  let S := [7, 1, 3, 5, 3, 6, 1, 3, 5, 6, 0, 3, 5, 1, 4, 2, 0]
  [
    [
      (0, []),
      (0, A),
      (0, B),
      (0, H),
      (0, J),
      (0, K),
      (0, J ++ D),
      (0, L ++ D),
      (0, M ++ D),
      (0, M ++ I),
      (0, J ++ I ++ I),
      (1, A),
      (1, F),
      (1, G ++ A),
      (1, K),
      (1, I ++ E),
      (0, P ++ I ++ C),
      (1, K ++ I),
      (1, J ++ I ++ D),
      (1, M ++ F ++ C),
      (1, Q ++ C),
      (1, R ++ C),
      (1, Q ++ G ++ C),
      (1, S ++ F ++ C),
      (1, R ++ I ++ C ++ A),
      (1, S ++ K ++ C),
      (1, O ++ I ++ I ++ C),
      (1, Q ++ I ++ I ++ E ++ C),
      (1, S ++ K ++ I ++ C),
      (1, S ++ J ++ I ++ D ++ C),
      (1, S ++ L ++ I ++ D ++ C),
      (1, S ++ M ++ I ++ D ++ C),
      (1, Q ++ Q ++ I ++ C ++ C),
      (1, S ++ J ++ I ++ I ++ I ++ C),
      (1, S ++ L ++ I ++ I ++ I ++ C),
      (1, S ++ Q ++ I ++ F ++ C ++ C),
      (1, S ++ S ++ I ++ I ++ C),
      (1, S ++ R ++ K ++ D ++ C ++ C),
      (1, Q ++ O ++ I ++ I ++ I ++ C ++ C),
      (1, S ++ P ++ I ++ I ++ C ++ C),
      (1, S ++ Q ++ K ++ I ++ I ++ C ++ C),
      (1, S ++ R ++ K ++ I ++ I ++ C ++ C),
      (1, S ++ S ++ M ++ I ++ D ++ C ++ C),
      (1, S ++ S ++ S ++ D ++ C ++ C)
    ],
    [
      (0, []),
      (0, A),
      (0, B),
      (0, H),
      (0, J),
      (0, K),
      (0, J ++ D),
      (0, L ++ D),
      (0, M ++ D),
      (0, M ++ I),
      (0, J ++ I ++ I),
      (1, A),
      (1, F),
      (1, G ++ A),
      (1, K),
      (1, I ++ E),
      (0, P ++ I ++ C),
      (1, K ++ I),
      (1, J ++ I ++ D),
      (1, M ++ F ++ C),
      (2, []),
      (1, R ++ C),
      (2, G),
      (2, I ++ A),
      (2, I ++ F),
      (2, K ++ D),
      (1, O ++ I ++ I ++ C),
      (2, M ++ C),
      (2, J ++ F ++ D ++ C),
      (2, Q ++ C),
      (2, M ++ I ++ C),
      (2, S ++ C),
      (2, Q ++ I ++ C),
      (2, S ++ G ++ C),
      (2, S ++ I ++ C ++ A),
      (2, S ++ I ++ F ++ C),
      (2, N ++ I ++ I ++ I ++ C),
      (2, M ++ I ++ I ++ I ++ E ++ C),
      (2, S ++ I ++ I ++ E ++ C),
      (2, R ++ M ++ D ++ C ++ C),
      (2, S ++ Q ++ C ++ C),
      (2, S ++ R ++ C ++ C),
      (2, Q ++ M ++ I ++ I ++ C ++ C),
      (2, S ++ Q ++ I ++ C ++ C)
    ],
    [
      (0, []),
      (0, A),
      (0, B),
      (0, H),
      (0, J),
      (0, K),
      (0, J ++ D),
      (0, L ++ D),
      (0, M ++ D),
      (0, M ++ I),
      (0, J ++ I ++ I),
      (1, A),
      (1, F),
      (1, G ++ A),
      (1, K),
      (1, I ++ E),
      (0, P ++ I ++ C),
      (1, K ++ I),
      (1, J ++ I ++ D),
      (1, M ++ F ++ C),
      (2, []),
      (1, R ++ C),
      (2, G),
      (2, I ++ A),
      (2, I ++ F),
      (2, K ++ D),
      (1, O ++ I ++ I ++ C),
      (2, M ++ C),
      (2, J ++ F ++ D ++ C),
      (3, []),
      (2, M ++ I ++ C),
      (2, S ++ C)
    ]
  ]

def base (m p : ℕ) := ((bases[p - 1]?.getD [])[m]?.getD (0, []))

def valid (m p : ℕ) : Bool :=
  let (q, x) := base m p
  decide (q ≤ p ∧ 17*q + x.length = widthAt m p) &&
    Fixed.check x (m - 10*q) (m - 1 - 10*q) (m - 2 - 9*q)

set_option maxHeartbeats 4000000 in
theorem checked : (List.range 3).all (fun i =>
    (List.range (if i = 2 then 32 else 44)).all (fun m => valid m (i+1))) = true := by
  decide +kernel

theorem small {p m : ℕ} (hp : 1 ≤ p) (hp' : p ≤ 3)
    (hm : m < if p = 3 then 32 else 44) : Mixed m p (widthAt m p) := by
  have h := List.all_eq_true.mp checked (p - 1) (List.mem_range.mpr (by omega))
  have he : p - 1 + 1 = p := by omega
  have hv := List.all_eq_true.mp h m (List.mem_range.mpr (by split_ifs at * <;> omega))
  rw [he] at hv
  unfold valid at hv
  obtain ⟨q, x, he⟩ := (show ∃ q x, base m p = (q, x) from ⟨_, _, rfl⟩)
  rw [he] at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  exact ⟨q, x, hv.1.1, hv.1.2, Fixed.certified _ _ _ _ hv.2⟩

theorem addGroup {m p n : ℕ} (h : Mixed m p n) : Mixed (m+30) (p+3) (n+54) := by
  obtain ⟨q, x, hq, rfl, hx, ha, hb, hc⟩ := h
  obtain ⟨hy, hu, hv, hw⟩ := Fixed.certified [4,0,0] 0 0 3 (by decide +kernel)
  refine ⟨q+3, x ++ [4,0,0], by omega, ?_, hx.append hy,
    (Fixed.Safe.append hx ha hu).mono (by omega),
    (Fixed.Safe.append hx hb hv).mono (by omega),
    (Fixed.Safe.append hx hc hw).mono (by omega)⟩
  rw [List.length_append, show [4,0,0].length = 3 by rfl]
  omega

theorem addList {m p n : ℕ} (h : Mixed m p n) : Mixed (m+18) p (n+33) := by
  obtain ⟨q, x, hq, rfl, hx, ha, hb, hc⟩ := h
  obtain ⟨hl, hy, hu, hv, hw⟩ := Fixed.period
  refine ⟨q, x ++ Fixed.layout 23, hq, ?_, hx.append hy,
    (Fixed.Safe.append hx ha hu).mono (by omega),
    (Fixed.Safe.append hx hb hv).mono (by omega),
    (Fixed.Safe.append hx hc hw).mono (by omega)⟩
  rw [List.length_append, hl]
  omega

private theorem group_eq {m p : ℕ} (hm : 32 ≤ m) (hp : 3 ≤ p) :
    widthAt m p = widthAt (m-30) (p-3) + 54 := by
  have he : extra m p = extra (m-30) (p-3) := by
    unfold extra
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  unfold widthAt mixedLower
  rw [he]
  omega

private theorem list_eq {m p : ℕ} (hm : 44 ≤ m) (hp : p < 3) :
    widthAt m p = widthAt (m-18) p + 33 := by
  have he : extra m p = extra (m-18) p := by
    unfold extra
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  unfold widthAt mixedLower
  rw [he]
  omega

theorem construct (m p : ℕ) : Mixed m p (widthAt m p) := by
  induction m using Nat.strongRecOn generalizing p with
  | ind m ih =>
    by_cases hp : 3 ≤ p
    · by_cases hm : 32 ≤ m
      · have h := (ih (m-30) (by omega) (p-3)).addGroup
        rw [Nat.sub_add_cancel (by omega : 30 ≤ m), Nat.sub_add_cancel hp, ← group_eq hm hp] at h
        exact h
      obtain ⟨q, x, hq, h, hx⟩ := small (m := m) (p := 3) (by decide) (by decide) (by simp; omega)
      have he : extra m p = extra m 3 := by
        unfold extra
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        omega
      refine ⟨q, x, by omega, ?_, hx⟩
      unfold widthAt mixedLower at h ⊢
      rw [he]
      omega
    by_cases hm : 44 ≤ m
    · have h := (ih (m-18) (by omega) p).addList
      rw [Nat.sub_add_cancel (by omega : 18 ≤ m), ← list_eq hm (by omega)] at h
      exact h
    by_cases hz : p = 0
    · subst p
      obtain ⟨x, hl, hx, ha, hb, hc⟩ := Fixed.construction m
      refine ⟨0, x, by decide, ?_, hx, ha, hb, hc⟩
      have he : extra m 0 = decide (m = 1 ∨ m = 4) := by
        unfold extra
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        omega
      unfold widthAt mixedLower
      rw [he, hl]
      unfold Fixed.optimum
      split_ifs <;> simp_all; omega
    exact small (by omega) (by omega) (by split <;> omega)

end Mixed

/-- Sharp width for every budget and every cap on the number of cells. -/
theorem mixed_optimal (m p : ℕ) :
    IsLeast {n | Mixed m p n} (mixedLower m p + (extra m p).toNat) :=
  ⟨Mixed.construct m p, fun _ h => Mixed.lower h⟩

end ThreeSize

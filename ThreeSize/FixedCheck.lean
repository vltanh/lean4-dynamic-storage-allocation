module

public import ThreeSize.FixedScan

/-! ## Verifying a proposed fixed list by its minimum blocking costs -/

@[expose] public section

namespace ThreeSize.Fixed

def units (x : List ℕ) : ℕ := x.countP fun a => permits a 1

theorem units_cons (a : ℕ) (x : List ℕ) :
    units (a :: x) = units x + (permits a 1).toNat := by
  simp only [units, List.countP_cons]
  cases permits a 1 <;> simp

theorem units_append (x y : List ℕ) : units (x ++ y) = units x + units y :=
  List.countP_append

theorem Safe.units_le {x : List ℕ} {a : ℕ} (h : Safe x 1 a) : a ≤ units x := by
  have : ∃ y, Packing 0 x y ∧ Blocks x 1 y ∧ y.count true = units x := by
    clear h
    induction x with
    | nil => exact ⟨[], .nil 0, by simp [Blocks], rfl⟩
    | cons b x ih =>
      obtain ⟨y, hy, hb, hc⟩ := ih
      refine ⟨permits b 1 :: y, ?_, Blocks.cons_iff.mpr ⟨by simp, hb⟩, ?_⟩
      · cases he : permits b 1
        · exact .skip hy
        · exact .fill (b := 1) (by decide) (by decide) he hy
      · rw [units_cons, List.count_cons, hc]
        cases permits b 1 <;> simp
  obtain ⟨y, hy, hb, hc⟩ := this
  rw [← hc]
  exact h y hy hb

theorem safe_units (x : List ℕ) : Safe x 1 (units x) := by
  intro y h hb
  generalize hq : 0 = q at h
  clear hq
  induction h with
  | nil => exact Nat.le_refl _
  | busy _ ih | fill _ _ _ _ ih =>
    have := ih (Blocks.cons_iff.mp hb).2
    rw [units_cons, List.count_cons]
    simp only [beq_self_eq_true, ite_true]
    exact Nat.add_le_add this (by cases permits _ 1 <;> decide)
  | skip _ ih =>
    obtain ⟨hs, ht⟩ := Blocks.cons_iff.mp hb
    simp at hs
    rw [units_cons, hs]
    simpa using ih ht

/-- A finite lower estimate on the price of an actual blocking packing. -/
def AtLeast (p : Price) (w : ℤ) : Prop := ∃ t, p = some t ∧ t ≤ w

def Lower (x : List ℕ) (k q d : ℕ) (p : Price) : Prop :=
  ∀ y, q ≤ x.length → Packing q x y → Blocks x k y →
    (d ≠ 0 → true ∈ y.take d) → AtLeast p ((y.count true : ℤ) - q)

structure Below (x : List ℕ) (k : ℕ) (v : Costs) : Prop where
  clear : Lower x k 0 0 v.clear
  first : Lower x k 1 0 v.first
  second : Lower x k 2 0 v.second
  due : Lower x k 0 1 v.due
  soon : Lower x k 0 2 v.soon

variable {x : List ℕ} {k q d a b : ℕ} {p r : Price} {v : Costs} {c : ℤ}

theorem AtLeast.left (h : AtLeast p c) : AtLeast (cheapest p r) c := by
  obtain ⟨t, rfl, ht⟩ := h
  cases r with
  | none => exact ⟨t, rfl, ht⟩
  | some u => exact ⟨min t u, rfl, by omega⟩

theorem AtLeast.right (h : AtLeast r c) : AtLeast (cheapest p r) c := by
  obtain ⟨t, rfl, ht⟩ := h
  cases p with
  | none => exact ⟨t, rfl, ht⟩
  | some u => exact ⟨min u t, rfl, by omega⟩

theorem Below.empty (k : ℕ) : Below [] k Costs.empty := by
  constructor <;> intro y hq hp _ hd <;> cases hp <;> simp_all [Costs.empty, AtLeast]

theorem Lower.busy (h : Lower x k q 0 p) : Lower (a :: x) k (q + 1) 0 p := by
  intro y hq hp hb _
  cases hp with
  | busy hy =>
    obtain ⟨t, ht, hc⟩ := h _ (Nat.le_of_succ_le_succ hq) hy (Blocks.cons_iff.mp hb).2 (by simp)
    refine ⟨t, ht, ?_⟩
    rw [List.count_cons]
    simp only [beq_self_eq_true, ite_true]
    omega

theorem Lower.fill {y : List Bool} (h : Lower x k (b - 1) 0 p) (hx : Fits (a :: x))
    (h₁ : 1 ≤ b) (hp : permits a b) (hy : Packing (b - 1) x y) (hb : Blocks x k y) :
    AtLeast (placeAt a b p) (((true :: y).count true : ℤ) - (0 : ℕ)) := by
  have := hx.first hp
  obtain ⟨t, ht, hc⟩ := h _ (by omega) hy hb (by simp)
  refine ⟨t + b, by simp [placeAt, hp, ht], ?_⟩
  rw [List.count_cons]
  simp only [beq_self_eq_true, ite_true]
  omega

theorem Below.place {y : List Bool} (h : Below x k v) (hx : Fits (a :: x))
    (h₁ : 1 ≤ b) (h₃ : b ≤ 3) (hp : permits a b)
    (hy : Packing (b - 1) x y) (hb : Blocks x k y) :
    AtLeast (v.place a) (((true :: y).count true : ℤ) - (0 : ℕ)) := by
  have : b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases this with rfl | rfl | rfl
  · exact (h.clear.fill hx h₁ hp hy hb).left
  · exact (h.first.fill hx h₁ hp hy hb).left.right
  · exact (h.second.fill hx h₁ hp hy hb).right.right

theorem Below.step (h : Below x k v) (hx : Fits (a :: x)) (hk : k = 2 ∨ k = 3) :
    Below (a :: x) k (v.step a k) := by
  refine ⟨?_, h.clear.busy, h.first.busy, ?_, ?_⟩
  · intro y _ hy hb _
    cases hy with
    | fill h₁ h₃ hp hy => exact (h.place hx h₁ h₃ hp hy (Blocks.cons_iff.mp hb).2).left
    | skip hy =>
      apply AtLeast.right
      obtain ⟨hs, ht⟩ := Blocks.cons_iff.mp hb
      rw [List.count_cons]
      unfold Costs.skip
      split
      next hp =>
        rcases hk with rfl | rfl
        · exact h.due _ (Nat.zero_le _) hy ht (by simpa using hs hp)
        · exact h.soon _ (Nat.zero_le _) hy ht (by simpa using hs hp)
      next => exact h.clear _ (Nat.zero_le _) hy ht (by simp)
  · intro y _ hy hb hd
    cases hy with
    | fill h₁ h₃ hp hy => exact h.place hx h₁ h₃ hp hy (Blocks.cons_iff.mp hb).2
    | skip hy => simp at hd
  · intro y _ hy hb hd
    cases hy with
    | fill h₁ h₃ hp hy => exact (h.place hx h₁ h₃ hp hy (Blocks.cons_iff.mp hb).2).left
    | skip hy =>
      apply AtLeast.right
      rw [List.count_cons]
      exact h.due _ (Nat.zero_le _) hy (Blocks.cons_iff.mp hb).2 (by simpa using hd (by decide))

def scan (k : ℕ) (x : List ℕ) : Costs := x.foldr (fun a v => v.step a k) Costs.empty

theorem below_scan (hx : Fits x) (hk : k = 2 ∨ k = 3) : Below x k (scan k x) := by
  induction x with
  | nil => exact Below.empty _
  | cons a x ih => exact (ih (by rw [Fits] at hx; exact hx.2)).step hx hk

def valid : List ℕ → Bool
  | [] => true
  | a :: x => decide (a < 2 ^ min 3 (x.length + 1)) && valid x

theorem fits_iff_valid : Fits x ↔ valid x = true := by
  induction x with
  | nil => simp [Fits, valid]
  | cons a x ih => simp [Fits, valid, ih]

def check (x : List ℕ) (a b c : ℕ) : Bool :=
  valid x && decide (a ≤ units x) &&
  decide ((b : ℤ) ≤ ((scan 2 x).clear.getD 0)) &&
  decide ((c : ℤ) ≤ ((scan 3 x).clear.getD 0))

theorem Below.safe {n : ℕ} (h : Below x k v) (hn : (n : ℤ) ≤ v.clear.getD 0) :
    Safe x k n := by
  intro y hy hb
  obtain ⟨t, ht, hc⟩ := h.clear y (Nat.zero_le _) hy hb (by simp)
  rw [ht] at hn
  simp only [Option.getD_some] at hn
  omega

theorem certified (x : List ℕ) (a b c : ℕ) (h : check x a b c = true) :
    Fits x ∧ Safe x 1 a ∧ Safe x 2 b ∧ Safe x 3 c := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hx, ha⟩, hb⟩, hc⟩ := h
  have hf := fits_iff_valid.mpr hx
  exact ⟨hf, fun y hy hd => Nat.le_trans ha (safe_units x y hy hd),
    (below_scan hf (.inl rfl)).safe hb, (below_scan hf (.inr rfl)).safe hc⟩

end ThreeSize.Fixed

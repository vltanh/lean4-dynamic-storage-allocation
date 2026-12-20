module

public import ThreeSize.AlignedDefs
public import ThreeSize.FixedCheck

/-!
## Alignment to the request size

At a multiple of six no aligned interval crosses the cut. The finite
check starts with just the clear coordinate of the suffix. In particular
it cannot charge a newly listed start to any occupied position of the
suffix. The final piece may have any width up to six.
-/

@[expose] public section

namespace ThreeSize.Fixed

def onGrid (i a : ℕ) : Bool :=
  decide ((permits a 2 → i % 2 = 0) ∧ (permits a 3 → i % 3 = 0))

private def cellWords (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | j + 1 => ((List.range (if n = 6 then 8 else 2 ^ min 3 (j + 1))).filter (onGrid (n - (j + 1)))).flatMap
    fun a => (cellWords n j).map (a :: ·)

private def boundary : Costs := ⟨some 0, none, none, none, none⟩

private def cost (k : ℕ) (x : List ℕ) : Costs := x.foldr (fun a v => v.step a k) boundary

private def margin (n : ℕ) (s : ℤ) : Prop :=
  s = alignmentCost n ∨ alignmentCost n + 3 ≤ s

private def cellOK (x : List ℕ) : Bool :=
  match (cost 2 x).clear, (cost 3 x).clear with
  | some b, some c =>
    let s := 12 * (x.length : ℤ) - 5 * units x - 6 * b - 12 * c
    decide (s = alignmentCost x.length ∨ alignmentCost x.length + 3 ≤ s)
  | _, _ => false

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 2048 in
private theorem cellsOK :
    (List.range 7).all (fun n => (cellWords n n).all cellOK) = true := by decide +kernel

private theorem belongs_aux {n : ℕ} {x y : List ℕ}
    (hx : Fits (x ++ y)) (h : x.length ≤ n) (hy : n = 6 ∨ y = [])
    (ha : ∀ i a, x[i]? = some a → onGrid (n - x.length + i) a) :
    x ∈ cellWords n x.length := by
  induction x with
  | nil => simp [cellWords]
  | cons a x ih =>
    rw [List.cons_append, Fits] at hx
    rw [List.length_cons] at h
    simp only [List.length_cons] at ha
    have hb : a < (if n = 6 then 8 else 2 ^ min 3 (x.length + 1)) := by
      split
      · exact Nat.lt_of_lt_of_le hx.1 (Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _))
      · obtain rfl := hy.resolve_left (by assumption)
        simpa using hx.1
    rw [List.length_cons, cellWords]
    refine List.mem_flatMap.mpr ⟨a, List.mem_filter.mpr ⟨List.mem_range.mpr hb,
      ha 0 a rfl⟩, List.mem_map.mpr ⟨x, ih hx.2 (by omega) ?_, rfl⟩⟩
    intro i b hi
    rw [show n - x.length + i = n - (x.length + 1) + (i + 1) by omega]
    exact ha (i + 1) b hi

private theorem split_cell {x : List ℕ} (hx : Fits x) (ha : Aligned x) :
    x.take 6 ∈ cellWords (x.take 6).length (x.take 6).length ∧
      Fits (x.drop 6) ∧ Aligned (x.drop 6) := by
  refine ⟨belongs_aux (y := x.drop 6) (by simpa) (Nat.le_refl _) ?_ ?_, ?_, ?_⟩
  · by_cases h : 6 ≤ x.length
    · left
      simp [h]
    · exact .inr (List.drop_eq_nil_of_le (by omega))
  · intro i a hi
    rw [List.getElem?_take] at hi
    split at hi
    · simpa only [onGrid, Nat.sub_self, Nat.zero_add, decide_eq_true_eq] using ha i a hi
    · contradiction
  · clear ha
    suffices ∀ n, Fits (x.drop n) from this 6
    induction x with
    | nil => simp [Fits]
    | cons a x ih =>
      rintro (_ | n)
      · exact hx
      · rw [Fits] at hx
        exact ih hx.2 n
  · intro i a hi
    rw [List.getElem?_drop] at hi
    obtain ⟨hp, ht⟩ := ha (6 + i) a hi
    exact ⟨fun h => by have := hp h; omega, fun h => by have := ht h; omega⟩

private theorem append_cell {x y : List ℕ} {k : ℕ} {u : ℤ}
    (hy : Above y k u boundary) (hk : k = 2 ∨ k = 3) :
    Above (x ++ y) k u (cost k x) := by
  induction x with
  | nil => exact hy
  | cons a x ih => exact ih.step hk

private theorem at_boundary {x : List ℕ} {k : ℕ} {u t : ℤ} {v : Costs}
    (h : Above x k u v) (ht : v.clear = some t) : Above x k (u + t) boundary := by
  constructor
  · intro r hr
    have := h.clear _ ht
    rw [boundary, Option.some.injEq] at hr
    simpa [← hr, Int.add_assoc] using this
  all_goals intro r hr; contradiction

private theorem combine {m n : ℕ} {s t : ℤ} (h : m = 6 ∨ n = 0)
    (hm : margin m s) (hn : margin n t) : margin (m + n) (s + t) := by
  unfold margin at *
  rcases h with rfl | rfl
  · have he : alignmentCost (6 + n) = alignmentCost n := by
      unfold alignmentCost
      rw [show (6 + n) % 6 = n % 6 by omega]
    rw [he]
    rw [show alignmentCost 6 = 0 by decide] at hm
    omega
  · rw [show alignmentCost 0 = 0 by decide] at hn
    rw [Nat.add_zero]
    omega

private theorem cell_bound {x : List ℕ} (hx : Fits x) (ha : Aligned x) :
    ∃ u v : ℤ, Above x 2 u boundary ∧ Above x 3 v boundary ∧
      margin x.length (12 * (x.length : ℤ) - 5 * units x - 6 * u - 12 * v) := by
  induction x using WellFounded.induction (measure (fun y : List ℕ => y.length)).wf with
  | h x ih =>
    by_cases he : x = []
    · subst x
      exact ⟨0 + 0, 0 + 0, at_boundary (Above.empty _) rfl, at_boundary (Above.empty _) rfl,
        .inl rfl⟩
    obtain ⟨hm, hf, hd⟩ := split_cell hx ha
    have hlen := List.length_pos_iff.mpr he
    obtain ⟨u, v, hp, ht, hu⟩ := ih (x.drop 6) (by
      change (x.drop 6).length < x.length
      rw [List.length_drop]
      omega) hf hd
    have h := List.all_eq_true.mp (List.all_eq_true.mp cellsOK (x.take 6).length
      (List.mem_range.mpr (by rw [List.length_take]; omega))) _ hm
    unfold cellOK at h
    split at h
    next b c hb hc =>
      have hb' := at_boundary (append_cell hp (.inl rfl)) hb
      have hc' := at_boundary (append_cell ht (.inr rfl)) hc
      rw [List.take_append_drop] at hb' hc'
      refine ⟨u + b, v + c, hb', hc', ?_⟩
      have split : (x.take 6).length = 6 ∨ (x.drop 6).length = 0 := by
        rw [List.length_take, List.length_drop]
        omega
      have hs := of_decide_eq_true h
      have h₀ := combine split hs hu
      have h₁ := units_append (x.take 6) (x.drop 6)
      have h₂ := List.length_append (as := x.take 6) (bs := x.drop 6)
      rw [List.take_append_drop] at h₁ h₂
      rw [← h₂] at h₀
      unfold margin at *
      omega
    next => contradiction

theorem aligned_slack {x : List ℕ} {a b c : ℕ} (hx : Fits x) (hal : Aligned x)
    (ha : Safe x 1 a) (hb : Safe x 2 b) (hc : Safe x 3 c) :
    5 * a + 6 * b + 12 * c + alignmentCost x.length = 12 * x.length ∨
    5 * a + 6 * b + 12 * c + alignmentCost x.length + 3 ≤ 12 * x.length := by
  obtain ⟨u, v, hp, ht, hw⟩ := cell_bound hx hal
  obtain ⟨y, hy, hby, _, hpy⟩ := hp.clear 0 rfl
  obtain ⟨z, hz, hcz, _, htz⟩ := ht.clear 0 rfl
  have := ha.units_le
  have := hb y hy hby
  have := hc z hz hcz
  unfold margin at hw
  by_cases h : a = units x ∧ (b : ℤ) = u ∧ (c : ℤ) = v <;> omega

/-- A weighted obstruction for every aligned list, including a partial last cell. -/
theorem aligned_weighted {x : List ℕ} {a b c : ℕ} (hx : Fits x) (hal : Aligned x)
    (ha : Safe x 1 a) (hb : Safe x 2 b) (hc : Safe x 3 c) :
    5 * a + 6 * b + 12 * c ≤ 12 * x.length := by
  have := aligned_slack hx hal ha hb hc
  omega

theorem Aligned.append {x y : List ℕ} (hx : Aligned x) (hy : Aligned y)
    (hd : x.length % 6 = 0) : Aligned (x ++ y) := by
  intro i a hi
  by_cases h : i < x.length
  · rw [List.getElem?_append_left h] at hi
    exact hx i a hi
  · rw [List.getElem?_append_right (by omega)] at hi
    obtain ⟨hp, ht⟩ := hy _ a hi
    exact ⟨fun p => by have := hp p; omega, fun p => by have := ht p; omega⟩

def gridCheck (x : List ℕ) : Bool :=
  (List.range x.length).all fun i => onGrid i (x[i]?.getD 0)

theorem gridCheck_sound {x : List ℕ} (h : gridCheck x) : Aligned x := by
  intro i a hi
  have h' := List.all_eq_true.mp h i
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).choose)
  simp only [onGrid, hi, Option.getD_some, decide_eq_true_eq] at h'
  exact h'

/-- Concatenate full cells, cells offering the outer pairs and both
triples, and cells dedicated to triples. -/
private def periodWord : List ℕ :=
  (List.replicate 12 [7,1,3,5,3,1] ++ List.replicate 9 [6,0,0,4,2,0] ++
    List.replicate 2 [4,0,0,4,0,0]).flatten

set_option maxRecDepth 2048 in
private theorem period_ok : periodWord.length = 138 ∧
    gridCheck periodWord ∧ check periodWord 72 72 72 := by decide +kernel

/-- The aligned construction meets all three thresholds with equality
in the weighted inequality. -/
theorem aligned_period (q : ℕ) :
    ∃ x : List ℕ, x.length = 138 * q ∧ Fits x ∧ Aligned x ∧
      Safe x 1 (72 * q) ∧ Safe x 2 (72 * q) ∧ Safe x 3 (72 * q) := by
  induction q with
  | zero =>
    obtain ⟨hf, hu, hp, ht⟩ := certified [] 0 0 0 (by decide)
    exact ⟨[], rfl, hf, gridCheck_sound (by decide), hu, hp, ht⟩
  | succ q ih =>
    obtain ⟨x, hlen, hx, ha, hu, hp, ht⟩ := ih
    obtain ⟨hn, hg, hk⟩ := period_ok
    obtain ⟨hf, h₁, h₂, h₃⟩ := certified _ _ _ _ hk
    rw [Nat.mul_succ, Nat.mul_succ]
    exact ⟨x ++ periodWord, by rw [List.length_append, hlen, hn], hx.append hf,
      ha.append (gridCheck_sound hg) (by omega),
      hu.append hx h₁, hp.append hx h₂, ht.append hx h₃⟩

/-- Uniform finite bounds for ordinary budgets squeeze the limiting
factor for aligned fixed lists to 23/12. -/
theorem aligned_bounds (m : ℕ) :
    (∀ x : List ℕ, Fits x → Aligned x → Safe x 1 m →
      Safe x 2 (m - 1) → Safe x 3 (m - 2) → 23 * m ≤ 12 * x.length + 30) ∧
    (∃ x : List ℕ, Fits x ∧ Aligned x ∧ Safe x 1 m ∧
      Safe x 2 (m - 1) ∧ Safe x 3 (m - 2) ∧ x.length ≤ 138 * ((m + 71) / 72)) := by
  constructor
  · intro x hx hal ha hb hc
    have := aligned_weighted hx hal ha hb hc
    omega
  · obtain ⟨x, hlen, hx, hal, hu, hp, ht⟩ := aligned_period ((m + 71) / 72)
    refine ⟨x, hx, hal, ?_, ?_, ?_, by omega⟩
    · intro y hy hb
      have := hu y hy hb
      omega
    · intro y hy hb
      have := hp y hy hb
      omega
    · intro y hy hb
      have := ht y hy hb
      omega

end ThreeSize.Fixed

module

public import ThreeSize.MixedUpper
public import ThreeSize.FixedGame
public import ThreeSize.CellExact
public import ThreeSize.Composition

/-!
## Universal safety of a mixed layout

A cut at a given physical width is unique even though a positive symbol
can occupy several positions. Consequently an insertion whose output
lies in a product family changes exactly one component. Obstructions at
the exact cell thresholds therefore give necessary residual thresholds.
-/

@[expose] public section

namespace ThreeSize

theorem Insert.width_eq {k : ℕ} {x y : List ℕ} (hk : 1 ≤ k) (h : Insert k x y) :
    width x = width y := by
  obtain ⟨l, r, rfl, rfl⟩ := h
  have hw : width [k] = k := by simp [width, max_eq_right hk]
  simp only [Fixed.w_append, Fixed.w_holes, hw]

theorem cut_unique {x y u v : List ℕ} (h : x ++ y = u ++ v) (hw : width x = width u) :
    x = u ∧ y = v := by
  have nilWidth (l : List ℕ) (h : width l = 0) : l = [] := by
    cases l with
    | nil => rfl
    | cons b t =>
      change max 1 b + width t = 0 at h
      omega
  rcases List.append_eq_append_iff.mp h with ⟨l, rfl, rfl⟩ | ⟨l, rfl, rfl⟩
  · rw [Fixed.w_append] at hw
    simp [nilWidth l (by omega)]
  · rw [Fixed.w_append] at hw
    simp [nilWidth l (by omega)]

namespace Mixed

/-- All permitted combinations of local cell words, followed by one listed word. -/
def family (F : Set (List ℕ)) (x : List ℕ) : ℕ → Set (List ℕ)
  | 0 => Fixed.boards x
  | q + 1 => product F (family F x q)

variable {m n p q k : ℕ} {F : Set (List ℕ)} {x : List ℕ}

theorem assemble (hf : Safe 17 10 10 9 F) (hx : Fixed.Fits x)
    (ha : Fixed.Safe x 1 (m - 10*q)) (hb : Fixed.Safe x 2 (m - 1 - 10*q))
    (hc : Fixed.Safe x 3 (m - 2 - 9*q)) :
    Safe (17*q + x.length) m (m - 1) (m - 2) (family F x q) := by
  have build (r : ℕ) : Safe (17*r + x.length) (10*r + (m - 10*q)) (10*r + (m - 1 - 10*q))
      (9*r + (m - 2 - 9*q)) (family F x r) := by
    induction r with
    | zero =>
      simpa [family] using (Fixed.game_iff hx).mpr ⟨ha, hb, hc⟩
    | succ r ih =>
      rw [family, Nat.mul_succ, Nat.mul_succ, Nat.mul_succ]
      simpa only [Nat.add_left_comm, Nat.add_assoc, Nat.add_comm] using hf.product ih
  exact (build q).weaken (by omega) (by omega) (by omega)

theorem block_product {G : Set (List ℕ)} {u v : List ℕ}
    (hf : Safe 17 10 10 9 F) (hk : 1 ≤ k) (hu : u ∈ F)
    (hu' : ∀ z ∈ F, ¬ Insert k u z) (hv' : ∀ z ∈ G, ¬ Insert k v z) :
    ∀ z ∈ product F G, ¬ Insert k (u ++ v) z := by
  rintro _ ⟨s, hs, t, ht, rfl⟩ hin
  have hw : width u = width s := (hf.size hu).trans (hf.size hs).symm
  rcases hin.cut with ⟨r, he, hi⟩ | ⟨r, he, hi⟩
  · have hu := (cut_unique he (hw.trans (hi.width_eq hk).symm)).1
    exact hu' s hs (hu.symm ▸ hi)
  · have hv := (cut_unique he hw).2
    exact hv' t ht (hv.symm ▸ hi)

theorem block_family {v : List ℕ} (hf : Safe 17 10 10 9 F) (hk : 1 ≤ k)
    (hblock : ∃ u ∈ F, load u = threshold 10 10 9 k ∧ ∀ z ∈ F, ¬ Insert k u z)
    (hv : v ∈ Fixed.boards x) (hv' : ∀ z ∈ Fixed.boards x, ¬ Insert k v z) (q : ℕ) :
    ∃ y ∈ family F x q, load y = threshold 10 10 9 k * q + load v ∧
      ∀ z ∈ family F x q, ¬ Insert k y z := by
  induction q with
  | zero => exact ⟨v, hv, by simp, hv'⟩
  | succ q ih =>
    obtain ⟨u, hu, he, hu'⟩ := hblock
    obtain ⟨w, hw, he', hw'⟩ := ih
    refine ⟨u ++ w, ⟨u, hu, w, hw, rfl⟩, ?_, block_product hf hk hu hu' hw'⟩
    rw [show load (u ++ w) = load u + load w by simp [load], he, he', Nat.mul_succ]
    omega

theorem residual (hf : Safe 17 10 10 9 F) (hx : Fixed.Fits x)
    (h : Safe n m (m - 1) (m - 2) (family F x q))
    (hk : 1 ≤ k) (hk' : k ≤ 3)
    (hblock : ∃ u ∈ F, load u = threshold 10 10 9 k ∧ ∀ z ∈ F, ¬ Insert k u z) :
    Fixed.Safe x k (threshold m (m - 1) (m - 2) k - threshold 10 10 9 k * q) := by
  apply Fixed.mandatory hx _ hk hk'
  intro v hv hload
  by_contra! hn
  obtain ⟨w, hw, he, hw'⟩ := block_family hf hk hblock hv hn q
  obtain ⟨z, hz, hi⟩ := h.place hk hk' hw (by omega)
  exact hw' z hz hi

theorem family_iff (hf : Safe 17 10 10 9 F)
    (hblock : ∀ k, 1 ≤ k → k ≤ 3 →
      ∃ u ∈ F, load u = threshold 10 10 9 k ∧ ∀ z ∈ F, ¬ Insert k u z) :
    Mixed m p n ↔ ∃ q x, q ≤ p ∧ 17*q + x.length = n ∧ Fixed.Fits x ∧
      Safe n m (m - 1) (m - 2) (family F x q) := by
  constructor
  · rintro ⟨q, x, hq, rfl, hx, ha, hb, hc⟩
    exact ⟨q, x, hq, rfl, hx, assemble hf hx ha hb hc⟩
  · rintro ⟨q, x, hq, hn, hx, h⟩
    exact ⟨q, x, hq, hn, hx,
      residual hf hx h (by decide) (by decide) (hblock 1 (by decide) (by decide)),
      residual hf hx h (by decide) (by decide) (hblock 2 (by decide) (by decide)),
      residual hf hx h (by decide) (by decide) (hblock 3 (by decide) (by decide))⟩

/-- The arithmetic profile test is exact for all combinations of legal
width-17 cell placements and free listed starts. -/
theorem game_iff : Mixed m p n ↔ ∃ q x, q ≤ p ∧ 17*q + x.length = n ∧ Fixed.Fits x ∧
    Safe n m (m - 1) (m - 2) (family Cell.boards x q) :=
  family_iff Cell.guarantees Cell.blocked

theorem game_optimal (m p : ℕ) :
    IsLeast {n | ∃ q x, q ≤ p ∧ 17*q + x.length = n ∧ Fixed.Fits x ∧
      Safe n m (m - 1) (m - 2) (family Cell.boards x q)}
      (mixedLower m p + (extra m p).toNat) := by
  simpa only [← game_iff] using mixed_optimal m p

end Mixed
end ThreeSize

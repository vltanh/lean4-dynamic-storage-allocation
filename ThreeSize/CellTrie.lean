module

public import ThreeSize.Defs

/-!
# Certificates for finite placement policies

A trie represents a set of board words. Inclusion of child languages
checks deletion. For insertion, form the language of words admitting a
legal extension and bound the minimum load in the language difference.
-/

@[expose] public section

namespace ThreeSize.Cell

/-- Branches read a single hole, unit, pair or triple. -/
inductive Trie
  | dead
  | final
  | br (h u p t : Trie)

open Trie

def child (d : Trie) (b : ℕ) : Trie :=
  match d, b with
  | br h _ _ _, 0 => h
  | br _ u _ _, 1 => u
  | br _ _ p _, 2 => p
  | br _ _ _ t, 3 => t
  | _, _ => dead

def Accepts (d : Trie) : List ℕ → Prop
  | [] => d = final
  | b :: x => Accepts (child d b) x

@[simp] theorem dead_reject (x : List ℕ) : ¬ Accepts dead x := by
  induction x with
  | nil => simp [Accepts]
  | cons b x ih => simpa [Accepts, child] using ih

@[simp] theorem final_accepts (x : List ℕ) : Accepts final x ↔ x = [] := by
  cases x <;> simp [Accepts, child]

def sub : Trie → Trie → Bool
  | dead, _ => true
  | final, final => true
  | br h u p t, br h' u' p' t' => sub h h' && sub u u' && sub p p' && sub t t'
  | _, _ => false

theorem sub_sound {d e : Trie} (hs : sub d e = true) {x : List ℕ} (hx : Accepts d x) :
    Accepts e x := by
  induction d generalizing e x with
  | dead => exact (dead_reject _ hx).elim
  | final => cases e <;> simp [sub] at hs; exact hx
  | br h u p t ih iu ip it =>
    cases e <;> simp [sub] at hs
    obtain ⟨⟨⟨sh, su⟩, sp⟩, st⟩ := hs
    cases x with
    | nil => simp [Accepts] at hx
    | cons b x =>
      match b with
      | 0 => exact ih sh hx
      | 1 => exact iu su hx
      | 2 => exact ip sp hx
      | 3 => exact it st hx
      | _ + 4 => simp [Accepts, child] at hx

/-- Replacing a child symbol with that many holes preserves acceptance. -/
def closed : Trie → Bool
  | br h u p t => sub u h && sub p (child h 0) && sub t (child (child h 0) 0) &&
      closed h && closed u && closed p && closed t
  | _ => true

theorem closed_sound {d : Trie} (hc : closed d = true) {k : ℕ}
    (lo : 1 ≤ k) (hi : k ≤ 3) {x y : List ℕ} (hins : Insert k x y)
    (hy : Accepts d y) : Accepts d x := by
  obtain ⟨l, r, rfl, rfl⟩ := hins
  induction l generalizing d with
  | nil =>
    cases d with
    | dead | final => simp at hy
    | br h u p t =>
      simp [closed] at hc
      have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl
      · exact sub_sound hc.1.1.1.1.1.1 (x := r) hy
      · exact sub_sound hc.1.1.1.1.1.2 (x := r) hy
      · exact sub_sound hc.1.1.1.1.2 (x := r) hy
  | cons b l ih =>
    have step : closed (child d b) = true := by
      cases d with
      | dead | final => simp [child, closed]
      | br h u p t =>
        simp [closed] at hc
        match b with
        | 0 => exact hc.1.1.1.2
        | 1 => exact hc.1.1.2
        | 2 => exact hc.1.2
        | 3 => exact hc.2
        | _ + 4 => rfl
    exact ih step hy

/-- Unite equal-width languages. On a terminal mismatch use only the empty word. -/
def join : Trie → Trie → Trie
  | br h u p t, br h' u' p' t' => br (join h h') (join u u') (join p p') (join t t')
  | dead, y => y
  | _, final => final
  | x, _ => x

theorem join_sound {d e : Trie} {x : List ℕ} (hx : Accepts (join d e) x) :
    Accepts d x ∨ Accepts e x := by
  induction d generalizing e x with
  | dead => exact .inr (by simpa [join] using hx)
  | final => cases e <;> simp [join] at hx <;> simp [hx, Accepts]
  | br h u p t ih iu ip it =>
    cases e with
    | dead => exact .inl hx
    | final => exact .inr hx
    | br h' u' p' t' =>
      cases x with
      | nil => simp [join, Accepts] at hx
      | cons b x =>
        match b with
        | 0 => exact ih (e := h') (x := x) hx
        | 1 => exact iu (e := u') (x := x) hx
        | 2 => exact ip (e := p') (x := x) hx
        | 3 => exact it (e := t') (x := x) hx
        | _ + 4 => simp [join, Accepts, child] at hx

def extra (k : ℕ) (u p t : Trie) : Trie :=
  match k with
  | 1 => u
  | 2 => br p dead dead dead
  | _ => br (br t dead dead dead) dead dead dead

private theorem skipHole {p : Trie} {x : List ℕ} (hx : Accepts (br p dead dead dead) x) :
    ∃ t, x = 0 :: t ∧ Accepts p t := by
  cases x with
  | nil => simp [Accepts] at hx
  | cons b x =>
    match b with
    | 0 => exact ⟨x, rfl, hx⟩
    | 1 | 2 | 3 | _ + 4 => simp [Accepts, child] at hx

private theorem extra_sound {k : ℕ} (lo : 1 ≤ k) (hi : k ≤ 3)
    {u p t : Trie} (h : Trie) {x : List ℕ} (hx : Accepts (extra k u p t) x) :
    ∃ y, Insert k (0 :: x) y ∧ Accepts (br h u p t) y := by
  have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl
  · exact ⟨1 :: x, ⟨[], x, rfl, rfl⟩, hx⟩
  · obtain ⟨r, rfl, hr⟩ := skipHole (p := p) hx
    exact ⟨2 :: r, ⟨[], r, rfl, rfl⟩, hr⟩
  · obtain ⟨r, rfl, hr⟩ := skipHole (p := br t dead dead dead) hx
    obtain ⟨s, rfl, hs⟩ := skipHole hr
    exact ⟨3 :: s, ⟨[], s, rfl, rfl⟩, hs⟩

/-- Words admitting a size-`k` insertion. At a hole, try the first position or continue. -/
def pre (k : ℕ) : Trie → Trie
  | dead => dead
  | final => dead
  | br h u p t => br (join (pre k h) (extra k u p t)) (pre k u) (pre k p) (pre k t)

theorem pre_sound {k : ℕ} (lo : 1 ≤ k) (hi : k ≤ 3)
    {d : Trie} {x : List ℕ} (hx : Accepts (pre k d) x) :
    ∃ y, Insert k x y ∧ Accepts d y := by
  induction d generalizing x with
  | dead | final => simp [pre] at hx
  | br h u p t ih iu ip it =>
    cases x with
    | nil => simp [pre, Accepts] at hx
    | cons b x =>
      have step : (∃ y, Insert k x y ∧ Accepts (child (br h u p t) b) y) →
          ∃ y, Insert k (b :: x) y ∧ Accepts (br h u p t) y := by
        rintro ⟨y, ⟨l, r, rfl, rfl⟩, hy⟩
        exact ⟨b :: (l ++ [k] ++ r), ⟨b :: l, r, rfl, rfl⟩, hy⟩
      match b with
      | 0 =>
        change Accepts (join (pre k h) (extra k u p t)) x at hx
        rcases join_sound hx with hs | he
        · exact step (ih hs)
        · exact extra_sound lo hi h he
      | 1 => exact step (iu (x := x) hx)
      | 2 => exact step (ip (x := x) hx)
      | 3 => exact step (it (x := x) hx)
      | _ + 4 => simp [pre, Accepts, child] at hx

/-- Lower bound on the load in the language difference. The empty minimum is capped. -/
def cost : Trie → Trie → ℕ
  | dead, _ => 100
  | final, final => 100
  | final, _ => 0
  | br h u p t, br h' u' p' t' => min (min (cost h h') (cost u u' + 1))
      (min (cost p p' + 2) (cost t t' + 3))
  | br h u p t, _ => min (min (cost h dead) (cost u dead + 1))
      (min (cost p dead + 2) (cost t dead + 3))

theorem cost_sound {d e : Trie} {x : List ℕ} (hx : Accepts d x) (he : ¬ Accepts e x) :
    cost d e ≤ load x := by
  induction d generalizing e x with
  | dead => exact (dead_reject _ hx).elim
  | final =>
    rw [final_accepts] at hx
    subst x
    cases e <;> simp [cost] at he ⊢
  | br h u p t ih iu ip it =>
    have eq : cost (br h u p t) e =
        min (min (cost h (child e 0)) (cost u (child e 1) + 1))
          (min (cost p (child e 2) + 2) (cost t (child e 3) + 3)) := by
      cases e <;> rfl
    rw [eq]
    cases x with
    | nil => simp [Accepts] at hx
    | cons b x =>
      rw [Accepts] at he
      rw [show load (b :: x) = b + load x by simp [load]]
      match b with
      | 0 => have ht := ih hx he; omega
      | 1 => have ht := iu hx he; omega
      | 2 => have ht := ip hx he; omega
      | 3 => have ht := it hx he; omega
      | _ + 4 => simp [Accepts, child] at hx

private theorem preserve {k : ℕ} (lo : 1 ≤ k) {x y : List ℕ} (hi : Insert k x y) :
    width x = width y := by
  obtain ⟨l, r, rfl, rfl⟩ := hi
  simp [width, List.map_replicate, max_eq_right lo]

/-- The root language intersected with the width restriction is a safe family. -/
theorem safe {n a b c : ℕ} (d : Trie) (empty : Accepts d (List.replicate n 0))
    (hc : closed d = true)
    (h₁ : a ≤ cost d (pre 1 d)) (h₂ : b ≤ cost d (pre 2 d)) (h₃ : c ≤ cost d (pre 3 d)) :
    Safe n a b c {x | width x = n ∧ Accepts d x} := by
  refine ⟨⟨?_, empty⟩, fun h => h.1, ?_, ?_⟩
  · simp [width, List.map_replicate]
  · intro k x y lo hi hy hx
    exact ⟨(preserve lo hx).trans hy.1, closed_sound hc lo hi hx hy.2⟩
  · intro k x lo hi hx hl
    have hk : threshold a b c k ≤ cost d (pre k d) := by
      have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl
      · exact h₁
      · exact h₂
      · exact h₃
    have hp : Accepts (pre k d) x := by
      by_contra h
      exact (not_le_of_gt (lt_of_lt_of_le hl hk)) (cost_sound hx.2 h)
    obtain ⟨y, hins, hy⟩ := pre_sound lo hi hp
    exact ⟨y, ⟨(preserve lo hins).symm.trans hx.1, hy⟩, hins⟩

end ThreeSize.Cell

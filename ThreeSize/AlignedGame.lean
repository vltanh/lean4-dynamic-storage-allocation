module

public import ThreeSize.AlignedGameDefs
public import ThreeSize.AlignedOptimal
public import ThreeSize.FixedGame
public import ThreeSize.Lower

/-!
# Adaptive aligned allocation

Unit survivors are chosen in each six-position cell before any pairs
arrive. The second deletion can depend on the pair placements. Aligned
refills split across cell boundaries even if the allocator depends on
the whole board.
-/

@[expose] public section

namespace ThreeSize

theorem Fixed.aligned_feasible {x : List ℕ} {a b c : ℕ} (hx : Fixed.Fits x)
    (hal : Fixed.Aligned x) (ha : Fixed.Safe x 1 a) (hb : Fixed.Safe x 2 b)
    (hc : Fixed.Safe x 3 c) : AlignedFeasible x.length a b c := by
  have h := (Fixed.game_iff hx).mpr ⟨ha, hb, hc⟩
  refine ⟨_, h, ?_⟩
  intro k w hk hk' hw hl
  obtain ⟨z, hz, l, r, he, rfl⟩ := h.place hk hk' hw hl
  refine ⟨_, hz, l, r, ?_, he, rfl⟩
  obtain ⟨d, hd, hp⟩ := ((Fixed.Listed.block_iff hk hk').mp hz.2).1.2
  have ha' := hal _ _ hd
  rcases show k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl | rfl | rfl
  · omega
  · exact ha'.1 hp
  · exact ha'.2 hp

namespace Grid

open Fixed (w_append w_holes)

variable {x y z u v : List ℕ} {k : ℕ}

inductive Refill (k : ℕ) : List ℕ → List ℕ → Prop
  | stop (x : List ℕ) : Refill k x x
  | step {x y z : List ℕ} : AlignedInsert k x y → Refill k y z → Refill k x z

private theorem ins_width (hk : 1 ≤ k) (h : AlignedInsert k x y) : width y = width x := by
  obtain ⟨l, r, _, rfl, rfl⟩ := h
  have hw : width [k] = k := by simp [width, max_eq_right hk]
  simp only [w_append, w_holes, hw]

private theorem ins_load (h : AlignedInsert k x y) : load y = load x + k := by
  obtain ⟨l, r, _, rfl, rfl⟩ := h
  simp [load]
  omega

private theorem cut (hk : k = 2 ∨ k = 3) (hw : width u = 6)
    (h : AlignedInsert k (u ++ v) z) :
    (∃ y, z = y ++ v ∧ AlignedInsert k u y) ∨
    (∃ y, z = u ++ y ∧ AlignedInsert k v y) := by
  obtain ⟨l, r, hg, he, rfl⟩ := h
  rw [List.append_assoc] at he
  rcases List.append_eq_append_iff.mp he with ⟨p, hl, hv⟩ | ⟨p, hu, hr⟩
  · subst l v
    rw [w_append, hw] at hg
    exact .inr ⟨p ++ [k] ++ r, by simp, p, r, by rcases hk with rfl | rfl <;> omega,
      by simp, rfl⟩
  · subst u
    rw [w_append] at hw
    by_cases hp : p = []
    · subst p
      simp only [List.nil_append] at hr
      subst v
      exact .inr ⟨[k] ++ r, by simp, [], r, by simp [width], by simp, by simp⟩
    have hpos : 0 < width p := by
      cases p with
      | nil => contradiction
      | cons a p => simp [width]; omega
    have hpk : k ≤ width p := by rcases hk with rfl | rfl <;> omega
    rcases List.append_eq_append_iff.mp hr.symm with ⟨q, hq, hv⟩ | ⟨q, hq, hv⟩
    · have hlen := congrArg width hq
      rw [w_holes, w_append] at hlen
      have hq' : q = [] := by
        cases q with
        | nil => rfl
        | cons a q =>
          have : width (a :: q) = max 1 a + width q := rfl
          omega
      subst q
      simp only [List.append_nil, List.nil_append] at hq hv
      subst p v
      exact .inl ⟨l ++ [k], rfl, l, [], hg, by simp, by simp⟩
    · subst p r
      exact .inl ⟨l ++ [k] ++ q, by simp, l, q, hg, by simp, rfl⟩

theorem Refill.split (hk : k = 2 ∨ k = 3) (hw : width u = 6)
    (h : Refill k (u ++ v) z) :
    ∃ a b, z = a ++ b ∧ Refill k u a ∧ Refill k v b := by
  generalize hx : u ++ v = x at h
  induction h generalizing u v with
  | stop x => exact ⟨_, _, hx.symm, .stop _, .stop _⟩
  | step hi _ ih =>
    rw [← hx] at hi
    rcases cut hk hw hi with ⟨y, he, hy⟩ | ⟨y, he, hy⟩
    · obtain ⟨a, b, h, ha, hb⟩ := ih ((ins_width (by omega) hy).trans hw) he.symm
      exact ⟨a, b, h, .step hy ha, hb⟩
    · obtain ⟨a, b, h, ha, hb⟩ := ih hw he.symm
      exact ⟨a, b, h, ha, .step hy hb⟩

def Plan (u : List ℕ) : Prop :=
  ∃ s, Reduces u s ∧ ∀ x, Refill 2 s x → ∃ y, Reduces x y ∧
    ∀ z, Refill 3 y z → 5 * load u + 6 * load x + 12 * load z ≤ 12 * width u

private theorem reduced_width (h : Reduces x y) : width y = width x := by
  induction h with
  | nil => rfl
  | keep _ _ ih => simp [width] at ih ⊢; omega
  | drop lo _ _ ih =>
    rw [w_append, w_holes, ih]
    simp [width, max_eq_right lo]

private theorem refill_width (hk : 1 ≤ k) (h : Refill k x y) : width y = width x := by
  induction h with
  | stop => rfl
  | step hi _ ih => exact ih.trans (ins_width hk hi)

theorem Plan.append (hw : width u = 6) (hu : Plan u) (hv : Plan v) : Plan (u ++ v) := by
  obtain ⟨s, hs, h⟩ := hu
  obtain ⟨t, ht, g⟩ := hv
  refine ⟨_, hs.append ht, ?_⟩
  intro x hx
  have hs' := (reduced_width hs).trans hw
  obtain ⟨a, b, rfl, ha, hb⟩ := hx.split (.inl rfl) hs'
  obtain ⟨c, hc, h⟩ := h a ha
  obtain ⟨d, hd, g⟩ := g b hb
  refine ⟨_, hc.append hd, ?_⟩
  intro z hz
  have hc' := (reduced_width hc).trans ((refill_width (by decide) ha).trans hs')
  obtain ⟨e, f, rfl, he, hf⟩ := hz.split (.inr rfl) hc'
  have he' := h e he
  have hf' := g f hf
  simp [load, w_append] at he' hf' ⊢
  omega

private def deletions : List ℕ → List (List ℕ)
  | [] => [[]]
  | b :: x =>
    let ys := deletions x
    (ys.map (b :: ·)) ++
      (if 1 ≤ b ∧ b ≤ 3 then ys.map (List.replicate b 0 ++ ·) else [])

private theorem deletion_sound (h : y ∈ deletions x) : Reduces x y := by
  induction x generalizing y with
  | nil =>
    simp [deletions] at h
    subst y
    exact .nil
  | cons b x ih =>
    rw [deletions] at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
      exact .keep b (ih ht)
    · split at h
      next hb =>
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
        exact .drop hb.1 hb.2 (ih ht)
      next => contradiction

private def starts (k : ℕ) (x : List ℕ) : List (List ℕ) :=
  ((List.range x.length).filter fun i =>
    decide (width (x.take i) % k = 0 ∧
      (x.drop i).take k = List.replicate k 0)).map
      fun i => x.take i ++ [k] ++ (x.drop i).drop k

private theorem starts_complete (hk : 1 ≤ k) (h : AlignedInsert k x y) : y ∈ starts k x := by
  obtain ⟨l, r, hg, rfl, rfl⟩ := h
  rw [List.append_assoc]
  refine List.mem_map.mpr ⟨l.length, List.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [List.mem_range]
    simp
    omega
  · simp only [List.take_left, List.drop_left, List.take_left' (List.length_replicate ..),
      decide_eq_true_eq, hg, and_self]
  · simp only [List.take_left, List.drop_left, List.drop_left' (List.length_replicate ..)]

private def outcomes (k : ℕ) (x : List ℕ) : ℕ → List (List ℕ)
  | 0 => [x]
  | fuel + 1 => x :: (starts k x).flatMap fun y => outcomes k y fuel

private theorem outcomes_complete (hk : 1 ≤ k) (h : Refill k x y) {fuel : ℕ}
    (hf : load y ≤ load x + fuel) : y ∈ outcomes k x fuel := by
  induction h generalizing fuel with
  | stop x => cases fuel <;> simp [outcomes]
  | @step x y z hi h ih =>
    have hm : load y ≤ load z := by
      clear ih hf hi
      induction h with
      | stop => exact le_rfl
      | step hi _ ih => have := ins_load hi; omega
    have hxy := ins_load hi
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [outcomes]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨y, starts_complete hk hi,
        ih (by omega)⟩)

private theorem load_width (x : List ℕ) : load x ≤ width x := by
  induction x with
  | nil => exact le_rfl
  | cons b x ih => exact Nat.add_le_add (Nat.le_max_right 1 b) ih

private def cellTest (u : List ℕ) : Bool :=
  (deletions u).any fun s => (outcomes 2 s 6).all fun x =>
    (deletions x).any fun y => (outcomes 3 y 6).all fun z =>
      decide (5 * load u + 6 * load x + 12 * load z ≤ 12 * width u)

private theorem cell_sound (hw : width u ≤ 6) (h : cellTest u) : Plan u := by
  obtain ⟨s, hs, h⟩ := List.any_eq_true.mp h
  have hr := deletion_sound hs
  refine ⟨s, hr, ?_⟩
  intro x hx
  have hw' := (refill_width (by decide) hx).trans (reduced_width hr)
  have hx' := outcomes_complete (fuel := 6) (by decide) hx (by have := load_width x; omega)
  obtain ⟨y, hy, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp h x hx')
  have ht := deletion_sound hy
  refine ⟨y, ht, ?_⟩
  intro z hz
  have hw'' := (refill_width (by decide) hz).trans (reduced_width ht)
  have hz' := outcomes_complete (fuel := 6) (by decide) hz (by have := load_width z; omega)
  exact of_decide_eq_true (List.all_eq_true.mp h z hz')

private def unitWords : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (List.range 2).flatMap fun b => (unitWords n).map (b :: ·)

private theorem unitWords_complete (h : ∀ b ∈ u, b ≤ 1) :
    u ∈ unitWords u.length ∧ width u = u.length := by
  induction u with
  | nil => exact ⟨by simp [unitWords], rfl⟩
  | cons b x ih =>
    obtain ⟨hb, hx⟩ := List.forall_mem_cons.mp h
    obtain ⟨hm, hw⟩ := ih hx
    rw [List.length_cons, unitWords]
    refine ⟨List.mem_flatMap.mpr ⟨b, List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨x, hm, rfl⟩⟩, ?_⟩
    simp [width, max_eq_left hb] at hw ⊢
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem cells : (List.range 7).all (fun n => (unitWords n).all cellTest) = true := by
  decide +kernel

theorem strategy (hu : ∀ b ∈ u, b ≤ 1) : Plan u := by
  induction u using WellFounded.induction (measure (fun x : List ℕ => x.length)).wf with
  | h u ih =>
    obtain ⟨hm, hw⟩ := unitWords_complete (u := u.take 6)
      (fun b hb => hu b (List.mem_of_mem_take hb))
    have hle : (u.take 6).length < 7 := by rw [List.length_take]; omega
    have hp := cell_sound (by omega : width (u.take 6) ≤ 6)
      (List.all_eq_true.mp (List.all_eq_true.mp cells _ (List.mem_range.mpr hle)) _ hm)
    by_cases hs : u.length ≤ 6
    · rwa [List.take_of_length_le hs] at hp
    have ht := ih (u.drop 6) (by change (u.drop 6).length < u.length; simp; omega)
      (fun b hb => hu b (List.mem_of_mem_drop hb))
    have ha := Plan.append (by rw [hw, List.length_take]; omega) hp ht
    rwa [List.take_append_drop] at ha

private theorem fill {a b c : ℕ} {F : Set (List ℕ)}
    (ha : ∀ {k x}, 1 ≤ k → k ≤ 3 → x ∈ F → load x < threshold a b c k →
      ∃ y ∈ F, AlignedInsert k x y)
    (lo : 1 ≤ k) (hi : k ≤ 3) (hx : x ∈ F) :
    ∃ y ∈ F, Refill k x y ∧ threshold a b c k ≤ load y := by
  suffices ∀ d : ℕ, threshold a b c k ≤ load x + d →
      ∃ y ∈ F, Refill k x y ∧ threshold a b c k ≤ load y from
    this (threshold a b c k) (by omega)
  intro d
  induction d generalizing x with
  | zero => exact fun h => ⟨x, hx, .stop _, by omega⟩
  | succ d ih =>
    intro hd
    by_cases hl : load x < threshold a b c k
    · obtain ⟨y, hy, hxy⟩ := ha lo hi hx hl
      obtain ⟨z, hz, hfill, ht⟩ := ih hy (by rw [ins_load hxy]; omega)
      exact ⟨z, hz, .step hxy hfill, ht⟩
    · exact ⟨x, hx, .stop _, by omega⟩

end Grid

/-- The aligned obstruction holds even if a placement decision takes
account of every previous request and release. -/
theorem aligned_profile {n a b c : ℕ} (h : AlignedFeasible n a b c) :
    5*a + 6*b + 12*c ≤ 12*n := by
  obtain ⟨F, h, ha⟩ := h
  obtain ⟨u, hu, hb, h₁⟩ := h.units
  obtain ⟨s, hs, hplan⟩ := Grid.strategy hb
  obtain ⟨x, hx, hfill, h₂⟩ :=
    Grid.fill ha (k := 2) (by decide) (by decide) (h.reduce hs hu)
  obtain ⟨y, hy, hfinal⟩ := hplan x hfill
  obtain ⟨z, _, hfill', h₃⟩ :=
    Grid.fill ha (k := 3) (by decide) (by decide) (h.reduce hy hx)
  have hw := hfinal z hfill'
  rw [h.size hu] at hw
  change b ≤ load x at h₂
  change c ≤ load z at h₃
  omega

/-- The fixed aligned construction is within one position of the lower
bound for every adaptive aligned policy. -/
theorem aligned_game (m : ℕ) :
    AlignedFeasible (Fixed.alignedOptimum m) m (m-1) (m-2) ∧
    ∀ n, AlignedFeasible n m (m-1) (m-2) →
      23*m ≤ 12*n + 30 ∧ Fixed.alignedOptimum m ≤ n+1 := by
  obtain ⟨x, he, hx, hal, ha, hb, hc⟩ := Fixed.aligned_construction m
  exact ⟨he ▸ Fixed.aligned_feasible hx hal ha hb hc, fun n hn => by
    have := aligned_profile hn
    simp only [Fixed.alignedOptimum]
    split <;> omega⟩

end ThreeSize

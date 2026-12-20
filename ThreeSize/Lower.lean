module

public import ThreeSize.SurvivorsTable

/-!
# Lower bounds for arbitrary threshold profiles

The requester fills with units, selects survivors, fills with pairs, releases
again, and fills with triples. Inserting a triple splits a free run without
decreasing the sum of the gap residues.
-/

@[expose] public section

namespace ThreeSize

variable {n a b c : ℕ} {F : Set (List ℕ)}

theorem Safe.reduce (h : Safe n a b c F) {x y : List ℕ} (hr : Reduces x y) (hx : x ∈ F) :
    y ∈ F := by
  suffices ∀ p : List ℕ, p ++ x ∈ F → p ++ y ∈ F by simpa using this [] hx
  clear hx
  induction hr with
  | nil => exact fun _ h => h
  | keep k _ ih =>
    intro p hp
    simpa using ih (p ++ [k]) (by simpa using hp)
  | @drop t s k lo hi _ ih =>
    intro p hp
    have hs : p ++ k :: s ∈ F := by simpa using ih (p ++ [k]) (by simpa using hp)
    exact h.release lo hi hs ⟨p, s, by simp, by simp⟩

theorem Reduces.bounded {x y : List ℕ} {k : ℕ}
    (hr : Reduces x y) (hx : ∀ b ∈ x, b ≤ k) : ∀ b ∈ y, b ≤ k := by
  induction hr with
  | nil => simp
  | keep _ _ ih =>
    rw [List.forall_mem_cons] at hx ⊢
    exact ⟨hx.1, ih hx.2⟩
  | drop _ _ _ ih =>
    rw [List.forall_mem_cons] at hx
    refine List.forall_mem_append.mpr ⟨?_, ih hx.2⟩
    intro b hb
    rw [(List.mem_replicate.mp hb).2]
    exact Nat.zero_le _

private theorem gap_split (x : List ℕ) (m j : ℕ) :
    residueAux x (m + j) ≤ residueAux x m + ↑(j % 3) := by
  induction x generalizing m with
  | nil => simp [residueAux]; omega
  | cons b xs ih =>
    cases b with
    | zero =>
      simp only [residueAux]
      rw [show m + j + 1 = m + 1 + j by omega]
      exact ih (m + 1)
    | succ b => simp only [residueAux]; omega

/-- Occupied positions and the residues of free gaps fit in the arena. -/
theorem residue_fits (x : List ℕ) : (load x : ℤ) + residue x 0 ≤ width x := by
  suffices ∀ t : List ℕ, ∀ j : ℕ, (load t : ℤ) + residueAux t j ≤ width t + (j : ℤ) by
    simpa [load, width, residue, List.map_reverse] using this x.reverse 0
  intro t j
  induction t generalizing j with
  | nil => simp [load, width, residueAux]; omega
  | cons b xs ih =>
    cases b with
    | zero =>
      have ht := ih (j + 1)
      simp [load, width, residueAux] at ht ⊢
      omega
    | succ b =>
      have ht := ih 0
      simp [load, width, residueAux] at ht ⊢
      omega

theorem Insert.residue_mono {x y : List ℕ} (h : Insert 3 x y) : residue x 0 ≤ residue y 0 := by
  obtain ⟨l, r, rfl, rfl⟩ := h
  simp only [residue, List.reverse_append]
  suffices ∀ t : List ℕ, ∀ j : ℕ,
      residueAux (t ++ (List.replicate 3 0).reverse ++ l.reverse) j ≤
        residueAux (t ++ [3] ++ l.reverse) j by
    simpa using this r.reverse 0
  intro t j
  induction t generalizing j with
  | nil =>
    have hgap := gap_split l.reverse 0 (j + 3)
    simpa [residueAux, List.replicate_succ, Nat.add_mod_right] using hgap
  | cons b t ih =>
    cases b with
    | zero => simpa [residueAux] using ih (j + 1)
    | succ b => simpa [residueAux] using ih 0

/-- Fill with a single size, preserving an invariant across all possible placements. -/
theorem Safe.fill (h : Safe n a b c F) {k : ℕ} (lo : 1 ≤ k) (hi : k ≤ 3)
    {P : List ℕ → Prop} (step : ∀ {x y}, Insert k x y → P x → P y)
    {x : List ℕ} (hx : x ∈ F) (hp : P x) :
    ∃ y ∈ F, P y ∧ threshold a b c k ≤ load y := by
  suffices ∀ d : ℕ, threshold a b c k ≤ load x + d →
      ∃ y ∈ F, P y ∧ threshold a b c k ≤ load y from this (threshold a b c k) (by omega)
  intro d
  induction d generalizing x with
  | zero => exact fun h0 => ⟨x, hx, hp, by omega⟩
  | succ d ih =>
    intro hd
    by_cases hc : load x < threshold a b c k
    · obtain ⟨y, hy, hins⟩ := h.place lo hi hx hc
      apply ih hy (step hins hp)
      obtain ⟨l, r, rfl, rfl⟩ := hins
      simp [load] at hd ⊢
      omega
    · exact ⟨x, hx, hp, by omega⟩

theorem Safe.units (h : Safe n a b c F) :
    ∃ u ∈ F, (∀ k ∈ u, k ≤ 1) ∧ a ≤ load u := by
  let P (w : List ℕ) := ∀ k ∈ w, k ≤ 1
  have step : ∀ {x y}, Insert 1 x y → P x → P y := by
    rintro x y ⟨l, r, rfl, rfl⟩ hp
    simp [P, List.forall_mem_append] at hp ⊢
    exact hp
  have hp : P (List.replicate n 0) := by
    intro k hk
    rw [(List.mem_replicate.mp hk).2]
    decide
  exact h.fill (by decide) (by decide) step h.empty hp

theorem Safe.pairs (h : Safe n a b c F) {s : List ℕ}
    (hs : s ∈ F) (hu : ∀ k ∈ s, k ≤ 1) :
    ∃ x ∈ F, ((∀ k ∈ x, k ≤ 2) ∧ pairBase x = s) ∧ b ≤ load x := by
  let P (w : List ℕ) := (∀ k ∈ w, k ≤ 2) ∧ pairBase w = s
  have step : ∀ {x y}, Insert 2 x y → P x → P y := by
    rintro x y ⟨l, r, rfl, rfl⟩ hp
    simp [P, pairBase, List.replicate_succ] at hp ⊢
    refine ⟨?_, hp.2⟩
    rintro k (hk | rfl | hk)
    · exact hp.1 _ (.inl hk)
    · exact le_rfl
    · exact hp.1 _ (.inr (.inr hk))
  have hp : P s := by
    refine ⟨fun k hk => Nat.le_trans (hu k hk) (by decide), ?_⟩
    clear hs step
    induction s with
    | nil => rfl
    | cons k t ih =>
      rw [List.forall_mem_cons] at hu
      have hk : k ≠ 2 := by omega
      simpa [pairBase, hk] using ih hu.2
  exact h.fill (by decide) (by decide) step hs hp

theorem Safe.triples (h : Safe n a b c F) {y : List ℕ} (hy : y ∈ F) :
    (c : ℤ) + residue y 0 ≤ n := by
  obtain ⟨z, hz, hres, hc⟩ := h.fill (k := 3) (by decide) (by decide)
    (P := fun x => residue y 0 ≤ residue x 0)
    (fun hins hx => le_trans hx hins.residue_mono) hy le_rfl
  have fit := residue_fits z
  rw [h.size hz] at fit
  change c ≤ load z at hc
  omega

/-- **Proposition 4.1** (`prop:width`). The thresholds need not be ordered. -/
theorem profile_lower (h : Feasible n a b c) : 2 * a + b + 4 * c ≤ 4 * n := by
  obtain ⟨_, h⟩ := h
  obtain ⟨u, hu, hb, ha⟩ := h.units
  obtain ⟨s, hs, hplan⟩ := survivors hb
  obtain ⟨x, hx, ⟨hx', hbase⟩, hb'⟩ := h.pairs (h.reduce hs hu) (hs.bounded hb)
  obtain ⟨y, hy, hres⟩ := hplan x hx' hbase
  have fit := h.triples (h.reduce hy hx)
  omega

end ThreeSize

module

public import HexWind.Boundary
public import HexWind.Sym

/-!
# Cutting a walk that reaches the top row

A walk in `trap (T + 1) L` that leaves through the bottom and is not a walk in `trap T L` visits row
`T + 1`. It first reaches that row at an odd vertex and moves on to an even vertex `w j` of the same
row. Cutting there gives two bridges of the strip of rows `0, …, T + 1`:
* `w 0, …, w j`, followed by the vertex above `w j`;
* `w (m+1), w m, …, w j`, followed by the vertex above `w j`, translated by `(1 - (w (m+1)).1, 0)`
  so that it begins with `v₀, v₁` (its first edge is the vertical edge through which `w` leaves).

Together the two bridges have one vertex more than `w`, and `w` can be recovered from them.
Hence `A_{T+1} - A_T ≤ B² / x_c` for any bound `B` on the weighted counts of bridges.
-/

@[expose] public section

open Complex Real SelfAvoidingWalk

namespace HexWind

/-! ### Lists given by a function on `0, …, n + 1` -/

private lemma sc_wseq_map {f : ℕ → ℤ × ℤ} {n k : ℕ} (hk : k < n) :
    wseq ((List.range n).map f) k = f k := by
  simp [wseq, List.getD_eq_getElem?_getD, hk]

private lemma sc_eq_map (w : List (ℤ × ℤ)) : (List.range w.length).map (wseq w) = w := by
  apply List.ext_getElem (by simp)
  intro k _ h2
  simp [wseq, List.getD_eq_getElem?_getD, h2]

private lemma sc_verts (f : ℕ → ℤ × ℤ) (n : ℕ) :
    verts ((List.range (n + 2)).map f) = (List.range n).map (fun k => f (k + 1)) := by
  apply List.ext_getElem (by simp [verts])
  intro k _ _
  simp [verts]

private lemma sc_nv (f : ℕ → ℤ × ℤ) (n : ℕ) : nv ((List.range (n + 2)).map f) = n := by
  simp [nv]

private lemma sc_endB (f : ℕ → ℤ × ℤ) (n : ℕ) :
    endB ((List.range (n + 2)).map f) = f (n + 1) := by
  rw [endB, sc_wseq_map (by simp)]
  simp

private lemma sc_isWalk {D : Set (ℤ × ℤ)} (f : ℕ → ℤ × ℤ) (n : ℕ) (h0 : f 0 = v₀)
    (h1 : f 1 = v₁) (hadj : ∀ k, k ≤ n → hexagonalLattice.Adj (f k) (f (k + 1)))
    (hrev : ∀ k, k + 1 ≤ n → f k ≠ f (k + 2))
    (hinj : ∀ a b, 1 ≤ a → a ≤ n → 1 ≤ b → b ≤ n → f a = f b → a = b)
    (hmem : ∀ k, 1 ≤ k → k ≤ n → f k ∈ D) : IsWalk D ((List.range (n + 2)).map f) where
  start := ⟨(List.range n).map (fun k => f (k + 1 + 1)), by
    show (List.range (n + 1 + 1)).map f = _
    rw [List.range_succ_eq_map, List.range_succ_eq_map]
    simp [h0, h1, List.map_map, Function.comp_def]⟩
  chain := by
    rw [List.isChain_iff_getElem]
    intro k hk
    simp only [List.length_map, List.length_range] at hk
    simp only [List.getElem_map, List.getElem_range]
    exact hadj k (by omega)
  noRev := by
    intro k hk
    simp only [List.length_map, List.length_range] at hk
    rw [sc_wseq_map (by omega), sc_wseq_map hk]
    exact hrev k (by omega)
  nodup := by
    rw [sc_verts, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    simp only [List.mem_range] at ha hb
    have := hinj (a + 1) (b + 1) (by omega) (by omega) (by omega) (by omega) hab
    omega
  mem := by
    intro v hv
    rw [sc_verts, List.mem_map] at hv
    obtain ⟨k, hk, rfl⟩ := hv
    simp only [List.mem_range] at hk
    exact hmem (k + 1) (by omega) (by omega)

/-! ### Rows of a walk that leaves through the bottom -/

private lemma sc_row {T L : ℕ} {w : List (ℤ × ℤ)} (hw : IsWalk (trap (T + 1) L : Set (ℤ × ℤ)) w)
    (hB : (endB w).2 = -1) {k : ℕ} (hk : k ≤ nv w + 1) :
    (wseq w k).2 ≤ T + 1 ∧ (1 ≤ k → k ≤ nv w → 0 ≤ (wseq w k).2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [hw.wseq_zero]
    exact ⟨show (-1 : ℤ) ≤ T + 1 by omega, fun h => absurd h (by omega)⟩
  · by_cases hkm : k ≤ nv w
    · have := mem_trap.1 (hw.wseq_mem hk0 hkm)
      push_cast at this
      exact ⟨by omega, fun _ _ => this.1⟩
    · have : k = nv w + 1 := by omega
      subst this
      rw [← endB_eq_wseq hw.two_le_length, hB]
      exact ⟨by omega, fun _ h => by omega⟩

private lemma sc_v₀ {T L : ℕ} : v₀ ∉ (trap (T + 1) L : Set (ℤ × ℤ)) := by
  intro h
  have := (mem_trap.1 h).1
  simp [v₀] at this

/-- The cut can be made at `j`: the vertex `w j` is even and lies in row `T + 1`. -/
private def good (T : ℕ) (w : List (ℤ × ℤ)) (j : ℕ) : Prop :=
  1 ≤ j ∧ j ≤ nv w ∧ (wseq w j).2 = T + 1 ∧ Even ((wseq w j).1 + (wseq w j).2)

private lemma sc_adj_odd {a b : ℤ × ℤ} (h : hexagonalLattice.Adj a b)
    (ha : ¬Even (a.1 + a.2)) : (b.2 = a.2 ∧ Even (b.1 + b.2)) ∨ b = (a.1, a.2 - 1) := by
  rcases hexagonalLattice_adj_iff.1 h with h | h | ⟨h1, -⟩ | ⟨-, h⟩
  · subst h
    refine Or.inl ⟨rfl, ?_⟩
    rw [Int.even_iff] at ha ⊢
    show (a.1 + 1 + a.2) % 2 = 0
    omega
  · subst h
    refine Or.inl ⟨rfl, ?_⟩
    rw [Int.even_iff] at ha ⊢
    show (a.1 - 1 + a.2) % 2 = 0
    omega
  · exact absurd h1 ha
  · exact Or.inr h

private lemma sc_exists {T L : ℕ} {w : List (ℤ × ℤ)}
    (hw : IsWalk (trap (T + 1) L : Set (ℤ × ℤ)) w) (hB : (endB w).2 = -1)
    (hn : ¬IsWalk (trap T L : Set (ℤ × ℤ)) w) : ∃ j, good T w j := by
  have h2 := hw.two_le_length
  have hl : nv w + 2 = w.length := by unfold nv; omega
  obtain ⟨v, hv, hvT⟩ : ∃ v ∈ verts w, v ∉ trap T L := by
    by_contra hc
    push Not at hc
    exact hn ⟨hw.start, hw.chain, hw.noRev, hw.nodup, fun v hv => hc v hv⟩
  obtain ⟨k, hk1, hkm, rfl⟩ := (mem_verts_iff h2).1 hv
  have hmem := mem_trap.1 (hw.wseq_mem hk1 hkm)
  push_cast at hmem
  have hrow : (wseq w k).2 = T + 1 := by
    by_contra hne
    exact hvT (mem_trap.2 ⟨hmem.1, by omega, hmem.2.2.1, hmem.2.2.2⟩)
  by_cases he : Even ((wseq w k).1 + (wseq w k).2)
  · exact ⟨k, hk1, hkm, hrow, he⟩
  have a1 := hw.adj (k := k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at a1
  have a2 := hw.adj (k := k) (by omega)
  have hr := hw.noRev (k - 1) (by omega)
  rw [show k - 1 + 2 = k + 1 by omega] at hr
  rcases sc_adj_odd a1.symm he with ⟨r1, e1⟩ | h1
  · rcases Nat.lt_or_ge (k - 1) 1 with hk | hk
    · rw [show k - 1 = 0 by omega, hw.wseq_zero] at r1
      have : (-1 : ℤ) = (wseq w k).2 := r1
      omega
    · exact ⟨k - 1, hk, by omega, by rw [r1, hrow], e1⟩
  rcases sc_adj_odd a2 he with ⟨r2, e2⟩ | h2'
  · rcases Nat.lt_or_ge (nv w) (k + 1) with hk | hk
    · rw [show k + 1 = nv w + 1 by omega, ← endB_eq_wseq h2, hB] at r2
      omega
    · exact ⟨k + 1, by omega, hk, by rw [r2, hrow], e2⟩
  · exact absurd (h1.trans h2'.symm) hr

/-- The index at which a walk is cut. -/
private noncomputable def cutJ (T : ℕ) (w : List (ℤ × ℤ)) : ℕ := Classical.epsilon (good T w)

/-! ### The two pieces -/

private def upv (v : ℤ × ℤ) : ℤ × ℤ := (v.1, v.2 + 1)

private lemma sc_adj_up {v : ℤ × ℤ} (h : Even (v.1 + v.2)) : hexagonalLattice.Adj v (upv v) :=
  hexagonalLattice_adj_iff.2 (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))

private def cf₁ (w : List (ℤ × ℤ)) (j k : ℕ) : ℤ × ℤ :=
  if k ≤ j then wseq w k else upv (wseq w j)

private def sh (w : List (ℤ × ℤ)) : ℤ × ℤ := (1 - (endB w).1, 0)

private def cf₂ (w : List (ℤ × ℤ)) (j k : ℕ) : ℤ × ℤ :=
  if k ≤ nv w + 1 - j then wseq w (nv w + 1 - k) + sh w else upv (wseq w j + sh w)

private def cut₁ (w : List (ℤ × ℤ)) (j : ℕ) : List (ℤ × ℤ) := (List.range (j + 2)).map (cf₁ w j)

private def cut₂ (w : List (ℤ × ℤ)) (j : ℕ) : List (ℤ × ℤ) :=
  (List.range (nv w + 1 - j + 2)).map (cf₂ w j)

private lemma cf₁_le {w : List (ℤ × ℤ)} {j k : ℕ} (h : k ≤ j) : cf₁ w j k = wseq w k :=
  ite_eq_left h

private lemma cf₁_top (w : List (ℤ × ℤ)) (j : ℕ) : cf₁ w j (j + 1) = upv (wseq w j) :=
  ite_eq_right (by omega)

private lemma cf₂_le {w : List (ℤ × ℤ)} {j k : ℕ} (h : k ≤ nv w + 1 - j) :
    cf₂ w j k = wseq w (nv w + 1 - k) + sh w :=
  ite_eq_left h

private lemma cf₂_top (w : List (ℤ × ℤ)) (j : ℕ) :
    cf₂ w j (nv w + 1 - j + 1) = upv (wseq w j + sh w) :=
  ite_eq_right (by omega)

private lemma sc_cut₁ {T L : ℕ} {w : List (ℤ × ℤ)}
    (hw : IsWalk (trap (T + 1) L : Set (ℤ × ℤ)) w) (hB : (endB w).2 = -1) {j : ℕ}
    (hj : good T w j) :
    IsWalk (strip (T + 1)) (cut₁ w j) ∧ (endB (cut₁ w j)).2 = T + 2 ∧ nv (cut₁ w j) = j := by
  obtain ⟨hj1, hjm, hjr, hje⟩ := hj
  have h2 := hw.two_le_length
  have hl : nv w + 2 = w.length := by unfold nv; omega
  refine ⟨sc_isWalk _ _ ?_ ?_ ?_ ?_ ?_ ?_, ?_, sc_nv _ _⟩
  · rw [cf₁_le (by omega), hw.wseq_zero]
  · rw [cf₁_le hj1, hw.wseq_one]
  · intro k hk
    rcases Nat.lt_or_ge k j with h | h
    · rw [cf₁_le h.le, cf₁_le h]
      exact hw.adj (by omega)
    · obtain rfl : k = j := by omega
      rw [cf₁_le le_rfl, cf₁_top]
      exact sc_adj_up hje
  · intro k hk
    rcases Nat.lt_or_ge (k + 2) (j + 1) with h | h
    · rw [cf₁_le (by omega), cf₁_le (by omega)]
      exact hw.noRev k (by omega)
    · rw [cf₁_le (by omega), show k + 2 = j + 1 by omega, cf₁_top]
      intro h
      have h' := congrArg Prod.snd h
      have := (sc_row hw hB (k := k) (by omega)).1
      simp only [upv] at h'
      omega
  · intro a b ha hab hb hbb h
    rw [cf₁_le hab, cf₁_le hbb] at h
    exact hw.injOn sc_v₀ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h
  · intro k hk1 hkj
    rw [cf₁_le hkj]
    have := sc_row hw hB (k := k) (by omega)
    show 0 ≤ (wseq w k).2 ∧ (wseq w k).2 ≤ ((T + 1 : ℕ) : ℤ)
    push_cast
    exact ⟨this.2 hk1 (by omega), this.1⟩
  · rw [cut₁, sc_endB, cf₁_top]
    simp only [upv, hjr]
    ring

private lemma sc_last {T L : ℕ} {w : List (ℤ × ℤ)}
    (hw : IsWalk (trap (T + 1) L : Set (ℤ × ℤ)) w) (hB : (endB w).2 = -1) (hm : 1 ≤ nv w) :
    wseq w (nv w) + sh w = v₁ ∧ wseq w (nv w + 1) + sh w = v₀ ∧ Even ((sh w).1 + (sh w).2) := by
  have h2 := hw.two_le_length
  have hl : nv w + 2 = w.length := by unfold nv; omega
  have a := hw.adj (k := nv w) (by omega)
  rw [← endB_eq_wseq h2] at a ⊢
  have r := (sc_row hw hB (k := nv w) (by omega)).2 hm le_rfl
  obtain ⟨h0, h1, h3⟩ : (wseq w (nv w)).2 = 0 ∧ (endB w).1 = (wseq w (nv w)).1 ∧
      ¬Even ((wseq w (nv w)).1 + (wseq w (nv w)).2) := by
    rcases hexagonalLattice_adj_iff.1 a with h | h | ⟨-, h⟩ | ⟨h3, h⟩
    · have := congrArg Prod.snd h
      dsimp only at this
      omega
    · have := congrArg Prod.snd h
      dsimp only at this
      omega
    · have := congrArg Prod.snd h
      dsimp only at this
      omega
    · have e1 := congrArg Prod.fst h
      have e2 := congrArg Prod.snd h
      dsimp only at e1 e2
      exact ⟨by omega, e1, h3⟩
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_, ?_⟩
  · simp only [sh, v₁, Prod.fst_add]
    omega
  · simp only [sh, v₁, Prod.snd_add]
    omega
  · simp only [sh, v₀, Prod.fst_add]
    omega
  · simp only [sh, v₀, Prod.snd_add]
    omega
  · rw [Int.even_iff] at h3 ⊢
    simp only [sh]
    omega

private lemma sc_cut₂ {T L : ℕ} {w : List (ℤ × ℤ)}
    (hw : IsWalk (trap (T + 1) L : Set (ℤ × ℤ)) w) (hB : (endB w).2 = -1) {j : ℕ}
    (hj : good T w j) :
    IsWalk (strip (T + 1)) (cut₂ w j) ∧ (endB (cut₂ w j)).2 = T + 2 ∧
      nv (cut₂ w j) = nv w + 1 - j := by
  obtain ⟨hj1, hjm, hjr, hje⟩ := hj
  have h2 := hw.two_le_length
  have hl : nv w + 2 = w.length := by unfold nv; omega
  obtain ⟨l1, l0, hsh⟩ := sc_last hw hB (by omega)
  have hsh2 : (sh w).2 = 0 := rfl
  have hev : Even ((wseq w j + sh w).1 + (wseq w j + sh w).2) := by
    rw [Int.even_iff] at hje hsh ⊢
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  refine ⟨sc_isWalk _ _ ?_ ?_ ?_ ?_ ?_ ?_, ?_, sc_nv _ _⟩
  · rw [cf₂_le (by omega), Nat.sub_zero, l0]
  · rw [cf₂_le (by omega), Nat.add_sub_cancel, l1]
  · intro k hk
    rcases Nat.lt_or_ge k (nv w + 1 - j) with h | h
    · rw [cf₂_le h.le, cf₂_le h, adj_add_iff hsh]
      have := hw.adj (k := nv w - k) (by omega)
      rw [show nv w + 1 - k = nv w - k + 1 by omega, show nv w + 1 - (k + 1) = nv w - k by omega]
      exact this.symm
    · have hk' : k = nv w + 1 - j := by omega
      subst hk'
      rw [cf₂_le le_rfl, cf₂_top, show nv w + 1 - (nv w + 1 - j) = j by omega]
      exact sc_adj_up hev
  · intro k hk
    rcases Nat.lt_or_ge (k + 2) (nv w + 1 - j + 1) with h | h
    · rw [cf₂_le (by omega), cf₂_le (by omega)]
      intro he
      apply hw.noRev (nv w - 1 - k) (by omega)
      rw [show nv w - 1 - k + 2 = nv w + 1 - k by omega,
        show nv w - 1 - k = nv w + 1 - (k + 2) by omega]
      exact (add_right_cancel he).symm
    · rw [cf₂_le (by omega), show k + 2 = nv w + 1 - j + 1 by omega, cf₂_top]
      intro h
      have h' := congrArg Prod.snd h
      have := (sc_row hw hB (k := nv w + 1 - k) (by omega)).1
      simp only [upv, Prod.snd_add, hsh2] at h'
      omega
  · intro a b ha hab hb hbb h
    rw [cf₂_le hab, cf₂_le hbb] at h
    have := hw.injOn sc_v₀ (x₁ := nv w + 1 - a) (x₂ := nv w + 1 - b) ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ (add_right_cancel h)
    omega
  · intro k hk1 hkj
    rw [cf₂_le hkj]
    have := sc_row hw hB (k := nv w + 1 - k) (by omega)
    show 0 ≤ (wseq w (nv w + 1 - k) + sh w).2 ∧
      (wseq w (nv w + 1 - k) + sh w).2 ≤ ((T + 1 : ℕ) : ℤ)
    simp only [Prod.snd_add, hsh2]
    push_cast
    exact ⟨by have := this.2 (by omega) (by omega); omega, by omega⟩
  · rw [cut₂, sc_endB, cf₂_top]
    simp only [upv, Prod.snd_add, hsh2, hjr]
    ring

private lemma sc_inj {T L : ℕ} {w w' : List (ℤ × ℤ)}
    (hw : IsWalk (trap (T + 1) L : Set (ℤ × ℤ)) w)
    (hw' : IsWalk (trap (T + 1) L : Set (ℤ × ℤ)) w') {j j' : ℕ}
    (hj : good T w j) (hj' : good T w' j') (h1 : cut₁ w j = cut₁ w' j')
    (h2 : cut₂ w j = cut₂ w' j') : w = w' := by
  have hjj : j = j' := by
    have := congrArg List.length h1
    simpa [cut₁] using this
  subst hjj
  have hl : nv w + 2 = w.length := by have := hw.two_le_length; unfold nv; omega
  have hl' : nv w' + 2 = w'.length := by have := hw'.two_le_length; unfold nv; omega
  have hmm : nv w = nv w' := by
    have := congrArg List.length h2
    simp only [cut₂, List.length_map, List.length_range] at this
    have := hj.2.1
    have := hj'.2.1
    omega
  have hpre : ∀ k ≤ j, wseq w k = wseq w' k := by
    intro k hk
    have := congrArg (fun l => wseq l k) h1
    simp only [cut₁] at this
    rwa [sc_wseq_map (by omega), sc_wseq_map (by omega), cf₁_le hk, cf₁_le hk] at this
  have hsuf : ∀ k ≤ nv w + 1 - j,
      wseq w (nv w + 1 - k) + sh w = wseq w' (nv w + 1 - k) + sh w' := by
    intro k hk
    have := congrArg (fun l => wseq l k) h2
    simp only [cut₂] at this
    rw [sc_wseq_map (by omega), sc_wseq_map (by omega), cf₂_le hk, cf₂_le (by omega),
      ← hmm] at this
    exact this
  have hsh : sh w = sh w' := by
    have := hsuf (nv w + 1 - j) le_rfl
    rw [show nv w + 1 - (nv w + 1 - j) = j by have := hj.2.1; omega, hpre j le_rfl] at this
    exact add_left_cancel this
  have hall : ∀ i ≤ nv w + 1, wseq w i = wseq w' i := by
    intro i hi
    rcases Nat.lt_or_ge j i with h | h
    · have := hsuf (nv w + 1 - i) (by omega)
      rw [show nv w + 1 - (nv w + 1 - i) = i by omega, hsh] at this
      exact add_right_cancel this
    · exact hpre i h
  refine (sc_eq_map w).symm.trans (Eq.trans ?_ (sc_eq_map w'))
  rw [← hl, ← hl', ← hmm]
  exact List.map_congr_left fun i hi => hall i (by rw [List.mem_range] at hi; omega)

/-- If every finite set of bridges of the strip of rows `0, …, T + 1` has weighted count at most
`b`, then `A_{T+1} - A_T ≤ b² / x_c`. -/
theorem cut_bound (T L : ℕ) (hL : Even L) (hL2 : 2 ≤ L) (b : ℝ)
    (hb : ∀ S : Finset (List (ℤ × ℤ)),
      (∀ w ∈ S, IsWalk (strip (T + 1)) w ∧ (endB w).2 = T + 2) → ∑ w ∈ S, xc ^ nv w ≤ b) :
    asum (T + 1) L - asum T L ≤ b ^ 2 / xc := by
  have _hLL : Even L ∧ 2 ≤ L := ⟨hL, hL2⟩
  classical
  have hxc := xc_pos
  have hb0 : 0 ≤ b := by simpa using hb ∅ (by simp)
  set P := (walks (trap (T + 1) L)).filter (fun w => (endB w).2 = -1) with hP
  set Q := (walks (trap T L)).filter (fun w => (endB w).2 = -1) with hQ
  have hQP : Q ⊆ P := by
    intro w hw
    simp only [Q, P, Finset.mem_filter, mem_walks] at hw ⊢
    refine ⟨hw.1.mono ?_, hw.2⟩
    intro v hv
    simp only [Finset.mem_coe, mem_trap, Nat.cast_add, Nat.cast_one] at hv ⊢
    omega
  have hdiff : asum (T + 1) L - asum T L = ∑ w ∈ P \ Q, xc ^ nv w := by
    have := Finset.sum_sdiff hQP (f := fun w => xc ^ nv w)
    rw [sub_eq_iff_eq_add]
    exact this.symm
  have hJ : ∀ w ∈ P \ Q, good T w (cutJ T w) ∧
      IsWalk (trap (T + 1) L : Set (ℤ × ℤ)) w ∧ (endB w).2 = -1 := by
    intro w hw
    simp only [P, Q, Finset.mem_sdiff, Finset.mem_filter, mem_walks] at hw
    have hn : ¬IsWalk (trap T L : Set (ℤ × ℤ)) w := fun h => hw.2 ⟨h, hw.1.2⟩
    exact ⟨Classical.epsilon_spec (sc_exists hw.1.1 hw.1.2 hn), hw.1.1, hw.1.2⟩
  have hterm : ∀ w ∈ P \ Q,
      xc ^ nv w = xc ^ nv (cut₁ w (cutJ T w)) * xc ^ nv (cut₂ w (cutJ T w)) / xc := by
    intro w hw
    obtain ⟨hj, hw1, hB⟩ := hJ w hw
    rw [(sc_cut₁ hw1 hB hj).2.2, (sc_cut₂ hw1 hB hj).2.2, ← pow_add,
      show cutJ T w + (nv w + 1 - cutJ T w) = nv w + 1 by have := hj.2.1; omega, pow_succ,
      mul_div_cancel_right₀ _ hxc.ne']
  have hinj : Set.InjOn (fun w => (cut₁ w (cutJ T w), cut₂ w (cutJ T w))) ↑(P \ Q) := by
    intro w hw w' hw' h
    obtain ⟨hj, hw1, -⟩ := hJ w hw
    obtain ⟨hj', hw1', -⟩ := hJ w' hw'
    simp only [Prod.mk.injEq] at h
    exact sc_inj hw1 hw1' hj hj' h.1 h.2
  set S₁ := (P \ Q).image (fun w => cut₁ w (cutJ T w)) with hS₁def
  set S₂ := (P \ Q).image (fun w => cut₂ w (cutJ T w)) with hS₂def
  have hS₁ : ∑ p ∈ S₁, xc ^ nv p ≤ b := hb S₁ (by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨hj, hw1, hB⟩ := hJ w hw
    exact ⟨(sc_cut₁ hw1 hB hj).1, (sc_cut₁ hw1 hB hj).2.1⟩)
  have hS₂ : ∑ p ∈ S₂, xc ^ nv p ≤ b := hb S₂ (by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨hj, hw1, hB⟩ := hJ w hw
    exact ⟨(sc_cut₂ hw1 hB hj).1, (sc_cut₂ hw1 hB hj).2.1⟩)
  have hsub : (P \ Q).image (fun w => (cut₁ w (cutJ T w), cut₂ w (cutJ T w))) ⊆ S₁ ×ˢ S₂ := by
    intro q hq
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hq
    exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hw, Finset.mem_image_of_mem _ hw⟩
  have key : ∑ w ∈ P \ Q, xc ^ nv (cut₁ w (cutJ T w)) * xc ^ nv (cut₂ w (cutJ T w)) ≤ b ^ 2 := by
    calc _ = ∑ q ∈ (P \ Q).image (fun w => (cut₁ w (cutJ T w), cut₂ w (cutJ T w))),
            xc ^ nv q.1 * xc ^ nv q.2 := (Finset.sum_image hinj).symm
      _ ≤ ∑ q ∈ S₁ ×ˢ S₂, xc ^ nv q.1 * xc ^ nv q.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun q _ _ => mul_nonneg (pow_nonneg hxc.le _) (pow_nonneg hxc.le _))
      _ = (∑ p ∈ S₁, xc ^ nv p) * (∑ p ∈ S₂, xc ^ nv p) := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
      _ ≤ b * b := mul_le_mul hS₁ hS₂ (Finset.sum_nonneg fun _ _ => pow_nonneg hxc.le _) hb0
      _ = b ^ 2 := by ring
  rw [hdiff, Finset.sum_congr rfl hterm, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right key hxc.le

end HexWind

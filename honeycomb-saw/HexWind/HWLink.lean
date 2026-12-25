module

public import HexWind.HWBridge
public import HexWind.Strip

/-!
# Bridges from a standard start are walks from `v₀ v₁`

Let `l = [u 0, …, u n]` be a bridge of span `A ≥ 2` from a standard start.
* If `u 0` is even, `u 1` is the vertex above it; if `u 0` is odd, `u 1` is a horizontal neighbour
  (even) and `u 2` the vertex above `u 1`. Drop `u 0` in the odd case.
* If `u n` is odd, append `u n + (1, 0)`, which is higher than every vertex of `l`.
* Append the vertex above the last vertex, and translate so that the walk begins with `v₀, v₁`.

The result is a bridge of height `T` in the sense of `bridge_sum_le_one`, with `T + 1 = (A + 1) / 3`
and at least `n - 1` vertices, and each such walk arises from at most three bridges of span `A`.
Bridges of height `T` have at least `T + 1` vertices, so for `0 < x ≤ x_c` the weighted count of
bridges of span `A` is at most `(3 / x) (x / x_c) ^ ((A + 1) / 3)`; for `A ≤ 1` this is direct.

In the proof below a bridge from `(0, 0)` is translated by `(1, -1)`, and `v₀` is put in front of a
bridge from `(1, 0) = v₁`; the second kind costs a factor `1 / x_c ≤ 2` instead of a third piece.
-/

@[expose] public section

open Complex Real SelfAvoidingWalk

namespace HexWind

private lemma ht_spec (v : ℤ × ℤ) :
    (ht v = 3 * v.2 ∧ (v.1 + v.2) % 2 = 0) ∨ (ht v = 3 * v.2 - 1 ∧ (v.1 + v.2) % 2 = 1) := by
  unfold ht
  rcases Int.emod_two_eq_zero_or_one (v.1 + v.2) with h | h
  · have he : Even (v.1 + v.2) := Int.even_iff.2 h
    left; simp [he, h]
  · have he : ¬Even (v.1 + v.2) := by rw [Int.even_iff]; omega
    right; simp [he, h]

private lemma adj_right (a : ℤ × ℤ) : hexagonalLattice.Adj a (a + (1, 0)) :=
  hexagonalLattice_adj_iff.2 (Or.inl (Prod.ext (by simp) (by simp)))

private lemma adj_up (a : ℤ × ℤ) (h : (a.1 + a.2) % 2 = 0) :
    hexagonalLattice.Adj a (a + (0, 1)) :=
  hexagonalLattice_adj_iff.2
    (Or.inr (Or.inr (Or.inl ⟨Int.even_iff.2 h, Prod.ext (by simp) (by simp)⟩)))

private lemma row_le_of_adj {a b : ℤ × ℤ} (h : hexagonalLattice.Adj a b) : b.2 ≤ a.2 + 1 := by
  rcases hexagonalLattice_adj_iff.1 h with h | h | ⟨-, h⟩ | ⟨-, h⟩ <;> subst h <;> dsimp only <;>
    omega

private lemma row_le_of_chain : ∀ (L : List (ℤ × ℤ)), L.IsChain hexagonalLattice.Adj →
    ∀ k, k < L.length → (L.getD k (0, 0)).2 ≤ (L.getD 0 (0, 0)).2 + k
  | [], _, k, hk => by simp at hk
  | [a], _, k, hk => by
    simp only [List.length_singleton, Nat.lt_one_iff] at hk
    subst hk; simp
  | a :: b :: L, h, k, hk => by
    rw [List.isChain_cons_cons] at h
    cases k with
    | zero => simp
    | succ k =>
      have ih := row_le_of_chain (b :: L) h.2 k (by simp at hk ⊢; omega)
      have hab := row_le_of_adj h.1
      simp only [List.getD_cons_succ, List.getD_cons_zero] at ih ⊢
      push_cast
      omega

/-- A walk whose last entry is in row `T + 1` has at least `T + 1` vertices. -/
private lemma le_nv_of_walk {D : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} {T : ℕ} (hw : IsWalk D w)
    (hT : (endB w).2 = T + 1) : T + 1 ≤ nv w := by
  obtain ⟨r, rfl⟩ := hw.start
  have h := row_le_of_chain _ hw.chain ((v₀ :: v₁ :: r).length - 1) (by simp)
  simp only [endB, wseq] at hT
  rw [hT] at h
  simp only [List.getD_cons_zero, v₀, List.length_cons] at h
  simp only [nv, List.length_cons]
  omega

/-- A list `v₀ :: v₁ :: r ++ [e]` without repetitions, with `v₁ :: r` in the strip and `e` in the
row above, is a walk in the strip that leaves through the top. -/
private lemma isWalk_mk {P : List (ℤ × ℤ)} {e : ℤ × ℤ} {T : ℕ} (hP : ∃ r, P = v₀ :: v₁ :: r)
    (hc : (P ++ [e]).IsChain hexagonalLattice.Adj) (hnd : (P ++ [e]).Nodup)
    (hm : ∀ u ∈ P.tail, u ∈ strip T) (he : e.2 = T + 1) :
    IsWalk (strip T) (P ++ [e]) ∧ (endB (P ++ [e])).2 = T + 1 := by
  obtain ⟨r, rfl⟩ := hP
  have hv : verts (v₀ :: v₁ :: r ++ [e]) = v₁ :: r := by
    simp only [verts, List.cons_append, List.tail_cons]
    rw [← List.cons_append, List.dropLast_concat]
  refine ⟨⟨⟨r ++ [e], by simp⟩, hc, ?_, ?_, ?_⟩, by rw [endB_append]; exact he⟩
  · intro k hk
    have h1 : k < (v₀ :: v₁ :: r ++ [e]).length := by omega
    simp only [wseq]
    rw [List.getD_eq_getElem (hn := h1), List.getD_eq_getElem (hn := hk)]
    intro h
    have := (hnd.getElem_inj_iff).1 h
    omega
  · rw [hv]
    exact hnd.sublist ((List.sublist_cons_self _ _).trans (List.sublist_append_left _ _))
  · rw [hv]
    exact hm

/-! ### Rounding the last vertex up to an even one -/

/-- The last vertex if it is even, otherwise its right neighbour. -/
private def lastE (l : List (ℤ × ℤ)) : ℤ × ℤ :=
  if ((l.getLastD (0, 0)).1 + (l.getLastD (0, 0)).2) % 2 = 0 then l.getLastD (0, 0)
  else l.getLastD (0, 0) + (1, 0)

/-- The vertex appended when the last vertex is odd. -/
private def extra (l : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  if ((l.getLastD (0, 0)).1 + (l.getLastD (0, 0)).2) % 2 = 0 then []
  else [l.getLastD (0, 0) + (1, 0)]

/-- The bridge, extended to an even last vertex, followed by the vertex above it. -/
private def eL (l : List (ℤ × ℤ)) : List (ℤ × ℤ) := l ++ extra l ++ [lastE l + (0, 1)]

private lemma lastE_facts (l : List (ℤ × ℤ)) :
    ((lastE l).1 + (lastE l).2) % 2 = 0 ∧ ht (l.getLastD (0, 0)) ≤ 3 * (lastE l).2 ∧
      3 * (lastE l).2 ≤ ht (l.getLastD (0, 0)) + 1 := by
  unfold lastE
  generalize l.getLastD (0, 0) = a
  have := ht_spec a
  split_ifs with h
  · omega
  · have := ht_spec (a + (1, 0))
    simp only [Prod.fst_add, Prod.snd_add, add_zero] at this ⊢
    omega

private lemma mem_extra {l : List (ℤ × ℤ)} {u : ℤ × ℤ} (hu : u ∈ extra l) :
    u = lastE l ∧ ht u = ht (l.getLastD (0, 0)) + 1 := by
  unfold extra at hu
  unfold lastE
  generalize l.getLastD (0, 0) = a at hu ⊢
  split_ifs at hu ⊢ with h
  · simp at hu
  · rw [List.mem_singleton] at hu
    subst hu
    refine ⟨rfl, ?_⟩
    have := ht_spec a
    have := ht_spec (a + (1, 0))
    simp only [Prod.fst_add, Prod.snd_add, add_zero] at this
    omega

private lemma eL_facts {l : List (ℤ × ℤ)} {s : ℤ × ℤ} {r : List (ℤ × ℤ)} (hl : l = s :: r)
    (hnd : l.Nodup) (hc : l.IsChain hexagonalLattice.Adj) (hr : ∀ u ∈ r, ht s < ht u)
    (hle : ∀ u ∈ l, ht u ≤ ht (l.getLastD (0, 0))) :
    (eL l).IsChain hexagonalLattice.Adj ∧ (eL l).Nodup ∧
    (∀ u ∈ l ++ extra l, ht s ≤ ht u ∧ ht u ≤ 3 * (lastE l).2) ∧
    (∀ u ∈ r ++ extra l, ht s < ht u) ∧
    ht (l.getLastD (0, 0)) ≤ 3 * (lastE l).2 ∧
    3 * (lastE l).2 ≤ ht (l.getLastD (0, 0)) + 1 ∧
    (eL l).length ≤ l.length + 2 := by
  have hal : l.getLast? = some (l.getLastD (0, 0)) := by
    rw [hl, List.getLast?_cons, List.getLastD_cons, List.getLastD_eq_getLast?]
  have haM : l.getLastD (0, 0) ∈ l := List.mem_of_getLast? hal
  have hsl : ∀ u ∈ l, ht s ≤ ht u := by
    intro u hu
    rw [hl] at hu
    rcases List.mem_cons.1 hu with rfl | h
    · exact le_rfl
    · exact (hr u h).le
  have hsa := hsl _ haM
  obtain ⟨hE0, hE1, hE2⟩ := lastE_facts l
  have hEht : ht (lastE l) = 3 * (lastE l).2 := by
    have := ht_spec (lastE l); omega
  have htop : 3 * (lastE l).2 < ht (lastE l + (0, 1)) := by
    have := ht_spec (lastE l + (0, 1))
    simp only [Prod.snd_add] at this
    omega
  have hup : ∀ u ∈ l ++ extra l, ht s ≤ ht u ∧ ht u ≤ 3 * (lastE l).2 := by
    intro u hu
    rcases List.mem_append.1 hu with hu | hu
    · exact ⟨hsl u hu, (hle u hu).trans hE1⟩
    · obtain ⟨rfl, h2⟩ := mem_extra hu
      exact ⟨by omega, hEht.le⟩
  refine ⟨?_, ?_, hup, ?_, hE1, hE2, ?_⟩
  · -- the chain
    by_cases hp : ((l.getLastD (0, 0)).1 + (l.getLastD (0, 0)).2) % 2 = 0
    · have hx : extra l = [] := by simp only [extra, hp, ite_true]
      have hy : lastE l = l.getLastD (0, 0) := by simp only [lastE, hp, ite_true]
      rw [eL, hx, hy, List.append_nil]
      refine hc.append (List.isChain_singleton _) ?_
      intro x hx y hy
      rw [hal, Option.mem_some_iff] at hx
      simp only [List.head?_cons, Option.mem_some_iff] at hy
      subst hx hy
      exact adj_up _ hp
    · have hx : extra l = [l.getLastD (0, 0) + (1, 0)] := by simp only [extra, hp, ite_false]
      have hy : lastE l = l.getLastD (0, 0) + (1, 0) := by simp only [lastE, hp, ite_false]
      rw [eL, hx, hy, List.append_assoc, List.singleton_append]
      refine hc.append (List.isChain_pair.2 (adj_up _ ?_)) ?_
      · rw [← hy]; exact hE0
      · intro x hx y hy
        rw [hal, Option.mem_some_iff] at hx
        simp only [List.head?_cons, Option.mem_some_iff] at hy
        subst hx hy
        exact adj_right _
  · -- no repetitions
    rw [eL, List.nodup_append, List.nodup_append]
    refine ⟨⟨hnd, ?_, ?_⟩, List.nodup_singleton _, ?_⟩
    · unfold extra; split_ifs <;> simp
    · intro u hu v hv huv
      obtain ⟨-, h2⟩ := mem_extra hv
      subst huv
      have := hle u hu
      omega
    · intro u hu v hv huv
      rw [List.mem_singleton] at hv
      subst hv huv
      have := (hup _ hu).2
      omega
  · intro u hu
    rcases List.mem_append.1 hu with hu | hu
    · exact hr u hu
    · obtain ⟨rfl, h2⟩ := mem_extra hu
      omega
  · simp only [eL, List.length_append, List.length_singleton]
    unfold extra
    split_ifs <;> simp

private lemma eL_inj {l l' : List (ℤ × ℤ)} (h : eL l = eL l')
    (hp : ht (l.getLastD (0, 0)) = ht (l'.getLastD (0, 0))) : l = l' := by
  unfold eL at h
  have h1 := List.append_inj_left' h rfl
  have hp' : ((l.getLastD (0, 0)).1 + (l.getLastD (0, 0)).2) % 2 =
      ((l'.getLastD (0, 0)).1 + (l'.getLastD (0, 0)).2) % 2 := by
    have := ht_spec (l.getLastD (0, 0))
    have := ht_spec (l'.getLastD (0, 0))
    omega
  refine List.append_inj_left' h1 ?_
  unfold extra
  split_ifs <;> first | rfl | omega

/-! ### The two kinds of bridges -/

private lemma getLastD_mem_tail {s b : ℤ × ℤ} {r : List (ℤ × ℤ)} :
    (s :: b :: r).getLastD (0, 0) ∈ b :: r := by
  rw [List.getLastD_cons, List.getLastD_cons]
  exact List.getLastD_mem_cons

/-- A bridge of span `A ≥ 1` from `(0, 0)`, translated by `(1, -1)`, is a walk that leaves the
strip of height `(A + 2) / 3 - 1` through the top. -/
private lemma piece0 {A N : ℕ} (hA : 1 ≤ A) {l : List (ℤ × ℤ)} (hl : l ∈ bridgeSet A N)
    (h0 : l.headD (0, 0) = (0, 0)) :
    IsWalk (strip ((A + 2) / 3 - 1)) ((eL l).map (· + (1, -1))) ∧
      (endB ((eL l).map (· + (1, -1)))).2 = (((A + 2) / 3 - 1 : ℕ) : ℤ) + 1 ∧
      nv ((eL l).map (· + (1, -1))) ≤ l.length - 1 + 1 := by
  obtain ⟨⟨hnd, hc, s, r, hl', hr⟩, -, -, hA', hle⟩ := mem_bridgeSet.1 hl
  subst hl'
  simp only [List.headD_cons] at h0 hA'
  subst h0
  obtain ⟨hcE, hndE, hm, hm', hy1, hy2, hlen⟩ := eL_facts rfl hnd hc hr hle
  have hs : ht ((0 : ℤ), (0 : ℤ)) = 0 := by simp [ht]
  obtain ⟨b, r', rfl⟩ : ∃ b r', r = b :: r' := by
    cases r with
    | nil => simp only [List.getLastD_cons, List.getLastD_nil] at hA'; omega
    | cons b r' => exact ⟨b, r', rfl⟩
  have hb : b = (0, 1) := by
    have h1 := hr b List.mem_cons_self
    have h2 := (List.isChain_cons_cons.1 hc).1
    rw [hs] at h1
    have h3 := ht_spec b
    rcases hexagonalLattice_adj_iff.1 h2 with h | h | ⟨-, h⟩ | ⟨h3, -⟩
    · rw [h] at h1 h3; norm_num at h1 h3; omega
    · rw [h] at h1 h3; norm_num at h1 h3; omega
    · simpa using h
    · simp at h3
  subst hb
  set l := ((0 : ℤ), (0 : ℤ)) :: ((0 : ℤ), (1 : ℤ)) :: r' with hl
  have hev : Even (((1 : ℤ), (-1 : ℤ)).1 + ((1 : ℤ), (-1 : ℤ)).2) := ⟨0, by simp⟩
  have heq : (eL l).map (· + (1, -1)) =
      (v₀ :: v₁ :: ((r' ++ extra l).map (· + (1, -1)))) ++ [lastE l + (0, 1) + (1, -1)] := by
    simp [eL, hl, v₀, v₁]
  rw [hs] at hA'
  have hc' : ((eL l).map (· + ((1 : ℤ), (-1 : ℤ)))).IsChain hexagonalLattice.Adj :=
    (List.isChain_map _).2 (hcE.imp fun a b h => (adj_add_iff hev).2 h)
  have hnd' : ((eL l).map (· + ((1 : ℤ), (-1 : ℤ)))).Nodup :=
    hndE.map (add_left_injective _)
  rw [heq] at hc' hnd'
  have hmem : ∀ u ∈ (v₀ :: v₁ :: ((r' ++ extra l).map (· + (1, -1)))).tail,
      u ∈ strip ((A + 2) / 3 - 1) := by
    intro u hu
    simp only [List.tail_cons, List.mem_cons, List.mem_map] at hu
    rcases hu with rfl | ⟨u', hu', rfl⟩
    · show 0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ (((A + 2) / 3 - 1 : ℕ) : ℤ)
      omega
    · have h1 := hm' u' (by
        rcases List.mem_append.1 hu' with h | h
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ h)
        · exact List.mem_append_right _ h)
      have h2 := (hm u' (by
        rcases List.mem_append.1 hu' with h | h
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        · exact List.mem_append_right _ h)).2
      have := ht_spec u'
      rw [hs] at h1
      show 0 ≤ (u' + (1, -1)).2 ∧ (u' + (1, -1)).2 ≤ (((A + 2) / 3 - 1 : ℕ) : ℤ)
      simp only [Prod.snd_add]
      omega
  have he : (lastE l + (0, 1) + (1, -1)).2 = (((A + 2) / 3 - 1 : ℕ) : ℤ) + 1 := by
    simp only [Prod.snd_add]
    omega
  obtain ⟨hW, hB⟩ := isWalk_mk (T := (A + 2) / 3 - 1) ⟨_, rfl⟩ hc' hnd' hmem he
  rw [← heq] at hW hB
  refine ⟨hW, hB, ?_⟩
  simp only [nv, List.length_map]
  omega

/-- A bridge of span `A` from `(1, 0) = v₁`, with `v₀` put in front, is a walk that leaves the
strip of height `(A + 1) / 3` through the top. -/
private lemma piece1 {A N : ℕ} {l : List (ℤ × ℤ)} (hl : l ∈ bridgeSet A N)
    (h0 : l.headD (0, 0) ≠ (0, 0)) :
    IsWalk (strip ((A + 1) / 3)) (v₀ :: eL l) ∧
      (endB (v₀ :: eL l)).2 = (((A + 1) / 3 : ℕ) : ℤ) + 1 ∧
      nv (v₀ :: eL l) ≤ l.length - 1 + 2 := by
  obtain ⟨⟨hnd, hc, s, r, hl', hr⟩, hst, -, hA', hle⟩ := mem_bridgeSet.1 hl
  subst hl'
  simp only [List.headD_cons] at h0 hA' hst
  have hs1 : s = (1, 0) := by
    simp only [starts, Finset.mem_insert, Finset.mem_singleton] at hst
    tauto
  subst hs1
  obtain ⟨hcE, hndE, hm, -, hy1, hy2, hlen⟩ := eL_facts rfl hnd hc hr hle
  have hs : ht ((1 : ℤ), (0 : ℤ)) = -1 := by simp [ht, Int.even_iff]
  rw [hs] at hA'
  set l := ((1 : ℤ), (0 : ℤ)) :: r with hl
  have heq : v₀ :: eL l = (v₀ :: v₁ :: (r ++ extra l)) ++ [lastE l + (0, 1)] := by
    simp only [eL, hl, List.cons_append, v₁]
  have hv01 : hexagonalLattice.Adj v₀ v₁ := by
    rw [hexagonalLattice_adj_iff]; simp [v₀, v₁]
  have hc' : (v₀ :: eL l).IsChain hexagonalLattice.Adj := by
    refine List.isChain_cons.2 ⟨?_, hcE⟩
    intro y hy
    simp only [eL, hl, List.cons_append, List.head?_cons, Option.mem_some_iff] at hy
    subst hy
    exact hv01
  have hnd' : (v₀ :: eL l).Nodup := by
    refine List.nodup_cons.2 ⟨?_, hndE⟩
    intro h
    rw [eL, List.mem_append] at h
    rcases h with h | h
    · have h1 := (hm v₀ h).1
      have h2 := ht_spec v₀
      simp only [v₀] at h1 h2
      omega
    · rw [List.mem_singleton] at h
      have := congrArg Prod.snd h
      simp only [v₀, Prod.snd_add] at this
      omega
  rw [heq] at hc' hnd'
  have hmem : ∀ u ∈ (v₀ :: v₁ :: (r ++ extra l)).tail, u ∈ strip ((A + 1) / 3) := by
    intro u hu
    have hu' : u ∈ l ++ extra l := by
      simpa only [List.tail_cons, hl, List.cons_append, v₁] using hu
    obtain ⟨h1, h2⟩ := hm u hu'
    have := ht_spec u
    rw [hs] at h1
    show 0 ≤ u.2 ∧ u.2 ≤ (((A + 1) / 3 : ℕ) : ℤ)
    omega
  have he : (lastE l + (0, 1)).2 = (((A + 1) / 3 : ℕ) : ℤ) + 1 := by
    simp only [Prod.snd_add]
    omega
  obtain ⟨hW, hB⟩ := isWalk_mk (T := (A + 1) / 3) ⟨_, rfl⟩ hc' hnd' hmem he
  rw [← heq] at hW hB
  refine ⟨hW, hB, ?_⟩
  simp only [nv, List.length_cons]
  simp only [hl, List.length_cons] at hlen ⊢
  omega

/-! ### The bound -/

private lemma piece_le (x : ℝ) (hx0 : 0 < x) (hx : x ≤ xc) (P : Finset (List (ℤ × ℤ)))
    (ψ : List (ℤ × ℤ) → List (ℤ × ℤ)) (T d : ℕ) (hinj : Set.InjOn ψ P)
    (hw : ∀ l ∈ P, IsWalk (strip T) (ψ l) ∧ (endB (ψ l)).2 = T + 1)
    (hn : ∀ l ∈ P, nv (ψ l) ≤ l.length - 1 + d) :
    ∑ l ∈ P, x ^ (l.length - 1) ≤ (x / xc) ^ (T + 1) / x ^ d := by
  classical
  have hxc := xc_pos
  have hq0 : 0 ≤ x / xc := by positivity
  have hq1 : x / xc ≤ 1 := (div_le_one hxc).2 hx
  have hx1 : x ≤ 1 := hx.trans xc_lt_one.le
  have key : ∀ l ∈ P, x ^ (l.length - 1) ≤ (x / xc) ^ (T + 1) / x ^ d * xc ^ nv (ψ l) := by
    intro l hl
    have h1 := le_nv_of_walk (hw l hl).1 (hw l hl).2
    have h2 := hn l hl
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← pow_add]
    calc x ^ (l.length - 1 + d) ≤ x ^ nv (ψ l) := pow_le_pow_of_le_one hx0.le hx1 h2
      _ = (x / xc) ^ nv (ψ l) * xc ^ nv (ψ l) := by rw [← mul_pow, div_mul_cancel₀ _ hxc.ne']
      _ ≤ (x / xc) ^ (T + 1) * xc ^ nv (ψ l) := by
        gcongr ?_ * _
        exact pow_le_pow_of_le_one hq0 hq1 h1
  have hS : ∑ w ∈ P.image ψ, xc ^ nv w ≤ 1 := by
    refine bridge_sum_le_one T _ ?_
    intro w hw'
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hw'
    exact hw l hl
  calc ∑ l ∈ P, x ^ (l.length - 1)
      ≤ ∑ l ∈ P, (x / xc) ^ (T + 1) / x ^ d * xc ^ nv (ψ l) := Finset.sum_le_sum key
    _ = (x / xc) ^ (T + 1) / x ^ d * ∑ w ∈ P.image ψ, xc ^ nv w := by
        rw [← Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ (x / xc) ^ (T + 1) / x ^ d * 1 := by gcongr
    _ = _ := mul_one _

/-- For `0 < x ≤ x_c`, bridges of span `A` from a standard start have weighted count at most
`(3 / x) (x / x_c) ^ ((A + 1) / 3)`. -/
theorem bridgeSet_sum_le (x : ℝ) (hx0 : 0 < x) (hx : x ≤ xc) (A N : ℕ) :
    ∑ l ∈ bridgeSet A N, x ^ (l.length - 1) ≤ 3 / x * (x / xc) ^ ((A + 1) / 3) := by
  classical
  have hxc := xc_pos
  have hq0 : 0 ≤ x / xc := by positivity
  have hq1 : x / xc ≤ 1 := (div_le_one hxc).2 hx
  have hx1 : x ≤ 1 := hx.trans xc_lt_one.le
  rw [← Finset.sum_filter_add_sum_filter_not (bridgeSet A N) (fun l => l.headD (0, 0) = (0, 0))]
  have h0 : ∑ l ∈ (bridgeSet A N).filter (fun l => l.headD (0, 0) = (0, 0)),
      x ^ (l.length - 1) ≤ (x / xc) ^ ((A + 1) / 3) / x := by
    rcases Nat.eq_zero_or_pos A with rfl | hA
    · have hsub : (bridgeSet 0 N).filter (fun l => l.headD (0, 0) = (0, 0)) ⊆
          {[((0 : ℤ), (0 : ℤ))]} := by
        intro l hl
        rw [Finset.mem_filter] at hl
        obtain ⟨⟨hnd, hc, s, r, hl', hr⟩, -, -, hA', hle⟩ := mem_bridgeSet.1 hl.1
        subst hl'
        have h0 := hl.2
        simp only [List.headD_cons] at h0 hA'
        subst h0
        rw [Finset.mem_singleton]
        cases r with
        | nil => rfl
        | cons b r' =>
          have := hr _ (getLastD_mem_tail (s := ((0 : ℤ), (0 : ℤ))))
          omega
      calc _ ≤ ∑ l ∈ ({[((0 : ℤ), (0 : ℤ))]} : Finset (List (ℤ × ℤ))), x ^ (l.length - 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = 1 := by simp
        _ ≤ _ := by simpa using one_le_one_div hx0 hx1
    · have := piece_le x hx0 hx ((bridgeSet A N).filter (fun l => l.headD (0, 0) = (0, 0)))
        (fun l => (eL l).map (· + (1, -1))) ((A + 2) / 3 - 1) 1
        ?_ (fun l hl => ⟨(piece0 hA (Finset.mem_filter.1 hl).1 (Finset.mem_filter.1 hl).2).1,
          (piece0 hA (Finset.mem_filter.1 hl).1 (Finset.mem_filter.1 hl).2).2.1⟩)
        (fun l hl => (piece0 hA (Finset.mem_filter.1 hl).1 (Finset.mem_filter.1 hl).2).2.2)
      · refine this.trans ?_
        rw [pow_one]
        exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one hq0 hq1 (by omega)) hx0.le
      · intro l hl l' hl' h
        rw [Finset.mem_coe, Finset.mem_filter] at hl hl'
        have he := List.map_injective_iff.2 (add_left_injective ((1 : ℤ), (-1 : ℤ))) h
        refine eL_inj he ?_
        rw [(mem_bridgeSet.1 hl.1).2.2.2.1, (mem_bridgeSet.1 hl'.1).2.2.2.1, hl.2, hl'.2]
  have h1 : ∑ l ∈ (bridgeSet A N).filter (fun l => ¬l.headD (0, 0) = (0, 0)),
      x ^ (l.length - 1) ≤ (x / xc) ^ ((A + 1) / 3 + 1) / x ^ 2 := by
    refine piece_le x hx0 hx ((bridgeSet A N).filter (fun l => ¬l.headD (0, 0) = (0, 0)))
      (fun l => v₀ :: eL l) ((A + 1) / 3) 2 ?_
      (fun l hl => ⟨(piece1 (Finset.mem_filter.1 hl).1 (Finset.mem_filter.1 hl).2).1,
        (piece1 (Finset.mem_filter.1 hl).1 (Finset.mem_filter.1 hl).2).2.1⟩)
      (fun l hl => (piece1 (Finset.mem_filter.1 hl).1 (Finset.mem_filter.1 hl).2).2.2)
    intro l hl l' hl' h
    rw [Finset.mem_coe, Finset.mem_filter] at hl hl'
    have he := (List.cons.inj h).2
    refine eL_inj he ?_
    have hh : ∀ m ∈ (bridgeSet A N).filter (fun l => ¬l.headD (0, 0) = (0, 0)),
        m.headD (0, 0) = (1, 0) := by
      intro m hm
      rw [Finset.mem_filter] at hm
      have := (mem_bridgeSet.1 hm.1).2.1
      simp only [starts, Finset.mem_insert, Finset.mem_singleton] at this
      tauto
    rw [(mem_bridgeSet.1 hl.1).2.2.2.1, (mem_bridgeSet.1 hl'.1).2.2.2.1,
      hh l (Finset.mem_filter.2 hl), hh l' (Finset.mem_filter.2 hl')]
  have hc : 1 / xc ≤ 2 := by
    rw [one_div_xc]
    have h2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have hp : 0 ≤ (x / xc) ^ ((A + 1) / 3) / x := by positivity
  have e1 : (x / xc) ^ ((A + 1) / 3 + 1) / x ^ 2 = (x / xc) ^ ((A + 1) / 3) / x * (1 / xc) := by
    have := hxc.ne'
    have := hx0.ne'
    rw [pow_succ]
    generalize (x / xc) ^ ((A + 1) / 3) = P
    field_simp
  have e2 : 3 / x * (x / xc) ^ ((A + 1) / 3) = 3 * ((x / xc) ^ ((A + 1) / 3) / x) := by ring
  rw [e1] at h1
  rw [e2]
  nlinarith [mul_le_mul_of_nonneg_left hc hp]

end HexWind

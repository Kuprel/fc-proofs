module

public import HexWind.Winding

/-!
# Walks from the edge `v₀ v₁`

A walk is a list `w = [w 0, w 1, …, w (m+1)]` with `w 0 = v₀ = (1, -1)` and `w 1 = v₁ = (1, 0)`. It
starts at the midpoint `a` of the vertical edge `v₀ v₁`, visits the vertices `w 1, …, w m` and ends
at the midpoint of the edge from `w m` to `w (m+1)`. The list `[v₀, v₁]` is the walk that stays at
`a`. Its weight is `x ^ m e^{-i σ W}` with `σ = 5/8` and `W` its turning. Appending an entry
extends a walk by one vertex; `flip` sends a walk that returns next to its `j`-th vertex to the walk
that goes around the same loop the other way.
-/

@[expose] public section

open Complex Real SelfAvoidingWalk

namespace HexWind

/-- The critical value `x_c = 1 / √(2 + √2)`. -/
noncomputable def xc : ℝ := 1 / Real.sqrt (2 + Real.sqrt 2)

theorem xc_pos : 0 < xc := by
  unfold xc
  positivity

theorem xc_lt_one : xc < 1 := by
  unfold xc
  rw [div_lt_one (Real.sqrt_pos.2 (by positivity)), Real.lt_sqrt (by norm_num)]
  linarith [Real.sqrt_nonneg 2]

theorem one_div_xc : 1 / xc = Real.sqrt (2 + Real.sqrt 2) := by
  unfold xc
  rw [one_div_one_div]

/-- The identity behind the vertex relation: `2 x_c cos(π/8) = 1`. -/
theorem two_mul_xc_mul_cos : 2 * xc * Real.cos (π / 8) = 1 := by
  rw [Real.cos_pi_div_eight]
  unfold xc
  have h : 0 < Real.sqrt (2 + Real.sqrt 2) := Real.sqrt_pos.2 (by positivity)
  field_simp

/-- The walks start at the midpoint of the vertical edge from `v₀ = (1, -1)` to `v₁ = (1, 0)`. -/
def v₀ : ℤ × ℤ := (1, -1)

/-- See `v₀`. -/
def v₁ : ℤ × ℤ := (1, 0)

/-- Entry `k` of a list of vertices, `(0, 0)` past its end. -/
def wseq (w : List (ℤ × ℤ)) (k : ℕ) : ℤ × ℤ := w.getD k (0, 0)

/-- The number `m` of vertices of the walk `w = [w 0, …, w (m+1)]`. -/
def nv (w : List (ℤ × ℤ)) : ℕ := w.length - 2

/-- The vertices `w 1, …, w m` of the walk. -/
def verts (w : List (ℤ × ℤ)) : List (ℤ × ℤ) := w.tail.dropLast

/-- The walk ends at the midpoint of the edge from `endA w = w m` to `endB w = w (m+1)`. -/
def endA (w : List (ℤ × ℤ)) : ℤ × ℤ := wseq w (w.length - 2)

/-- See `endA`. -/
def endB (w : List (ℤ × ℤ)) : ℤ × ℤ := wseq w (w.length - 1)

/-- `w = [w 0, …, w (m+1)]` is a walk in `D`: it begins with `v₀, v₁`, consecutive entries are
adjacent, it never reverses (`w k ≠ w (k+2)`), and its vertices `w 1, …, w m` are distinct and lie
in `D`. The last entry `w (m+1)` may lie outside `D` or be an earlier vertex. -/
structure IsWalk (D : Set (ℤ × ℤ)) (w : List (ℤ × ℤ)) : Prop where
  start : ∃ r, w = v₀ :: v₁ :: r
  chain : w.IsChain hexagonalLattice.Adj
  noRev : ∀ k, k + 2 < w.length → wseq w k ≠ wseq w (k + 2)
  nodup : (verts w).Nodup
  mem : ∀ v ∈ verts w, v ∈ D

/-- The turning of the walk: the total turn from the edge `v₀ v₁` to its last edge. -/
noncomputable def wturn (w : List (ℤ × ℤ)) : ℝ :=
  turning (midPath (wseq w) (nv w) (endB w)) (nv w + 1)

/-- The point where the walk ends: the midpoint of its last edge. -/
noncomputable def wend (w : List (ℤ × ℤ)) : ℂ :=
  midpoint ℝ (hexPos (endA w)) (hexPos (endB w))

/-- The weight `x ^ m e^{-i σ W}` of the walk, with `σ = 5/8` and `W` its turning. -/
noncomputable def wt (x : ℝ) (w : List (ℤ × ℤ)) : ℂ :=
  (x : ℂ) ^ nv w * Complex.exp (-((5 / 8 * wturn w : ℝ) : ℂ) * I)

/-- The walks in `D`. -/
def walkSet (D : Set (ℤ × ℤ)) : Set (List (ℤ × ℤ)) := {w | IsWalk D w}

/-! ### Bookkeeping for the entries of a list -/

private lemma wseq_eq_getElem {w : List (ℤ × ℤ)} {k : ℕ} (hk : k < w.length) :
    wseq w k = w[k] :=
  (List.getElem_eq_getD (0, 0)).symm

private lemma list_ext_wseq {w w' : List (ℤ × ℤ)} (hl : w.length = w'.length)
    (h : ∀ k < w.length, wseq w k = wseq w' k) : w = w' := by
  apply List.ext_getElem hl
  intro k h1 h2
  rw [← wseq_eq_getElem h1, ← wseq_eq_getElem h2]
  exact h k h1

private lemma wseq_append_left {w l : List (ℤ × ℤ)} {k : ℕ} (hk : k < w.length) :
    wseq (w ++ l) k = wseq w k := by
  rw [wseq_eq_getElem (by simp; omega), wseq_eq_getElem hk, List.getElem_append_left hk]

private lemma wseq_append_length (w : List (ℤ × ℤ)) (u : ℤ × ℤ) :
    wseq (w ++ [u]) w.length = u := by
  rw [wseq_eq_getElem (by simp)]
  simp

private lemma wseq_dropLast {w : List (ℤ × ℤ)} {k : ℕ} (hk : k + 1 < w.length) :
    wseq w.dropLast k = wseq w k := by
  rw [wseq_eq_getElem (by simp; omega), wseq_eq_getElem (by omega), List.getElem_dropLast]

private lemma length_verts (w : List (ℤ × ℤ)) : (verts w).length = w.length - 2 := by
  simp only [verts, List.length_dropLast, List.length_tail]
  omega

private lemma getElem_verts {w : List (ℤ × ℤ)} {i : ℕ} (hi : i < (verts w).length) :
    (verts w)[i] = wseq w (i + 1) := by
  have h1 : i + 1 < w.length := by rw [length_verts] at hi; omega
  rw [wseq_eq_getElem h1]
  simp [verts]

private lemma mem_verts_iff' {w : List (ℤ × ℤ)} {v : ℤ × ℤ} :
    v ∈ verts w ↔ ∃ k, 1 ≤ k ∧ k + 2 ≤ w.length ∧ wseq w k = v := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have := length_verts w
    exact ⟨i + 1, by omega, by omega, (getElem_verts hi).symm⟩
  · rintro ⟨k, hk1, hk2, rfl⟩
    have := length_verts w
    refine ⟨k - 1, by omega, ?_⟩
    rw [getElem_verts, Nat.sub_add_cancel hk1]

private lemma nodup_verts_iff {w : List (ℤ × ℤ)} : (verts w).Nodup ↔
    ∀ i j, 1 ≤ i → i + 2 ≤ w.length → 1 ≤ j → j + 2 ≤ w.length → wseq w i = wseq w j →
      i = j := by
  rw [List.nodup_iff_injective_getElem]
  have hv := length_verts w
  constructor
  · intro h i j hi1 hi2 hj1 hj2 he
    have := @h ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩ (by
      simp only [getElem_verts, Nat.sub_add_cancel hi1, Nat.sub_add_cancel hj1]
      exact he)
    simp only [Fin.mk.injEq] at this
    omega
  · rintro h ⟨i, hi⟩ ⟨j, hj⟩ he
    simp only [getElem_verts] at he
    have := h (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) he
    exact Fin.ext (by simp only; omega)

private lemma chain_iff {w : List (ℤ × ℤ)} : w.IsChain hexagonalLattice.Adj ↔
    ∀ k, k + 1 < w.length → hexagonalLattice.Adj (wseq w k) (wseq w (k + 1)) := by
  rw [List.isChain_iff_getElem]
  refine forall_congr' fun k => ⟨fun h hk => ?_, fun h hk => ?_⟩
  · rw [wseq_eq_getElem (by omega), wseq_eq_getElem hk]
    exact h hk
  · have := h hk
    rwa [wseq_eq_getElem (by omega), wseq_eq_getElem hk] at this

private lemma start_iff {w : List (ℤ × ℤ)} :
    (∃ r, w = v₀ :: v₁ :: r) ↔ 2 ≤ w.length ∧ wseq w 0 = v₀ ∧ wseq w 1 = v₁ := by
  constructor
  · rintro ⟨r, rfl⟩
    simp [wseq]
  · rintro ⟨h, h0, h1⟩
    rcases w with _ | ⟨a, _ | ⟨b, r⟩⟩
    · simp at h
    · simp at h
    · simp only [wseq, List.getD_cons_zero, List.getD_cons_succ] at h0 h1
      exact ⟨r, by rw [h0, h1]⟩

private lemma IsWalk.len {D : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} (hw : IsWalk D w) :
    2 ≤ w.length :=
  (start_iff.1 hw.start).1

private lemma IsWalk.zero' {D : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} (hw : IsWalk D w) :
    wseq w 0 = v₀ :=
  (start_iff.1 hw.start).2.1

private lemma IsWalk.one' {D : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} (hw : IsWalk D w) :
    wseq w 1 = v₁ :=
  (start_iff.1 hw.start).2.2

private lemma IsWalk.adj' {D : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} (hw : IsWalk D w) {k : ℕ}
    (hk : k + 1 < w.length) : hexagonalLattice.Adj (wseq w k) (wseq w (k + 1)) :=
  chain_iff.1 hw.chain k hk

private lemma IsWalk.inj' {D : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} (hw : IsWalk D w) {i j : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i + 2 ≤ w.length) (hj1 : 1 ≤ j) (hj2 : j + 2 ≤ w.length)
    (he : wseq w i = wseq w j) : i = j :=
  nodup_verts_iff.1 hw.nodup i j hi1 hi2 hj1 hj2 he

private lemma IsWalk.mem' {D : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} (hw : IsWalk D w) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ w.length) : wseq w k ∈ D :=
  hw.mem _ (mem_verts_iff'.2 ⟨k, hk1, hk2, rfl⟩)

private lemma isWalk_of {D : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} (hl : 2 ≤ w.length)
    (h0 : wseq w 0 = v₀) (h1 : wseq w 1 = v₁)
    (hadj : ∀ k, k + 1 < w.length → hexagonalLattice.Adj (wseq w k) (wseq w (k + 1)))
    (hrev : ∀ k, k + 2 < w.length → wseq w k ≠ wseq w (k + 2))
    (hinj : ∀ i j, 1 ≤ i → i + 2 ≤ w.length → 1 ≤ j → j + 2 ≤ w.length →
      wseq w i = wseq w j → i = j)
    (hmem : ∀ k, 1 ≤ k → k + 2 ≤ w.length → wseq w k ∈ D) : IsWalk D w where
  start := start_iff.2 ⟨hl, h0, h1⟩
  chain := chain_iff.2 hadj
  noRev := hrev
  nodup := nodup_verts_iff.2 hinj
  mem := fun v hv => by
    obtain ⟨k, hk1, hk2, rfl⟩ := mem_verts_iff'.1 hv
    exact hmem k hk1 hk2

theorem walkSet_finite (D : Finset (ℤ × ℤ)) : (walkSet (D : Set (ℤ × ℤ))).Finite := by
  classical
  set S : Finset (ℤ × ℤ) := insert v₀ (insert v₁ (D ∪ D.biUnion fun d =>
    {(d.1 + 1, d.2), (d.1 - 1, d.2), (d.1, d.2 + 1), (d.1, d.2 - 1)})) with hS
  have hfin : {l : List S | l.length ≤ D.card + 2}.Finite := List.finite_length_le _ _
  refine (hfin.image (List.map Subtype.val)).subset ?_
  intro w hw
  have hw : IsWalk (D : Set (ℤ × ℤ)) w := hw
  have hl := hw.len
  have hmemS : ∀ x ∈ w, x ∈ S := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    rw [← wseq_eq_getElem hk]
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · interval_cases k
      · rw [hw.zero']
        simp [hS]
      · rw [hw.one']
        simp [hS]
    · rcases Nat.lt_or_ge (k + 1) w.length with h3 | h3
      · have := hw.mem' (k := k) (by omega) (by omega)
        simp only [Finset.mem_coe] at this
        simp [hS, this]
      · have hD := hw.mem' (k := k - 1) (by omega) (by omega)
        have hA := hw.adj' (k := k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega, hexagonalLattice_adj_iff] at hA
        apply Finset.mem_insert_of_mem
        apply Finset.mem_insert_of_mem
        apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        refine ⟨_, hD, ?_⟩
        rcases hA with h | h | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> simp
  have hlen : w.length ≤ D.card + 2 := by
    have h1 : (verts w).length ≤ D.card := by
      rw [← List.toFinset_card_of_nodup hw.nodup]
      exact Finset.card_le_card fun x hx => Finset.mem_coe.1 (hw.mem x (List.mem_toFinset.1 hx))
    rw [length_verts] at h1
    omega
  refine ⟨w.attach.map fun x => ⟨x.1, hmemS x.1 x.2⟩, ?_, ?_⟩
  · show (w.attach.map _).length ≤ _
    rw [List.length_map, List.length_attach]
    exact hlen
  · simp only [List.map_map, Function.comp_def]
    exact List.attach_map_subtype_val w

/-- The walks in a finite domain. -/
noncomputable def walks (D : Finset (ℤ × ℤ)) : Finset (List (ℤ × ℤ)) :=
  (walkSet_finite D).toFinset

theorem mem_walks {D : Finset (ℤ × ℤ)} {w : List (ℤ × ℤ)} :
    w ∈ walks D ↔ IsWalk (D : Set (ℤ × ℤ)) w := by
  unfold walks
  rw [Set.Finite.mem_toFinset]
  rfl

/-! ### Basic facts -/

theorem IsWalk.two_le_length {D : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} (hw : IsWalk D w) :
    2 ≤ w.length := by
  exact hw.len

theorem IsWalk.wseq_zero {D : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} (hw : IsWalk D w) :
    wseq w 0 = v₀ := by
  exact hw.zero'

theorem IsWalk.wseq_one {D : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} (hw : IsWalk D w) :
    wseq w 1 = v₁ := by
  exact hw.one'

theorem IsWalk.adj {D : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} (hw : IsWalk D w) {k : ℕ}
    (hk : k + 1 < w.length) : hexagonalLattice.Adj (wseq w k) (wseq w (k + 1)) := by
  exact hw.adj' hk

theorem IsWalk.wseq_mem {D : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} (hw : IsWalk D w) {k : ℕ}
    (h1 : 1 ≤ k) (h2 : k ≤ nv w) : wseq w k ∈ D := by
  unfold nv at h2
  exact hw.mem' h1 (by omega)

theorem IsWalk.injOn {D : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} (hw : IsWalk D w) (hD : v₀ ∉ D) :
    Set.InjOn (wseq w) (Set.Icc 0 (nv w)) := by
  intro i hi j hj he
  simp only [Set.mem_Icc] at hi hj
  unfold nv at hi hj
  have hl := hw.len
  rcases Nat.eq_zero_or_pos i with rfl | hi0 <;> rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rfl
  · exact (hD (by rw [← hw.zero', he]; exact hw.mem' hj0 (by omega))).elim
  · exact (hD (by rw [← hw.zero', ← he]; exact hw.mem' hi0 (by omega))).elim
  · exact hw.inj' hi0 (by omega) hj0 (by omega) he

theorem endA_eq_wseq {w : List (ℤ × ℤ)} (h : 2 ≤ w.length) : endA w = wseq w (nv w) := by
  exact (fun _ => rfl) h

theorem endB_eq_wseq {w : List (ℤ × ℤ)} (h : 2 ≤ w.length) : endB w = wseq w (nv w + 1) := by
  unfold endB nv
  congr 1
  omega

theorem mem_verts_iff {w : List (ℤ × ℤ)} (h : 2 ≤ w.length) {v : ℤ × ℤ} :
    v ∈ verts w ↔ ∃ k, 1 ≤ k ∧ k ≤ nv w ∧ wseq w k = v := by
  rw [mem_verts_iff']
  unfold nv
  constructor <;> rintro ⟨k, h1, h2, h3⟩ <;> exact ⟨k, h1, by omega, h3⟩

theorem IsWalk.mono {D D' : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} (hw : IsWalk D w) (h : D ⊆ D') :
    IsWalk D' w := by
  exact ⟨hw.start, hw.chain, hw.noRev, hw.nodup, fun v hv => h (hw.mem v hv)⟩

theorem isWalk_nil (D : Set (ℤ × ℤ)) : IsWalk D [v₀, v₁] := by
  refine isWalk_of (by simp) rfl rfl ?_ ?_ ?_ ?_
  · intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    obtain rfl : k = 0 := by omega
    show hexagonalLattice.Adj v₀ v₁
    rw [hexagonalLattice_adj_iff]
    exact Or.inr (Or.inr (Or.inl ⟨by norm_num [v₀], by norm_num [v₀, v₁]⟩))
  · intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    omega
  · intro i j hi h
    simp only [List.length_cons, List.length_nil] at h
    omega
  · intro k hk h
    simp only [List.length_cons, List.length_nil] at h
    omega

theorem wturn_nil : wturn [v₀, v₁] = 0 := by
  simp [wturn, turning, nv]

/-- The walk ends at `endB w`'s side of its last edge: `w` equals `w.dropLast ++ [endB w]`. -/
theorem dropLast_append_endB {w : List (ℤ × ℤ)} (h : w ≠ []) : w.dropLast ++ [endB w] = w := by
  have hpos := List.length_pos_iff.2 h
  have : endB w = w.getLast h := by
    rw [List.getLast_eq_getElem, endB, wseq_eq_getElem (by omega)]
  rw [this, List.dropLast_concat_getLast]

/-! ### Extending a walk by one vertex -/

theorem IsWalk.append {D : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} (hw : IsWalk D w) {u : ℤ × ℤ}
    (hB : endB w ∈ D) (hnot : endB w ∉ verts w) (hadj : hexagonalLattice.Adj (endB w) u)
    (hu : u ≠ endA w) : IsWalk D (w ++ [u]) := by
  have hl := hw.len
  have hL : (w ++ [u]).length = w.length + 1 := by simp
  have hws : ∀ k < w.length, wseq (w ++ [u]) k = wseq w k := fun k hk => wseq_append_left hk
  have hwu : wseq (w ++ [u]) w.length = u := wseq_append_length w u
  have hBe : endB w = wseq w (w.length - 1) := rfl
  have hAe : endA w = wseq w (w.length - 2) := rfl
  refine isWalk_of (by omega) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hws 0 (by omega)]
    exact hw.zero'
  · rw [hws 1 (by omega)]
    exact hw.one'
  · intro k hk
    rw [hL] at hk
    rcases Nat.lt_or_ge (k + 1) w.length with h1 | h1
    · rw [hws k (by omega), hws (k + 1) h1]
      exact hw.adj' h1
    · obtain rfl : k = w.length - 1 := by omega
      rw [hws _ (by omega), Nat.sub_add_cancel (by omega), hwu, ← hBe]
      exact hadj
  · intro k hk
    rw [hL] at hk
    rcases Nat.lt_or_ge (k + 2) w.length with h1 | h1
    · rw [hws k (by omega), hws (k + 2) h1]
      exact hw.noRev k h1
    · obtain rfl : k = w.length - 2 := by omega
      rw [hws _ (by omega), show w.length - 2 + 2 = w.length by omega, hwu, ← hAe]
      exact hu.symm
  · intro i j hi1 hi2 hj1 hj2 he
    rw [hL] at hi2 hj2
    rw [hws i (by omega), hws j (by omega)] at he
    by_cases h1 : i + 2 ≤ w.length <;> by_cases h2 : j + 2 ≤ w.length
    · exact hw.inj' hi1 h1 hj1 h2 he
    · exfalso
      apply hnot
      rw [hBe, show w.length - 1 = j by omega, ← he]
      exact mem_verts_iff'.2 ⟨i, hi1, h1, rfl⟩
    · exfalso
      apply hnot
      rw [hBe, show w.length - 1 = i by omega, he]
      exact mem_verts_iff'.2 ⟨j, hj1, h2, rfl⟩
    · omega
  · intro k hk1 hk2
    rw [hL] at hk2
    rw [hws k (by omega)]
    by_cases h1 : k + 2 ≤ w.length
    · exact hw.mem' hk1 h1
    · rw [show k = w.length - 1 by omega, ← hBe]
      exact hB

theorem IsWalk.dropLast {D : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} (hw : IsWalk D w)
    (h : 3 ≤ w.length) : IsWalk D w.dropLast := by
  have hL : w.dropLast.length = w.length - 1 := List.length_dropLast
  refine isWalk_of (by omega) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [wseq_dropLast (by omega)]
    exact hw.zero'
  · rw [wseq_dropLast (by omega)]
    exact hw.one'
  · intro k hk
    rw [hL] at hk
    rw [wseq_dropLast (by omega), wseq_dropLast (by omega)]
    exact hw.adj' (by omega)
  · intro k hk
    rw [hL] at hk
    rw [wseq_dropLast (by omega), wseq_dropLast (by omega)]
    exact hw.noRev k (by omega)
  · intro i j hi1 hi2 hj1 hj2 he
    rw [hL] at hi2 hj2
    rw [wseq_dropLast (by omega), wseq_dropLast (by omega)] at he
    exact hw.inj' hi1 (by omega) hj1 (by omega) he
  · intro k hk1 hk2
    rw [hL] at hk2
    rw [wseq_dropLast (by omega)]
    exact hw.mem' hk1 (by omega)

theorem nv_append {w : List (ℤ × ℤ)} (h : 2 ≤ w.length) (u : ℤ × ℤ) :
    nv (w ++ [u]) = nv w + 1 := by
  simp only [nv, List.length_append, List.length_singleton]
  omega

theorem endA_append {w : List (ℤ × ℤ)} (h : 2 ≤ w.length) (u : ℤ × ℤ) :
    endA (w ++ [u]) = endB w := by
  unfold endA endB
  rw [List.length_append, List.length_singleton, show w.length + 1 - 2 = w.length - 1 by omega,
    wseq_append_left (by omega)]

theorem endB_append (w : List (ℤ × ℤ)) (u : ℤ × ℤ) : endB (w ++ [u]) = u := by
  unfold endB
  rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, wseq_append_length]

theorem verts_append {w : List (ℤ × ℤ)} (h : 2 ≤ w.length) (u : ℤ × ℤ) :
    verts (w ++ [u]) = verts w ++ [endB w] := by
  have hl1 : (verts (w ++ [u])).length = w.length - 1 := by
    rw [length_verts, List.length_append, List.length_singleton]
    omega
  have hl2 := length_verts w
  apply List.ext_getElem (by rw [hl1, List.length_append, hl2, List.length_singleton]; omega)
  intro i h1 h2
  rw [getElem_verts, wseq_append_left (by omega)]
  rcases Nat.lt_or_ge i (verts w).length with h3 | h3
  · rw [List.getElem_append_left h3, getElem_verts]
  · rw [List.getElem_append_right h3, List.getElem_singleton]
    unfold endB
    congr 1
    omega

/-- Extending a walk adds the turn at its new vertex. -/
theorem wturn_append {w : List (ℤ × ℤ)} (h : 2 ≤ w.length) (u : ℤ × ℤ) :
    wturn (w ++ [u]) = wturn w +
      arg ((hexPos u - hexPos (endB w)) / (hexPos (endB w) - hexPos (endA w))) := by
  have hws : ∀ k < w.length, wseq (w ++ [u]) k = wseq w k := fun k hk => wseq_append_left hk
  have hm : nv w + 2 = w.length := by unfold nv; omega
  unfold wturn
  rw [nv_append h, endB_append, turning_midPath_succ]
  have e1 : wseq (w ++ [u]) (nv w + 1) = endB w := by rw [hws _ (by omega), endB_eq_wseq h]
  have e2 : wseq (w ++ [u]) (nv w) = endA w := by rw [hws _ (by omega), endA_eq_wseq h]
  have hmid : midPath (wseq (w ++ [u])) (nv w) (endB w) = midPath (wseq w) (nv w) (endB w) := by
    funext k
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [midPath_zero, midPath_zero, hws 0 (by omega), hws 1 (by omega)]
    · rcases Nat.lt_or_ge (nv w) k with hk | hk
      · rw [midPath_of_lt _ hk, midPath_of_lt _ hk, hws _ (by omega)]
      · rw [midPath_of_le _ (by omega) hk, midPath_of_le _ (by omega) hk, hws k (by omega)]
  rw [e1, e2, hmid]

/-! ### Going around a loop the other way -/

/-- For a walk `[w 0, …, w j, w (j+1), …, w m, w j]` that returns next to its vertex `w j`, the walk
`[w 0, …, w j, w m, …, w (j+1), w j]`. -/
def flip (w : List (ℤ × ℤ)) (j : ℕ) : List (ℤ × ℤ) :=
  w.take (j + 1) ++ (w.drop (j + 1)).dropLast.reverse ++ [wseq w j]

private lemma length_flip {w : List (ℤ × ℤ)} {j : ℕ} (h : j + 2 ≤ w.length) :
    (flip w j).length = w.length := by
  simp only [flip, List.length_append, List.length_take, List.length_reverse,
    List.length_dropLast, List.length_drop, List.length_singleton]
  omega

private lemma wseq_flip_le {w : List (ℤ × ℤ)} {j k : ℕ} (h : j + 2 ≤ w.length) (hk : k ≤ j) :
    wseq (flip w j) k = wseq w k := by
  unfold flip
  rw [wseq_append_left (by simp; omega), wseq_append_left (by simp; omega),
    wseq_eq_getElem (by simp; omega), wseq_eq_getElem (by omega), List.getElem_take]

private lemma wseq_flip_mid {w : List (ℤ × ℤ)} {j k : ℕ} (h : j + 2 ≤ w.length) (hj : j < k)
    (hk : k + 2 ≤ w.length) : wseq (flip w j) k = wseq w (w.length - 1 + j - k) := by
  unfold flip
  rw [wseq_append_left (by simp; omega), wseq_eq_getElem (by simp; omega),
    wseq_eq_getElem (by omega), List.getElem_append_right (by simp; omega)]
  simp only [List.getElem_reverse, List.getElem_dropLast, List.getElem_drop]
  congr 1
  simp only [List.length_dropLast, List.length_drop, List.length_take]
  omega

private lemma endB_flip' (w : List (ℤ × ℤ)) (j : ℕ) : endB (flip w j) = wseq w j := by
  unfold flip
  exact endB_append _ _

private lemma wseq_flip_last {w : List (ℤ × ℤ)} {j : ℕ} (h : j + 2 ≤ w.length) :
    wseq (flip w j) (w.length - 1) = wseq w j := by
  have := endB_flip' w j
  unfold endB at this
  rwa [length_flip h] at this

theorem flip_flip {w : List (ℤ × ℤ)} {j : ℕ} (h : j + 2 ≤ w.length) (hB : endB w = wseq w j) :
    flip (flip w j) j = w := by
  have hl := length_flip h
  have h' : j + 2 ≤ (flip w j).length := by rw [hl]; exact h
  apply list_ext_wseq (by rw [length_flip h', hl])
  intro k hk
  rw [length_flip h', hl] at hk
  by_cases h1 : k ≤ j
  · rw [wseq_flip_le h' h1, wseq_flip_le h h1]
  · by_cases h2 : k + 2 ≤ w.length
    · rw [wseq_flip_mid h' (by omega) (by rw [hl]; exact h2), hl,
        wseq_flip_mid h (by omega) (by omega)]
      congr 1
      omega
    · obtain rfl : k = w.length - 1 := by omega
      have := wseq_flip_last h'
      rw [hl] at this
      exact (this.trans (wseq_flip_le h le_rfl)).trans hB.symm

theorem IsWalk.flip {D : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} (hw : IsWalk D w)
    (hD : ∀ v ∈ D, 0 ≤ v.2) {j : ℕ} (hj : 1 ≤ j) (hjm : j + 2 ≤ nv w) (hB : endB w = wseq w j) :
    IsWalk D (flip w j) := by
  have hl := hw.len
  have hn : j + 4 ≤ w.length := by unfold nv at hjm; omega
  have hlf : (HexWind.flip w j).length = w.length := length_flip (by omega)
  have hv₀D : v₀ ∉ D := fun h => by
    have := hD _ h
    norm_num [v₀] at this
  have F1 : ∀ k, k ≤ j → wseq (HexWind.flip w j) k = wseq w k :=
    fun k hk => wseq_flip_le (by omega) hk
  have F2 : ∀ k, j < k → k + 2 ≤ w.length →
      wseq (HexWind.flip w j) k = wseq w (w.length - 1 + j - k) :=
    fun k hk1 hk2 => wseq_flip_mid (by omega) hk1 hk2
  have F3 : wseq (HexWind.flip w j) (w.length - 1) = wseq w j := wseq_flip_last (by omega)
  have hB' : wseq w (w.length - 1) = wseq w j := hB
  have hend : hexagonalLattice.Adj (wseq w (w.length - 2)) (wseq w j) := by
    have := hw.adj' (k := w.length - 2) (by omega)
    rwa [show w.length - 2 + 1 = w.length - 1 by omega, hB'] at this
  have key : ∀ i, 1 ≤ i → i + 2 ≤ w.length → ∃ s, 1 ≤ s ∧ s + 2 ≤ w.length ∧
      wseq (HexWind.flip w j) i = wseq w s ∧
        (i ≤ j ∧ s = i ∨ j < i ∧ s = w.length - 1 + j - i) := by
    intro i hi1 hi2
    by_cases hij : i ≤ j
    · exact ⟨i, hi1, hi2, F1 i hij, Or.inl ⟨hij, rfl⟩⟩
    · exact ⟨w.length - 1 + j - i, by omega, by omega, F2 i (by omega) hi2,
        Or.inr ⟨by omega, rfl⟩⟩
  refine isWalk_of (by omega) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [F1 0 (Nat.zero_le _)]
    exact hw.zero'
  · rw [F1 1 hj]
    exact hw.one'
  · intro k hk
    rw [hlf] at hk
    by_cases hk1 : k + 1 ≤ j
    · rw [F1 k (by omega), F1 (k + 1) hk1]
      exact hw.adj' (by omega)
    · by_cases hkj : k = j
      · rw [hkj, F1 j le_rfl, F2 (j + 1) (by omega) (by omega),
          show w.length - 1 + j - (j + 1) = w.length - 2 by omega]
        exact hend.symm
      · by_cases hk3 : k + 3 ≤ w.length
        · rw [F2 k (by omega) (by omega), F2 (k + 1) (by omega) (by omega)]
          have := hw.adj' (k := w.length - 1 + j - (k + 1)) (by omega)
          rw [show w.length - 1 + j - (k + 1) + 1 = w.length - 1 + j - k by omega] at this
          exact this.symm
        · obtain rfl : k = w.length - 2 := by omega
          rw [F2 _ (by omega) (by omega), show w.length - 2 + 1 = w.length - 1 by omega, F3,
            show w.length - 1 + j - (w.length - 2) = j + 1 by omega]
          exact (hw.adj' (k := j) (by omega)).symm
  · intro k hk
    rw [hlf] at hk
    by_cases hk2 : k + 2 ≤ j
    · rw [F1 k (by omega), F1 (k + 2) hk2]
      exact hw.noRev k (by omega)
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [F1 0 (Nat.zero_le _), F2 (0 + 2) (by omega) (by omega), hw.zero']
        intro he
        apply hv₀D
        rw [he]
        exact hw.mem' (by omega) (by omega)
      · by_cases hk3 : k + 4 ≤ w.length
        · obtain ⟨s, hs1, hs2, hs3, hs4⟩ := key k hk0 (by omega)
          obtain ⟨s', hs1', hs2', hs3', hs4'⟩ := key (k + 2) (by omega) (by omega)
          rw [hs3, hs3']
          intro he
          have := hw.inj' hs1 hs2 hs1' hs2' he
          omega
        · obtain rfl : k = w.length - 3 := by omega
          obtain ⟨s, hs1, hs2, hs3, hs4⟩ := key _ hk0 (by omega)
          rw [hs3, show w.length - 3 + 2 = w.length - 1 by omega, F3]
          intro he
          have := hw.inj' hs1 hs2 hj (by omega) he
          omega
  · intro i i' hi1 hi2 hi1' hi2' he
    rw [hlf] at hi2 hi2'
    obtain ⟨s, hs1, hs2, hs3, hs4⟩ := key i hi1 hi2
    obtain ⟨s', hs1', hs2', hs3', hs4'⟩ := key i' hi1' hi2'
    rw [hs3, hs3'] at he
    have := hw.inj' hs1 hs2 hs1' hs2' he
    omega
  · intro k hk1 hk2
    rw [hlf] at hk2
    obtain ⟨s, hs1, hs2, hs3, -⟩ := key k hk1 hk2
    rw [hs3]
    exact hw.mem' hs1 hs2

theorem nv_flip {w : List (ℤ × ℤ)} {j : ℕ} (h : j + 2 ≤ w.length) : nv (flip w j) = nv w := by
  unfold nv
  rw [length_flip h]

theorem wseq_flip_of_le {w : List (ℤ × ℤ)} {j k : ℕ} (h : j + 2 ≤ w.length) (hk : k ≤ j) :
    wseq (flip w j) k = wseq w k := by
  exact wseq_flip_le h hk

theorem endA_flip {w : List (ℤ × ℤ)} {j : ℕ} (h : j + 3 ≤ w.length) :
    endA (flip w j) = wseq w (j + 1) := by
  unfold endA
  rw [length_flip (by omega), wseq_flip_mid (by omega) (by omega) (by omega)]
  congr 1
  omega

theorem endB_flip (w : List (ℤ × ℤ)) (j : ℕ) : endB (flip w j) = wseq w j := by
  exact endB_flip' w j

/-- Going around the loop the other way changes the turning by four times the difference of the
two turns at `w j` (each `±π/3`); this is the return lemma `turning_return` applied to both
walks. -/
theorem wturn_flip {D : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} (hw : IsWalk D w)
    (hD : ∀ v ∈ D, 0 ≤ v.2) {j : ℕ} (hj : 1 ≤ j) (hjm : j + 2 ≤ nv w) (hB : endB w = wseq w j) :
    wturn (flip w j) - wturn w =
      4 * arg ((hexPos (wseq w (j + 1)) - hexPos (wseq w j)) /
          (hexPos (wseq w j) - hexPos (wseq w (j - 1)))) -
        4 * arg ((hexPos (endA w) - hexPos (wseq w j)) /
          (hexPos (wseq w j) - hexPos (wseq w (j - 1)))) := by
  have hl := hw.len
  have hn : j + 4 ≤ w.length := by unfold nv at hjm; omega
  have hv₀D : v₀ ∉ D := fun h => by
    have := hD _ h
    norm_num [v₀] at this
  have hf := hw.flip hD hj hjm hB
  have hlf : (flip w j).length = w.length := length_flip (by omega)
  have hnv : nv (flip w j) = nv w := nv_flip (by omega)
  have R1 := turning_return (v := wseq w) (m := nv w) (j := j) hj hjm
    (fun k hk => hw.adj (by unfold nv at hk; omega)) (hw.injOn hv₀D)
    (by rw [hw.wseq_zero]; rfl) (fun k hk1 hk2 => hD _ (hw.wseq_mem hk1 hk2))
    (by
      have := hw.adj (k := nv w) (by unfold nv; omega)
      rwa [← endB_eq_wseq hl, hB] at this)
  have e1 : wseq (flip w j) j = wseq w j := wseq_flip_le (by omega) le_rfl
  have e2 : wseq (flip w j) (j - 1) = wseq w (j - 1) := wseq_flip_le (by omega) (by omega)
  have e3 : wseq (flip w j) (nv w) = wseq w (j + 1) := by
    rw [← hnv, ← endA_eq_wseq (by omega), endA_flip (by omega)]
  have e4 : wseq (flip w j) (nv w + 1) = wseq w j := by
    rw [show nv w + 1 = w.length - 1 by unfold nv; omega]
    exact wseq_flip_last (by omega)
  have R2 := turning_return (v := wseq (flip w j)) (m := nv w) (j := j) hj hjm
    (fun k hk => hf.adj (by rw [hlf]; unfold nv at hk; omega)) (hnv ▸ hf.injOn hv₀D)
    (by rw [hf.wseq_zero]; rfl)
    (fun k hk1 hk2 => hD _ (hf.wseq_mem hk1 (by rw [hnv]; exact hk2)))
    (by
      have := hf.adj (k := nv w) (by rw [hlf]; unfold nv; omega)
      rwa [e4, ← e1] at this)
  have hmid : midPath (wseq (flip w j)) (j - 1) (wseq w j) =
      midPath (wseq w) (j - 1) (wseq w j) := by
    have hk' : ∀ k ≤ j, wseq (flip w j) k = wseq w k := fun k hk => wseq_flip_le (by omega) hk
    funext k
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [midPath_zero, midPath_zero, hk' 0 (by omega), hk' 1 hj]
    · rcases Nat.lt_or_ge (j - 1) k with hk | hk
      · rw [midPath_of_lt _ hk, midPath_of_lt _ hk, hk' _ (by omega)]
      · rw [midPath_of_le _ (by omega) hk, midPath_of_le _ (by omega) hk, hk' k (by omega)]
  rw [e1, e2, e3, hmid] at R2
  unfold wturn
  rw [hnv, endB_flip, hB, endA_eq_wseq hl]
  linarith

end HexWind

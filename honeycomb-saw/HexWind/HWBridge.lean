module

public import HexWind.Count

/-!
# The Hammersley–Welsh decomposition

Heights are measured by `ht`. A half-plane walk is a self-avoiding walk whose first vertex is
strictly lower than all its other vertices; an (HW) bridge is a half-plane walk whose last vertex is
at least as high as all its vertices. The standard starts are `(0, 0)` and `(1, 0)`: every vertex
is carried to one of them by a translation by a vector with an even coordinate sum.

* Cutting a half-plane walk of span `D ≥ 1` at the last vertex of greatest height gives a bridge of
  span `D` and a walk whose first vertex is strictly highest; the glide reflection `glide` and a
  translation turn the latter into a half-plane walk of span less than `D` from a standard start.
  Hence `H_D ≤ (1 + β_D) H_{D-1}` and `H_D ≤ 2 ∏_{A ≤ D} (1 + β_A)`.
* Cutting a self-avoiding walk at its first lowest vertex `u` and putting a strictly lower
  neighbour `p` of `u` in front of both halves gives two half-plane walks from `p`, which a
  translation takes to a standard start; together they have two edges more than the walk.
-/

@[expose] public section

open Complex Real SelfAvoidingWalk

namespace HexWind

/-- A half-plane walk: a self-avoiding walk whose first vertex is strictly lowest. -/
def IsHalf (l : List (ℤ × ℤ)) : Prop :=
  l.Nodup ∧ l.IsChain hexagonalLattice.Adj ∧ ∃ s r, l = s :: r ∧ ∀ u ∈ r, ht s < ht u

/-- The standard starts. -/
def starts : Finset (ℤ × ℤ) := {(0, 0), (1, 0)}

/-! ### Helpers -/

/-- The standard start of the parity class of `v`. -/
private def std (v : ℤ × ℤ) : ℤ × ℤ := if Even (v.1 + v.2) then (0, 0) else (1, 0)

private lemma std_mem (v : ℤ × ℤ) : std v ∈ starts := by
  unfold std starts; split_ifs <;> simp

private lemma even_std_sub (v : ℤ × ℤ) : Even ((std v - v).1 + (std v - v).2) := by
  obtain ⟨a, b⟩ := v
  by_cases h : Even (a + b)
  · simp only [std, h, ↓reduceIte]
    show Even ((0 - a) + (0 - b))
    rw [Int.even_iff] at h ⊢; omega
  · simp only [std, h, ↓reduceIte]
    show Even ((1 - a) + (0 - b))
    rw [Int.even_iff] at h ⊢; omega

/-- Translation taking `p` to its standard start. -/
private def tr (p v : ℤ × ℤ) : ℤ × ℤ := v + (std p - p)

private lemma tr_injective (p : ℤ × ℤ) : Function.Injective (tr p) := by
  intro a b h; unfold tr at h; exact add_right_cancel h

private lemma tr_self (p : ℤ × ℤ) : tr p p = std p := by unfold tr; abel

private lemma ht_tr (p v : ℤ × ℤ) : ht (tr p v) = ht v + 3 * (std p - p).2 :=
  ht_add (even_std_sub p)

private lemma adj_tr {p a b : ℤ × ℤ} (h : hexagonalLattice.Adj a b) :
    hexagonalLattice.Adj (tr p a) (tr p b) :=
  (adj_add_iff (even_std_sub p)).2 h

/-- Glide reflection followed by the translation taking the image of `a` to a standard start. -/
private def gl (a u : ℤ × ℤ) : ℤ × ℤ := tr (glide a) (glide u)

private lemma glide_injective : Function.Injective glide := by
  intro a b h; simp only [glide, Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)

private lemma gl_injective (a : ℤ × ℤ) : Function.Injective (gl a) :=
  fun _ _ h => glide_injective (tr_injective _ h)

private lemma ht_gl (a v : ℤ × ℤ) :
    ht (gl a v) = -ht v - 1 + 3 * (std (glide a) - glide a).2 := by
  rw [gl, ht_tr, ht_glide]

private lemma adj_gl {a u v : ℤ × ℤ} (h : hexagonalLattice.Adj u v) :
    hexagonalLattice.Adj (gl a u) (gl a v) :=
  adj_tr (adj_glide_iff.2 h)

/-- A strictly lower neighbour. -/
private def low (m : ℤ × ℤ) : ℤ × ℤ := if Even (m.1 + m.2) then m + (1, 0) else m - (0, 1)

private lemma low_spec (m : ℤ × ℤ) :
    hexagonalLattice.Adj (low m) m ∧ ht (low m) < ht m ∧ ht m ≤ ht (low m) + 2 := by
  obtain ⟨x, y⟩ := m
  by_cases h : Even (x + y)
  · have h' : ¬ Even (x + 1 + y) := by rw [Int.even_iff] at h ⊢; omega
    have e : low (x, y) = (x + 1, y) := by simp [low, h]
    rw [e, hexagonalLattice_adj_iff]
    simp only [ht, h, h', ↓reduceIte]
    exact ⟨Or.inr (Or.inl (by simp)), by omega, by omega⟩
  · have h' : Even (x + (y - 1)) := by rw [Int.even_iff] at h ⊢; omega
    have e : low (x, y) = (x, y - 1) := by simp [low, h]
    rw [e, hexagonalLattice_adj_iff]
    simp only [ht, h, h', ↓reduceIte]
    exact ⟨Or.inr (Or.inr (Or.inl ⟨trivial, by simp⟩)), by omega, by omega⟩

/-- Along a walk, a function that changes by at most `c` per edge changes by at most `c` per
step. -/
private lemma chain_bound (f : ℤ × ℤ → ℤ) (c : ℤ)
    (hf : ∀ a b, hexagonalLattice.Adj a b → |f a - f b| ≤ c) :
    ∀ (t : List (ℤ × ℤ)) (h : ℤ × ℤ), (h :: t).IsChain hexagonalLattice.Adj →
      ∀ z ∈ h :: t, |f z - f h| ≤ c * t.length
  | [], h, _, z, hz => by
    rw [List.mem_singleton] at hz; subst hz; simp
  | a :: t, h, hc, z, hz => by
    rw [List.isChain_cons_cons] at hc
    have ih := chain_bound f c hf t a hc.2
    have hha := hf h a hc.1
    have hc0 : 0 ≤ c := (abs_nonneg _).trans hha
    rw [List.length_cons]; push_cast
    rcases List.mem_cons.1 hz with rfl | hz
    · simp only [sub_self, abs_zero]; positivity
    · have h1 := ih z hz
      have h2 := abs_sub_le (f z) (f a) (f h)
      rw [abs_sub_comm] at hha
      linarith

private lemma adj_fst {a b : ℤ × ℤ} (h : hexagonalLattice.Adj a b) : |a.1 - b.1| ≤ 1 := by
  have h' : (|a.1 - b.1| = 1 ∧ a.2 = b.2) ∨
      (a.1 = b.1 ∧ |a.2 - b.2| = 1 ∧ Even (a.1 + min a.2 b.2)) := h
  rcases h' with ⟨h, -⟩ | ⟨h, -, -⟩
  · exact h.le
  · rw [h]; simp

private lemma adj_snd {a b : ℤ × ℤ} (h : hexagonalLattice.Adj a b) : |a.2 - b.2| ≤ 1 := by
  have h' : (|a.1 - b.1| = 1 ∧ a.2 = b.2) ∨
      (a.1 = b.1 ∧ |a.2 - b.2| = 1 ∧ Even (a.1 + min a.2 b.2)) := h
  rcases h' with ⟨-, h⟩ | ⟨-, h, -⟩
  · rw [h]; simp
  · exact h.le

private lemma finite_lists (B : Set (ℤ × ℤ)) (hB : B.Finite) (M : ℕ) :
    {l : List (ℤ × ℤ) | l.length ≤ M ∧ ∀ z ∈ l, z ∈ B}.Finite := by
  induction M with
  | zero =>
    refine (Set.finite_singleton []).subset ?_
    rintro l ⟨h, -⟩
    simpa using h
  | succ M ih =>
    refine ((Set.finite_singleton []).union (hB.image2 (fun z l => z :: l) ih)).subset ?_
    rintro (_ | ⟨z, l⟩) ⟨h1, h2⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨z, h2 z (by simp), l, ⟨by simpa using h1, fun u hu => h2 u (by simp [hu])⟩,
        rfl⟩

/-- Entries of a walk from a standard start with at most `N` edges lie in a box. -/
private lemma box_of_chain {N : ℕ} {s : ℤ × ℤ} {r : List (ℤ × ℤ)}
    (hch : (s :: r).IsChain hexagonalLattice.Adj) (hs : s ∈ starts) (hr : (s :: r).length ≤ N + 1) :
    ∀ z ∈ s :: r, z ∈ (Set.Icc (-(N : ℤ) - 1) (N + 1) ×ˢ Set.Icc (-(N : ℤ)) N) := by
  intro z hz
  have h1 := chain_bound Prod.fst 1 (fun a b h => adj_fst h) r s hch z hz
  have h2 := chain_bound Prod.snd 1 (fun a b h => adj_snd h) r s hch z hz
  simp only [starts, Finset.mem_insert, Finset.mem_singleton] at hs
  rw [List.length_cons] at hr
  rw [abs_le] at h1 h2
  simp only [Set.mem_prod, Set.mem_Icc]
  rcases hs with rfl | rfl <;> simp only at h1 h2 <;> omega

private lemma box_finite (N : ℕ) :
    (Set.Icc (-(N : ℤ) - 1) (N + 1) ×ˢ Set.Icc (-(N : ℤ)) N).Finite :=
  (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)

/-- The last element with a property. -/
private lemma exists_last {α : Type*} (P : α → Prop) : ∀ l : List α, (∃ u ∈ l, P u) →
    ∃ b a c, l = b ++ a :: c ∧ P a ∧ ∀ u ∈ c, ¬ P u
  | [], ⟨u, hu, _⟩ => by simp at hu
  | x :: l, ⟨u, hu, hP⟩ => by
    by_cases h : ∃ u ∈ l, P u
    · obtain ⟨b, a, c, rfl, ha, hc⟩ := exists_last P l h
      exact ⟨x :: b, a, c, rfl, ha, hc⟩
    · push Not at h
      have hx : P x := by
        rcases List.mem_cons.1 hu with rfl | hu
        · exact hP
        · exact absurd hP (h u hu)
      exact ⟨[], x, l, rfl, hx, h⟩

/-- A weighted count bounded through an injective map. -/
private lemma sum_le_of_injOn {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (t : Finset κ)
    (ψ : ι → κ) (f : ι → ℝ) (g : κ → ℝ) (hmaps : ∀ i ∈ s, ψ i ∈ t)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, ψ i = ψ j → i = j) (hfg : ∀ i ∈ s, f i ≤ g (ψ i))
    (hg : ∀ k ∈ t, 0 ≤ g k) : ∑ i ∈ s, f i ≤ ∑ k ∈ t, g k :=
  calc ∑ i ∈ s, f i ≤ ∑ i ∈ s, g (ψ i) := Finset.sum_le_sum hfg
    _ = ∑ k ∈ s.image ψ, g k := (Finset.sum_image hinj).symm
    _ ≤ ∑ k ∈ t, g k := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.2 hmaps) (fun k hk _ => hg k hk)

theorem halfSet_finite (D N : ℕ) :
    {l | IsHalf l ∧ l.headD (0, 0) ∈ starts ∧ l.length ≤ N + 1 ∧
      ∀ u ∈ l, ht u ≤ ht (l.headD (0, 0)) + D}.Finite := by
  refine (finite_lists _ (box_finite N) (N + 1)).subset ?_
  rintro l ⟨⟨-, hch, s, r, rfl, -⟩, hs, hlen, -⟩
  rw [List.headD_cons] at hs
  exact ⟨hlen, box_of_chain hch hs hlen⟩

/-- Half-plane walks from a standard start with at most `N` edges and span at most `D`. -/
noncomputable def halfSet (D N : ℕ) : Finset (List (ℤ × ℤ)) := (halfSet_finite D N).toFinset

theorem mem_halfSet {D N : ℕ} {l : List (ℤ × ℤ)} :
    l ∈ halfSet D N ↔ IsHalf l ∧ l.headD (0, 0) ∈ starts ∧ l.length ≤ N + 1 ∧
      ∀ u ∈ l, ht u ≤ ht (l.headD (0, 0)) + D := by
  exact (halfSet_finite D N).mem_toFinset

theorem bridgeSet_finite (A N : ℕ) :
    {l | IsHalf l ∧ l.headD (0, 0) ∈ starts ∧ l.length ≤ N + 1 ∧
      ht (l.getLastD (0, 0)) = ht (l.headD (0, 0)) + A ∧
      ∀ u ∈ l, ht u ≤ ht (l.getLastD (0, 0))}.Finite := by
  refine (finite_lists _ (box_finite N) (N + 1)).subset ?_
  rintro l ⟨⟨-, hch, s, r, rfl, -⟩, hs, hlen, -⟩
  rw [List.headD_cons] at hs
  exact ⟨hlen, box_of_chain hch hs hlen⟩

/-- Bridges from a standard start with at most `N` edges and span `A`. -/
noncomputable def bridgeSet (A N : ℕ) : Finset (List (ℤ × ℤ)) := (bridgeSet_finite A N).toFinset

theorem mem_bridgeSet {A N : ℕ} {l : List (ℤ × ℤ)} :
    l ∈ bridgeSet A N ↔ IsHalf l ∧ l.headD (0, 0) ∈ starts ∧ l.length ≤ N + 1 ∧
      ht (l.getLastD (0, 0)) = ht (l.headD (0, 0)) + A ∧
      ∀ u ∈ l, ht u ≤ ht (l.getLastD (0, 0)) := by
  exact (bridgeSet_finite A N).mem_toFinset


/-- Cutting a half-plane walk of span `D + 1` after the last highest vertex. -/
private lemma split_mem {D N : ℕ} {l b c : List (ℤ × ℤ)} {a : ℤ × ℤ}
    (hl : l ∈ halfSet (D + 1) N) (he : l = b ++ a :: c)
    (ha : ht a = ht (l.headD (0, 0)) + ((D + 1 : ℕ) : ℤ))
    (hc : ∀ u ∈ c, ¬ ht u = ht (l.headD (0, 0)) + ((D + 1 : ℕ) : ℤ)) :
    b ++ [a] ∈ bridgeSet (D + 1) N ∧ (a :: c).map (gl a) ∈ halfSet D N ∧
      l.length - 1 = ((b ++ [a]).length - 1) + (((a :: c).map (gl a)).length - 1) := by
  subst he
  rw [mem_halfSet] at hl
  obtain ⟨⟨hnd, hch, s, r, hsr, hr⟩, hs, hlen, hspan⟩ := hl
  cases b with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hsr
    obtain ⟨rfl, rfl⟩ := hsr
    simp only [List.nil_append, List.headD_cons] at ha
    omega
  | cons s' b' =>
    simp only [List.cons_append, List.cons.injEq] at hsr
    obtain ⟨rfl, rfl⟩ := hsr
    simp only [List.cons_append, List.headD_cons] at ha hc hs hspan hnd hch hlen
    have e1 : s' :: (b' ++ a :: c) = (s' :: b' ++ [a]) ++ c := by simp
    have e2 : s' :: (b' ++ a :: c) = (s' :: b') ++ (a :: c) := by simp
    have hndb : (s' :: b' ++ [a]).Nodup := by
      rw [e1] at hnd; exact hnd.sublist (List.sublist_append_left _ _)
    have hchb : (s' :: b' ++ [a]).IsChain hexagonalLattice.Adj := by
      rw [e1] at hch; exact hch.left_of_append
    have hndc : (a :: c).Nodup := by
      rw [e2] at hnd; exact hnd.sublist (List.sublist_append_right _ _)
    have hchc : (a :: c).IsChain hexagonalLattice.Adj := by
      rw [e2] at hch; exact hch.right_of_append
    have hlt : ∀ u ∈ c, ht u < ht a := fun u hu => by
      have h1 := hspan u (by simp [hu]); have h2 := hc u hu; omega
    have hgt : ∀ u ∈ c, ht s' < ht u := fun u hu => hr u (by simp [hu])
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_bridgeSet]
      refine ⟨⟨hndb, hchb, s', b' ++ [a], by simp, fun u hu => hr u ?_⟩, ?_, ?_, ?_, ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hu ⊢
        rcases hu with hu | hu
        · exact Or.inl hu
        · exact Or.inr (by simp [hu])
      · simpa using hs
      · simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
      · rw [List.getLastD_concat]; simpa using ha
      · intro u hu
        rw [List.getLastD_concat]
        have : u ∈ s' :: (b' ++ a :: c) := by
          simp only [List.mem_append, List.mem_cons] at hu ⊢
          tauto
        have := hspan u this; omega
    · rw [mem_halfSet]
      refine ⟨⟨hndc.map (gl_injective a),
        List.isChain_map_of_isChain _ (fun _ _ h => adj_gl h) hchc, gl a a,
        c.map (gl a), rfl, ?_⟩, ?_, ?_, ?_⟩
      · intro w hw
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
        rw [ht_gl, ht_gl]; have := hlt v hv; omega
      · show gl a a ∈ starts
        rw [gl, tr_self]; exact std_mem _
      · simp only [List.length_map, List.length_cons, List.length_append] at hlen ⊢; omega
      · intro w hw
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
        show ht (gl a v) ≤ ht (gl a a) + _
        rw [ht_gl, ht_gl]
        rcases List.mem_cons.1 hv with rfl | hv
        · omega
        · have := hgt v hv; omega
    · simp only [List.length_map, List.length_cons, List.length_append, List.length_nil]; omega

/-- The two halves of a self-avoiding walk cut at a lowest vertex `m`, preceded by a lower
neighbour of `m` and translated to a standard start, are half-plane walks. -/
private lemma half_of_low {N : ℕ} {m : ℤ × ℤ} {t : List (ℤ × ℤ)}
    (hch : (m :: t).IsChain hexagonalLattice.Adj) (hnd : (m :: t).Nodup)
    (hmin : ∀ w ∈ m :: t, ht m ≤ ht w) (hlen : t.length ≤ N) :
    (low m :: m :: t).map (tr (low m)) ∈ halfSet (2 * N + 2) (N + 1) := by
  obtain ⟨hadj, hlt, hle⟩ := low_spec m
  have hpn : low m ∉ m :: t := fun h => by have := hmin _ h; omega
  rw [mem_halfSet]
  refine ⟨⟨(List.nodup_cons.2 ⟨hpn, hnd⟩).map (tr_injective _),
    List.isChain_map_of_isChain _ (fun _ _ h => adj_tr h) (List.isChain_cons_cons.2 ⟨hadj, hch⟩),
    tr (low m) (low m), (m :: t).map (tr (low m)), rfl, ?_⟩, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    rw [ht_tr, ht_tr]; have := hmin v hv; omega
  · show tr (low m) (low m) ∈ starts
    rw [tr_self]; exact std_mem _
  · simp only [List.length_map, List.length_cons]; omega
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    show ht (tr (low m) v) ≤ ht (tr (low m) (low m)) + _
    rw [ht_tr, ht_tr]
    have hb := chain_bound ht 2 (fun a b h => (ht_sub_of_adj h).2) t m hch
    rcases List.mem_cons.1 hv with rfl | hv
    · omega
    · have := hb v hv; rw [abs_le] at this; push_cast; omega

/-- Splitting a self-avoiding walk from `(0, 0)` at a lowest vertex. -/
private lemma saw_split {N : ℕ} {u pre post : List (ℤ × ℤ)} {m : ℤ × ℤ}
    (hu : u ∈ (Finset.range (N + 1)).biUnion (saws (0, 0))) (he : u = pre ++ m :: post)
    (hmin : ∀ w ∈ u, ht m ≤ ht w) :
    (low m :: m :: post).map (tr (low m)) ∈ halfSet (2 * N + 2) (N + 1) ∧
    (low m :: m :: pre.reverse).map (tr (low m)) ∈ halfSet (2 * N + 2) (N + 1) ∧
    u.length - 1 + 2 = ((low m :: m :: post).map (tr (low m))).length - 1 +
      (((low m :: m :: pre.reverse).map (tr (low m))).length - 1) ∧
    ((low m :: m :: pre.reverse).map (tr (low m))).getLastD (0, 0) = std (low m) - low m := by
  obtain ⟨n, hn, hu⟩ := Finset.mem_biUnion.1 hu
  rw [Finset.mem_range] at hn
  rw [mem_saws] at hu
  obtain ⟨⟨hhead, hnd, hch⟩, hlen⟩ := hu
  subst he
  simp only [List.length_append, List.length_cons] at hlen
  have e1 : pre ++ m :: post = (pre ++ [m]) ++ post := by simp
  have e2 : m :: pre.reverse = (pre ++ [m]).reverse := by simp
  have hch' : (pre ++ [m]).IsChain hexagonalLattice.Adj := by
    rw [e1] at hch; exact hch.left_of_append
  have hnd' : (pre ++ [m]).Nodup := by
    rw [e1] at hnd; exact hnd.sublist (List.sublist_append_left _ _)
  refine ⟨half_of_low hch.right_of_append (hnd.sublist (List.sublist_append_right _ _))
    (fun w hw => hmin w (List.mem_append_right _ hw)) (by omega), half_of_low ?_ ?_ ?_ ?_, ?_, ?_⟩
  · rw [e2]; exact List.isChain_reverse.2 (hch'.imp fun _ _ h => h.symm)
  · rw [e2]; exact List.nodup_reverse.2 hnd'
  · intro w hw
    apply hmin
    simp only [List.mem_cons, List.mem_reverse] at hw
    simp only [List.mem_append, List.mem_cons]
    tauto
  · simp only [List.length_reverse]; omega
  · simp only [List.length_map, List.length_cons, List.length_reverse, List.length_append]; omega
  · cases pre with
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      show tr (low (0, 0)) (0, 0) = _
      simp [tr]
    | cons q pre' =>
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
      have e3 : (low m :: m :: (q :: pre').reverse).map (tr (low m)) =
          (low m :: m :: pre'.reverse).map (tr (low m)) ++ [tr (low m) q] := by simp
      rw [e3, List.getLastD_concat, hhead]
      simp [tr]

/-- **Hammersley–Welsh**: half-plane walks are bounded by products of bridge counts. -/
theorem half_sum_le (x : ℝ) (hx : 0 ≤ x) (β : ℕ → ℝ)
    (hβ : ∀ A N, ∑ l ∈ bridgeSet A N, x ^ (l.length - 1) ≤ β A) (D N : ℕ) :
    ∑ l ∈ halfSet D N, x ^ (l.length - 1) ≤ 2 * ∏ A ∈ Finset.Icc 1 D, (1 + β A) := by
  have hβ0 : ∀ A, 0 ≤ β A := fun A =>
    le_trans (Finset.sum_nonneg fun l _ => pow_nonneg hx _) (hβ A N)
  induction D with
  | zero =>
    rw [Finset.Icc_eq_empty (by norm_num), Finset.prod_empty, mul_one]
    calc ∑ l ∈ halfSet 0 N, x ^ (l.length - 1)
        ≤ ∑ l ∈ ({[(0, 0)], [(1, 0)]} : Finset (List (ℤ × ℤ))), x ^ (l.length - 1) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro l hl
            rw [mem_halfSet] at hl
            obtain ⟨⟨-, -, s, r, rfl, hr⟩, hs, -, hspan⟩ := hl
            simp only [List.headD_cons] at hs hspan
            have hr0 : r = [] := by
              cases r with
              | nil => rfl
              | cons u r' =>
                have h1 := hr u (by simp)
                have h2 := hspan u (by simp)
                omega
            subst hr0
            simp only [starts, Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl <;> simp
          · intro l _ _; exact pow_nonneg hx _
      _ = 2 := by rw [Finset.sum_pair (by simp)]; norm_num
  | succ D ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ D + 1)]
    have hsub : halfSet D N ⊆ halfSet (D + 1) N := by
      intro l hl
      rw [mem_halfSet] at hl ⊢
      obtain ⟨h1, h2, h3, h4⟩ := hl
      exact ⟨h1, h2, h3, fun u hu => by have := h4 u hu; push_cast; omega⟩
    have hH0 : 0 ≤ ∑ l ∈ halfSet D N, x ^ (l.length - 1) :=
      Finset.sum_nonneg fun l _ => pow_nonneg hx _
    have hdec : ∀ l ∈ halfSet (D + 1) N \ halfSet D N, ∃ b a c, l = b ++ a :: c ∧
        ht a = ht (l.headD (0, 0)) + ((D + 1 : ℕ) : ℤ) ∧
        ∀ u ∈ c, ¬ ht u = ht (l.headD (0, 0)) + ((D + 1 : ℕ) : ℤ) := by
      intro l hl
      rw [Finset.mem_sdiff, mem_halfSet, mem_halfSet] at hl
      obtain ⟨⟨h1, h2, h3, h4⟩, hn⟩ := hl
      refine exists_last (fun u => ht u = ht (l.headD (0, 0)) + ((D + 1 : ℕ) : ℤ)) l ?_
      by_contra hne
      push Not at hne
      exact hn ⟨h1, h2, h3, fun u hu => by have := h4 u hu; have := hne u hu; omega⟩
    choose! B A C hBAC using hdec
    have hX : ∑ l ∈ halfSet (D + 1) N \ halfSet D N, x ^ (l.length - 1) ≤
        β (D + 1) * ∑ l ∈ halfSet D N, x ^ (l.length - 1) := by
      have hprod : ∑ p ∈ bridgeSet (D + 1) N ×ˢ halfSet D N,
          x ^ (p.1.length - 1) * x ^ (p.2.length - 1) =
          (∑ l ∈ bridgeSet (D + 1) N, x ^ (l.length - 1)) *
            ∑ l ∈ halfSet D N, x ^ (l.length - 1) := by
        rw [Finset.sum_mul_sum, Finset.sum_product]
      refine (sum_le_of_injOn _ (bridgeSet (D + 1) N ×ˢ halfSet D N)
        (fun l => (B l ++ [A l], (A l :: C l).map (gl (A l)))) _
        (fun p => x ^ (p.1.length - 1) * x ^ (p.2.length - 1)) ?_ ?_ ?_ ?_).trans ?_
      · intro l hl
        obtain ⟨he, ha, hc⟩ := hBAC l hl
        obtain ⟨h1, h2, -⟩ := split_mem (Finset.mem_sdiff.1 hl).1 he ha hc
        exact Finset.mem_product.2 ⟨h1, h2⟩
      · intro l hl l' hl' h
        obtain ⟨he, -, -⟩ := hBAC l hl
        obtain ⟨he', -, -⟩ := hBAC l' hl'
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        obtain ⟨hb, ha⟩ := List.append_inj' h1 rfl
        have ha' : A l = A l' := by simpa using ha
        rw [ha'] at h2
        have hc := List.map_injective_iff.2 (gl_injective (A l')) h2
        rw [he, he', hb, ha', hc]
      · intro l hl
        obtain ⟨he, ha, hc⟩ := hBAC l hl
        obtain ⟨-, -, h3⟩ := split_mem (Finset.mem_sdiff.1 hl).1 he ha hc
        dsimp only
        rw [h3, pow_add]
      · intro p _
        exact mul_nonneg (pow_nonneg hx _) (pow_nonneg hx _)
      · rw [hprod]; exact mul_le_mul_of_nonneg_right (hβ _ _) hH0
    rw [← Finset.sum_sdiff hsub]
    linarith [mul_le_mul_of_nonneg_left ih (hβ0 (D + 1))]

/-- Self-avoiding walks split into two half-plane walks. -/
theorem saw_sum_le (x : ℝ) (hx : 0 < x) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), ((saws (0, 0) n).card : ℝ) * x ^ n ≤
      (∑ l ∈ halfSet (2 * N + 2) (N + 1), x ^ (l.length - 1)) ^ 2 / x ^ 2 := by
  have hS : ∑ n ∈ Finset.range (N + 1), ((saws (0, 0) n).card : ℝ) * x ^ n =
      ∑ u ∈ (Finset.range (N + 1)).biUnion (saws (0, 0)), x ^ (u.length - 1) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun n _ => ?_
      have : ∀ u ∈ saws (0, 0) n, x ^ (u.length - 1) = x ^ n := fun u hu => by
        rw [(mem_saws.1 hu).2]; simp
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    · intro n _ k _ hnk
      show Disjoint (saws (0, 0) n) (saws (0, 0) k)
      exact Finset.disjoint_left.2 fun u hu hu' => hnk (by rw [mem_saws] at hu hu'; omega)
  have hdec : ∀ u ∈ (Finset.range (N + 1)).biUnion (saws (0, 0)), ∃ pre m post,
      u = pre ++ m :: post ∧ ∀ w ∈ u, ht m ≤ ht w := by
    intro u hu
    obtain ⟨n, -, hu⟩ := Finset.mem_biUnion.1 hu
    have hne : u.toFinset.Nonempty := (List.toFinset_nonempty_iff u).2 (by
      rintro rfl; rw [mem_saws] at hu; simp at hu)
    obtain ⟨m, hm, hmin⟩ := u.toFinset.exists_min_image ht hne
    obtain ⟨pre, post, he⟩ := List.append_of_mem (List.mem_toFinset.1 hm)
    exact ⟨pre, m, post, he, fun w hw => hmin w (List.mem_toFinset.2 hw)⟩
  choose! P M Q hPMQ using hdec
  have hsq : (∑ l ∈ halfSet (2 * N + 2) (N + 1), x ^ (l.length - 1)) ^ 2 =
      ∑ p ∈ halfSet (2 * N + 2) (N + 1) ×ˢ halfSet (2 * N + 2) (N + 1),
        x ^ (p.1.length - 1) * x ^ (p.2.length - 1) := by
    rw [sq, Finset.sum_mul_sum, Finset.sum_product]
  have key := fun u (hu : u ∈ (Finset.range (N + 1)).biUnion (saws (0, 0))) =>
    saw_split hu (hPMQ u hu).1 (hPMQ u hu).2
  rw [hS, le_div_iff₀ (by positivity), Finset.sum_mul, hsq]
  refine sum_le_of_injOn _ _ (fun u => ((low (M u) :: M u :: Q u).map (tr (low (M u))),
      (low (M u) :: M u :: (P u).reverse).map (tr (low (M u))))) _ _ ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨h1, h2, -, -⟩ := key u hu
    exact Finset.mem_product.2 ⟨h1, h2⟩
  · intro u hu u' hu' h
    obtain ⟨-, -, -, hl⟩ := key u hu
    obtain ⟨-, -, -, hl'⟩ := key u' hu'
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hτ : std (low (M u)) - low (M u) = std (low (M u')) - low (M u') := by
      rw [← hl, ← hl', h2]
    have htr : tr (low (M u)) = tr (low (M u')) := funext fun v => by
      show v + _ = v + _; rw [hτ]
    rw [htr] at h1 h2
    have e1 := List.map_injective_iff.2 (tr_injective _) h1
    have e2 := List.map_injective_iff.2 (tr_injective _) h2
    simp only [List.cons.injEq, List.reverse_inj] at e1 e2
    rw [(hPMQ u hu).1, (hPMQ u' hu').1, e1.2.1, e1.2.2, e2.2.2]
  · intro u hu
    obtain ⟨-, -, h3, -⟩ := key u hu
    dsimp only
    rw [← pow_add, h3, pow_add]
  · intro p _
    exact mul_nonneg (pow_nonneg hx.le _) (pow_nonneg hx.le _)

end HexWind

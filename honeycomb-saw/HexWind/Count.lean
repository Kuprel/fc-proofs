module

public import HexWind.Walk
public import HexWind.Sym

/-!
# Counting self-avoiding walks

`numSAWFrom hexagonalLattice s n` counts paths of length `n` from `s`. A path is determined by its
list of vertices, so the count equals the number of lists `saws s n` of `n + 1` distinct vertices,
consecutive ones adjacent, that begin with `s`. The count does not depend on `s` (translations by
vectors with an even coordinate sum, and the point reflection `pref`, are automorphisms), it is
submultiplicative and at least `1`. A walk from `v₀ v₁` with `m ≥ 1` vertices is determined by its
vertices, which form a self-avoiding walk from `v₁`, and its last entry, a neighbour of its last
vertex other than the one before: at most two choices.
-/

@[expose] public section

open Complex Real SelfAvoidingWalk

namespace HexWind

/-- `l` is a self-avoiding walk from `s`: distinct vertices, consecutive ones adjacent, from `s`. -/
def IsSAW (s : ℤ × ℤ) (l : List (ℤ × ℤ)) : Prop :=
  l.head? = some s ∧ l.Nodup ∧ l.IsChain hexagonalLattice.Adj


private lemma adj_close {a c : ℤ × ℤ} (h : hexagonalLattice.Adj a c) :
    a.1 - 1 ≤ c.1 ∧ c.1 ≤ a.1 + 1 ∧ a.2 - 1 ≤ c.2 ∧ c.2 ≤ a.2 + 1 := by
  rcases hexagonalLattice_adj_iff.1 h with e | e | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> dsimp only <;>
    omega

private def box (a : ℤ × ℤ) (L : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (a.1 - L) (a.1 + L) ×ˢ Finset.Icc (a.2 - L) (a.2 + L)

private lemma mem_box {a b : ℤ × ℤ} {L : ℕ} :
    b ∈ box a L ↔ a.1 - L ≤ b.1 ∧ b.1 ≤ a.1 + L ∧ a.2 - L ≤ b.2 ∧ b.2 ≤ a.2 + L := by
  simp [box, Finset.mem_product, Finset.mem_Icc, and_assoc]

private lemma mem_box_of_chain : ∀ (l : List (ℤ × ℤ)) (a : ℤ × ℤ),
    (a :: l).IsChain hexagonalLattice.Adj → ∀ b ∈ a :: l, b ∈ box a l.length
  | [], a, _, b, hb => by
    rw [List.mem_singleton] at hb
    subst hb
    rw [mem_box]
    omega
  | c :: l, a, h, b, hb => by
    have hc := adj_close h.rel
    rcases List.mem_cons.1 hb with rfl | hb
    · rw [mem_box]
      omega
    · have := mem_box_of_chain l c h.of_cons b hb
      rw [mem_box] at this ⊢
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      omega

theorem sawSet_finite (s : ℤ × ℤ) (n : ℕ) : {l | IsSAW s l ∧ l.length = n + 1}.Finite := by
  classical
  have hfin := List.finite_length_eq (box s n) (n + 1)
  refine (hfin.image (List.map Subtype.val)).subset ?_
  rintro l ⟨⟨hh, -, hc⟩, hl⟩
  obtain ⟨a, l', rfl⟩ : ∃ a l', l = a :: l' := by
    cases l with
    | nil => simp at hl
    | cons a l' => exact ⟨a, l', rfl⟩
  simp only [List.head?_cons, Option.some.injEq] at hh
  subst hh
  simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
  have hmem : ∀ b ∈ a :: l', b ∈ box a n := by
    intro b hb
    have := mem_box_of_chain l' a hc b hb
    rwa [hl] at this
  refine ⟨(a :: l').attach.map (fun b => ⟨b.1, hmem b.1 b.2⟩), ?_, ?_⟩
  · simp [hl]
  · rw [List.map_map]
    exact List.attach_map_subtype_val (a :: l')

/-- The self-avoiding walks of length `n` from `s`. -/
noncomputable def saws (s : ℤ × ℤ) (n : ℕ) : Finset (List (ℤ × ℤ)) :=
  (sawSet_finite s n).toFinset

theorem mem_saws {s : ℤ × ℤ} {n : ℕ} {l : List (ℤ × ℤ)} :
    l ∈ saws s n ↔ IsSAW s l ∧ l.length = n + 1 := by
  unfold saws
  rw [Set.Finite.mem_toFinset]
  rfl

theorem numSAWFrom_eq_card (s : ℤ × ℤ) (n : ℕ) :
    numSAWFrom hexagonalLattice s n = (saws s n).card := by
  classical
  unfold numSAWFrom
  rw [← Set.ncard_coe_finset]
  have hinj : Set.InjOn (fun p : Σ u, hexagonalLattice.Walk s u => p.2.support)
      {p | p.2.IsPath ∧ p.2.length = n} := by
    rintro ⟨u, p⟩ - ⟨u', p'⟩ - h
    simp only at h
    have hu : u = u' := by
      rw [← p.getLast_support, ← p'.getLast_support]
      simp only [h]
    subst hu
    rw [SimpleGraph.Walk.ext_support h]
  rw [← hinj.ncard_image]
  congr 1
  ext l
  simp only [Set.mem_image, Finset.mem_coe, mem_saws]
  constructor
  · rintro ⟨⟨u, p⟩, ⟨hp, hlen⟩, rfl⟩
    refine ⟨⟨?_, (SimpleGraph.Walk.isPath_def p).1 hp, p.isChain_adj_support⟩, ?_⟩
    · cases p <;> simp
    · rw [SimpleGraph.Walk.length_support, hlen]
  · rintro ⟨⟨hh, hnd, hc⟩, hl⟩
    have hne : l ≠ [] := by
      rintro rfl
      simp at hl
    have hs : l.head hne = s := by
      cases l with
      | nil => exact absurd rfl hne
      | cons a l => simpa using hh
    refine ⟨⟨l.getLast hne, (SimpleGraph.Walk.ofSupport l hne hc).copy hs rfl⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [SimpleGraph.Walk.isPath_copy, SimpleGraph.Walk.isPath_def,
        SimpleGraph.Walk.support_ofSupport]
      exact hnd
    · rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_ofSupport, hl]
      rfl
    · simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport]

private lemma card_saws_le_of_map {f : ℤ × ℤ → ℤ × ℤ} (hf : Function.Injective f)
    (hadj : ∀ a b, hexagonalLattice.Adj (f a) (f b) ↔ hexagonalLattice.Adj a b)
    (s : ℤ × ℤ) (n : ℕ) : (saws s n).card ≤ (saws (f s) n).card := by
  refine Finset.card_le_card_of_injOn (List.map f) ?_ ?_
  · intro l hl
    obtain ⟨⟨hh, hnd, hc⟩, hlen⟩ := mem_saws.1 hl
    refine mem_saws.2 ⟨⟨?_, hnd.map hf, ?_⟩, by simpa using hlen⟩
    · rw [List.head?_map, hh]
      rfl
    · exact (List.isChain_map f).2 (hc.imp fun a b h => (hadj a b).2 h)
  · intro l _ l' _ h
    exact List.map_injective_iff.2 hf h

private lemma pref_pref (v : ℤ × ℤ) : pref (pref v) = v := by
  obtain ⟨x, y⟩ := v
  simp [pref]

private lemma pref_injective : Function.Injective pref :=
  Function.LeftInverse.injective (g := pref) pref_pref

theorem card_saws_eq (s : ℤ × ℤ) (n : ℕ) : (saws s n).card = (saws (0, 0) n).card := by
  by_cases hs : Even (s.1 + s.2)
  · have hs' : Even ((-s).1 + (-s).2) := by
      rw [Prod.fst_neg, Prod.snd_neg, ← neg_add]
      exact hs.neg
    have h1 := card_saws_le_of_map (f := fun v => v + -s) (add_left_injective _)
      (fun _ _ => adj_add_iff hs') s n
    have h2 := card_saws_le_of_map (f := fun v => v + s) (add_left_injective _)
      (fun _ _ => adj_add_iff hs) (0, 0) n
    have e1 : s + -s = (0, 0) := by ext <;> simp
    have e2 : ((0, 0) : ℤ × ℤ) + s = s := by ext <;> simp
    rw [e1] at h1
    rw [e2] at h2
    omega
  · have ht : Even (((1, 0) - s : ℤ × ℤ).1 + ((1, 0) - s : ℤ × ℤ).2) := by
      rw [Int.even_iff] at hs ⊢
      simp only [Prod.fst_sub, Prod.snd_sub]
      omega
    have hu : Even ((s - (1, 0) : ℤ × ℤ).1 + (s - (1, 0) : ℤ × ℤ).2) := by
      rw [Int.even_iff] at hs ⊢
      simp only [Prod.fst_sub, Prod.snd_sub]
      omega
    have h1 := card_saws_le_of_map (f := fun v => pref (v + ((1, 0) - s)))
      (pref_injective.comp (add_left_injective _))
      (fun _ _ => adj_pref_iff.trans (adj_add_iff ht)) s n
    have h2 := card_saws_le_of_map (f := fun v => pref v + (s - (1, 0)))
      ((add_left_injective _).comp pref_injective)
      (fun _ _ => (adj_add_iff hu).trans adj_pref_iff) (0, 0) n
    have e1 : pref (s + ((1, 0) - s)) = (0, 0) := by
      obtain ⟨x, y⟩ := s
      simp [pref]
    have e2 : pref (0, 0) + (s - (1, 0)) = s := by
      obtain ⟨x, y⟩ := s
      simp [pref]
    rw [e1] at h1
    rw [e2] at h2
    omega

theorem card_saws_add_le (m n : ℕ) :
    (saws (0, 0) (m + n)).card ≤ (saws (0, 0) m).card * (saws (0, 0) n).card := by
  classical
  have key : (saws (0, 0) (m + n)).card ≤
      ((saws (0, 0) m).sigma fun p => saws (p.getD m (0, 0)) n).card := by
    refine Finset.card_le_card_of_injOn
      (fun l => (⟨l.take (m + 1), l.drop m⟩ : Σ _ : List (ℤ × ℤ), List (ℤ × ℤ))) ?_ ?_
    · intro l hl
      obtain ⟨⟨hh, hnd, hc⟩, hlen⟩ := mem_saws.1 hl
      rw [Finset.mem_coe, Finset.mem_sigma]
      have hm : m < l.length := by omega
      refine ⟨mem_saws.2 ⟨⟨?_, hnd.sublist (List.take_sublist _ _), hc.take _⟩, ?_⟩,
        mem_saws.2 ⟨⟨?_, hnd.sublist (List.drop_sublist _ _), hc.drop _⟩, ?_⟩⟩
      · rw [List.head?_take]
        simp [hh]
      · simp only [List.length_take]
        omega
      · rw [List.head?_drop, List.getD_eq_getElem?_getD, List.getElem?_take,
          List.getElem?_eq_getElem hm]
        simp
      · simp only [List.length_drop]
        omega
    · intro l _ l' _ h
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      obtain ⟨h1, h2⟩ := h
      have h3 : l.take m = l'.take m := by
        have := congrArg (List.take m) h1
        simpa [List.take_take] using this
      rw [← List.take_append_drop m l, ← List.take_append_drop m l', h2, h3]
  rw [Finset.card_sigma, Finset.sum_congr rfl (fun p _ => card_saws_eq _ n), Finset.sum_const,
    smul_eq_mul] at key
  exact key

theorem one_le_card_saws (n : ℕ) : 1 ≤ (saws (0, 0) n).card := by
  refine Finset.card_pos.2 ⟨(List.range (n + 1)).map (fun k : ℕ => ((k : ℤ), (0 : ℤ))),
    mem_saws.2 ⟨⟨?_, ?_, ?_⟩, by simp⟩⟩
  · simp [List.range_succ_eq_map]
  · exact List.nodup_range.map (fun a b h => by simpa using h)
  · rw [List.isChain_map, List.isChain_range_succ]
    intro k _
    rw [hexagonalLattice_adj_iff]
    left
    simp

private lemma eq_cons_verts {D : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} (hw : IsWalk D w) :
    w = (v₀ :: verts w) ++ [endB w] := by
  have h := dropLast_append_endB (w := w) (by obtain ⟨r, rfl⟩ := hw.start; simp)
  obtain ⟨r, rfl⟩ := hw.start
  conv_lhs => rw [← h]
  simp [verts]

private lemma length_verts {D : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} (hw : IsWalk D w) :
    (verts w).length = nv w := by
  have := hw.two_le_length
  simp only [verts, nv, List.length_dropLast, List.length_tail]
  omega

private lemma wseq_eq_getD {D : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} (hw : IsWalk D w) {k : ℕ}
    (hk : k ≤ nv w) : wseq w k = (v₀ :: verts w).getD k (0, 0) := by
  have hlen := length_verts hw
  unfold wseq
  conv_lhs => rw [eq_cons_verts hw]
  rw [List.getD_append _ _ _ _ (by simp only [List.length_cons]; omega)]

private lemma eq_nil_of_nv {D : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} (hw : IsWalk D w)
    (h : nv w = 0) : w = [v₀, v₁] := by
  obtain ⟨r, rfl⟩ := hw.start
  cases r with
  | nil => rfl
  | cons x r => simp [nv] at h

private lemma verts_mem_saws {D : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} (hw : IsWalk D w) {n : ℕ}
    (hn : nv w = n + 1) : verts w ∈ saws v₁ n := by
  rw [mem_saws]
  refine ⟨⟨?_, hw.nodup, ?_⟩, ?_⟩
  · obtain ⟨r, rfl⟩ := hw.start
    cases r with
    | nil => simp [nv] at hn
    | cons x r => simp [verts]
  · have hc : ((v₀ :: verts w) ++ [endB w]).IsChain hexagonalLattice.Adj := by
      rw [← eq_cons_verts hw]
      exact hw.chain
    exact (List.isChain_append.1 hc).1.tail
  · rw [length_verts hw, hn]

private def nbrs (a : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(a.1 + 1, a.2), (a.1 - 1, a.2), if Even (a.1 + a.2) then (a.1, a.2 + 1) else (a.1, a.2 - 1)}

private lemma mem_nbrs {a u : ℤ × ℤ} (h : hexagonalLattice.Adj a u) : u ∈ nbrs a := by
  rcases hexagonalLattice_adj_iff.1 h with e | e | ⟨he, e⟩ | ⟨he, e⟩
  · simp [nbrs, e]
  · simp [nbrs, e]
  · simp [nbrs, e, he]
  · simp [nbrs, e, he]

private lemma card_fiber_le_two (S : Finset (List (ℤ × ℤ)))
    (hS : ∀ w ∈ S, IsWalk {v | 0 ≤ v.2} w) (n : ℕ) (q : List (ℤ × ℤ)) :
    ((S.filter fun w => nv w = n + 1).filter fun w => verts w = q).card ≤ 2 := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, a = (v₀ :: q).getD (n + 1) (0, 0) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = (v₀ :: q).getD n (0, 0) := ⟨_, rfl⟩
  have key : ∀ w ∈ (S.filter fun w => nv w = n + 1).filter fun w => verts w = q,
      w = (v₀ :: q) ++ [endB w] ∧ hexagonalLattice.Adj a (endB w) ∧ endB w ≠ p ∧
        hexagonalLattice.Adj a p := by
    intro w hw
    simp only [Finset.mem_filter] at hw
    obtain ⟨⟨hwS, hn⟩, hq⟩ := hw
    have hW := hS w hwS
    have hlen : w.length = n + 3 := by
      have := hW.two_le_length
      unfold nv at hn
      omega
    have ha' : wseq w (n + 1) = a := by rw [wseq_eq_getD hW (by omega), hq, ha]
    have hp' : wseq w n = p := by rw [wseq_eq_getD hW (by omega), hq, hp]
    have hb : endB w = wseq w (n + 2) := by rw [endB_eq_wseq hW.two_le_length, hn]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hq]
      exact eq_cons_verts hW
    · rw [← ha', hb]
      exact hW.adj (by omega)
    · rw [← hp', hb]
      exact (hW.noRev n (by omega)).symm
    · rw [← ha', ← hp']
      exact (hW.adj (k := n) (by omega)).symm
  rcases Finset.eq_empty_or_nonempty
      ((S.filter fun w => nv w = n + 1).filter fun w => verts w = q) with hF | ⟨w₀, hw₀⟩
  · rw [hF]
    simp
  have hpa : p ∈ nbrs a := mem_nbrs (key w₀ hw₀).2.2.2
  calc _ ≤ ((nbrs a).erase p).card := by
        refine Finset.card_le_card_of_injOn endB ?_ ?_
        · intro w hw
          obtain ⟨-, h1, h2, -⟩ := key w hw
          exact Finset.mem_erase.2 ⟨h2, mem_nbrs h1⟩
        · intro w hw w' hw' h
          rw [(key w hw).1, (key w' hw').1, h]
    _ ≤ 2 := by
        have h3 : (nbrs a).card ≤ 3 := Finset.card_le_three
        rw [Finset.card_erase_of_mem hpa]
        omega

private lemma card_filter_le (S : Finset (List (ℤ × ℤ)))
    (hS : ∀ w ∈ S, IsWalk {v | 0 ≤ v.2} w) (n : ℕ) :
    (S.filter fun w => nv w = n + 1).card ≤ 2 * (saws (0, 0) n).card := by
  classical
  rw [← card_saws_eq v₁ n]
  refine Finset.card_le_mul_card_image_of_maps_to (f := verts) ?_ 2 ?_
  · intro w hw
    rw [Finset.mem_filter] at hw
    exact verts_mem_saws (hS w hw.1) hw.2
  · intro q _
    exact card_fiber_le_two S hS n q

/-- Walks from `v₀ v₁` in the rows `y ≥ 0` with at most `N + 1` vertices have weighted count at most
`1 + 2 ∑_{n ≤ N} c_n x_c^{n+1}`. -/
theorem walk_sum_le (S : Finset (List (ℤ × ℤ))) (hS : ∀ w ∈ S, IsWalk {v | 0 ≤ v.2} w) (N : ℕ)
    (hN : ∀ w ∈ S, nv w ≤ N + 1) :
    ∑ w ∈ S, xc ^ nv w ≤
      1 + 2 * ∑ n ∈ Finset.range (N + 1), ((saws (0, 0) n).card : ℝ) * xc ^ (n + 1) := by
  have hmaps : ∀ w ∈ S, nv w ∈ Finset.range (N + 2) := fun w hw =>
    Finset.mem_range.2 (by have := hN w hw; omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_range_succ']
  have h0 : ∑ w ∈ S with nv w = 0, xc ^ nv w ≤ 1 := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))
      (fun w hw => by rw [(Finset.mem_filter.1 hw).2, pow_zero])]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_one.2 (fun a ha b hb => by
      rw [Finset.mem_filter] at ha hb
      rw [eq_nil_of_nv (hS a ha.1) ha.2, eq_nil_of_nv (hS b hb.1) hb.2])
  have h1 : ∀ n, ∑ w ∈ S with nv w = n + 1, xc ^ nv w ≤
      2 * ((saws (0, 0) n).card : ℝ) * xc ^ (n + 1) := by
    intro n
    rw [Finset.sum_congr rfl (g := fun _ => xc ^ (n + 1))
      (fun w hw => by rw [(Finset.mem_filter.1 hw).2]), Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg xc_pos.le _)
    exact_mod_cast card_filter_le S hS n
  calc _ ≤ ∑ n ∈ Finset.range (N + 1), 2 * ((saws (0, 0) n).card : ℝ) * xc ^ (n + 1) + 1 :=
        add_le_add (Finset.sum_le_sum fun n _ => h1 n) h0
    _ = _ := by
        rw [add_comm, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun n _ => by ring

end HexWind

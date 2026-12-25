/-
Copyright 2026 Brett Kuprel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import E589.Defs

/-!
# One step of the container method

Let `R` be a symmetric ternary relation on a finite set `X`. A small family of subsets of `X`, each
with at most `63 / 64` of the triples of `X`, covers all independent sets.
-/

@[expose] public section

open Finset

namespace Erdos589

variable {V : Type*} [DecidableEq V]

namespace Step

/-- The states reached from `s₀` in at most `k` steps with elements of `X`. -/
def fam {S : Type*} [DecidableEq S] (X : Finset V) (step : V → S → S) (s₀ : S) : ℕ → Finset S
  | 0 => {s₀}
  | k + 1 => fam X step s₀ k ∪ (fam X step s₀ k ×ˢ X).image fun p => step p.2 p.1

omit [DecidableEq V] in
/-- At most `(#X + 1) ^ k` states are reached in `k` steps. -/
lemma card_fam {S : Type*} [DecidableEq S] (X : Finset V) (step : V → S → S) (s₀ : S) (k : ℕ) :
    #(fam X step s₀ k) ≤ (#X + 1) ^ k := by
  induction k with
  | zero => simp [fam]
  | succ k ih =>
    calc #(fam X step s₀ (k + 1)) ≤ #(fam X step s₀ k) + #(fam X step s₀ k) * #X := by
          refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
          exact card_image_le.trans (card_product _ _).le
      _ = #(fam X step s₀ k) * (#X + 1) := by ring
      _ ≤ (#X + 1) ^ (k + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih

omit [DecidableEq V] in
/-- If every state that satisfies `P` but not `stop` has a next state on which `f` is larger by
`c`, then after `k` steps a state with `stop` or with `k * c ≤ f` is reached. -/
lemma exists_mem_fam {S : Type*} [DecidableEq S] (X : Finset V) (step : V → S → S) (s₀ : S)
    (P stop : S → Prop) (f : S → ℕ) (c : ℝ) (h0 : P s₀)
    (hs : ∀ s, P s → ¬ stop s → ∃ v ∈ X, P (step v s) ∧ (f s : ℝ) + c ≤ f (step v s)) (k : ℕ) :
    ∃ s ∈ fam X step s₀ k, P s ∧ (stop s ∨ k * c ≤ f s) := by
  induction k with
  | zero => exact ⟨s₀, by simp [fam], h0, Or.inr (by simp)⟩
  | succ k ih =>
    obtain ⟨s, hsm, hP, h⟩ := ih
    by_cases hst : stop s
    · exact ⟨s, mem_union_left _ hsm, hP, Or.inl hst⟩
    · obtain ⟨v, hv, hP', hf⟩ := hs s hP hst
      refine ⟨step v s, mem_union_right _ (mem_image.2 ⟨(s, v), mk_mem_product hsm hv, rfl⟩),
        hP', Or.inr ?_⟩
      have := h.resolve_left hst
      push_cast
      linarith

/-- The neighbours of `x` in the graph `G`. -/
def nb (X : Finset V) (G : Finset (V × V)) (x : V) : Finset V := {y ∈ X | (x, y) ∈ G}

/-- The number of pairs that form a triple with `x`. -/
def dg (R : V → V → V → Prop) [∀ x y z, Decidable (R x y z)] (X : Finset V) (x : V) : ℕ :=
  #{p ∈ X ×ˢ X | R x p.1 p.2}

open scoped Classical in
/-- The pairs which `v` adds to the graph `G`: neither end has a large degree in `G`. -/
noncomputable def new (R : V → V → V → Prop) [∀ x y z, Decidable (R x y z)] (X : Finset V) (θ : ℝ)
    (v : V) (G : Finset (V × V)) : Finset (V × V) :=
  {p ∈ X ×ˢ X | R v p.1 p.2 ∧ p ∉ G ∧ (#(nb X G p.1) : ℝ) < θ * dg R X p.1 ∧
    (#(nb X G p.2) : ℝ) < θ * dg R X p.2}

lemma card_graph {X : Finset V} {G : Finset (V × V)} (hG : G ⊆ X ×ˢ X) :
    #G = ∑ x ∈ X, #(nb X G x) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := X)
    fun p hp => (mem_product.1 (hG hp)).1]
  refine sum_congr rfl fun x _ => ?_
  refine card_nbij' Prod.snd (fun y => (x, y)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    obtain ⟨h₁, rfl⟩ := mem_filter.1 h
    exact mem_filter.2 ⟨(mem_product.1 (hG h₁)).2, h₁⟩
  · intro y h
    exact mem_filter.2 ⟨(mem_filter.1 h).2, rfl⟩
  · rintro ⟨a, b⟩ h
    obtain ⟨h₁, rfl⟩ := mem_filter.1 h
    rfl
  · intro y _
    rfl

variable (R : V → V → V → Prop) [∀ x y z, Decidable (R x y z)]

lemma card_first {X S : Finset V} (hS : S ⊆ X) :
    #{p ∈ triples R X | p.1 ∈ S} = ∑ x ∈ S, dg R X x := by
  rw [card_eq_sum_card_fiberwise (s := {p ∈ triples R X | p.1 ∈ S}) (f := Prod.fst) (t := S)
    fun p hp => (mem_filter.1 hp).2]
  refine sum_congr rfl fun x hx => ?_
  refine card_nbij' Prod.snd (fun y => (x, y)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    obtain ⟨h₁, rfl⟩ := mem_filter.1 h
    obtain ⟨h₂, h₃⟩ := mem_filter.1 (mem_filter.1 h₁).1
    exact mem_filter.2 ⟨(mem_product.1 h₂).2, h₃⟩
  · intro y h
    obtain ⟨h, h'⟩ := mem_filter.1 h
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨mk_mem_product (hS hx) h, h'⟩, hx⟩, rfl⟩
  · rintro ⟨a, b⟩ h
    obtain ⟨h₁, rfl⟩ := mem_filter.1 h
    rfl
  · intro y _
    rfl

/-- If the graph `G` is small and all elements of `D` add few pairs, then `D` has few triples. -/
lemma bound_one (h12 : ∀ x y z, R x y z → R y x z) (h23 : ∀ x y z, R x y z → R x z y)
    (X : Finset V) (Δ : ℕ) (hΔ : ∀ x ∈ X, ∀ y ∈ X, #{z ∈ X | R x y z} ≤ Δ) (hX : 0 < #X)
    (θ : ℝ) (hθ : 0 < θ) (h3 : θ * Δ ≤ 1) (G : Finset (V × V)) (hG : G ⊆ X ×ˢ X)
    (hG0 : (#G : ℝ) ≤ θ * #(triples R X) / 16) (D : Finset V) (hD : D ⊆ X)
    (hη : ∀ v ∈ D, (#(new R X θ v G) : ℝ) ≤ #(triples R X) / (4 * #X)) :
    64 * #(triples R D) ≤ 63 * #(triples R X) := by
  classical
  set t := #(triples R X) with ht
  let B : Finset V := {x ∈ X | θ * dg R X x ≤ #(nb X G x)}
  have hBX : B ⊆ X := filter_subset _ _
  let T1 : Finset (V × V × V) := D.biUnion fun v => (new R X θ v G).image fun p => (v, p)
  let T2 : Finset (V × V × V) := G.biUnion fun p => ({v ∈ X | R p.1 p.2 v}).image fun v => (v, p)
  let T3 : Finset (V × V × V) := {p ∈ triples R X | p.1 ∈ B}
  have hsub : triples R D ⊆ (T1 ∪ T2) ∪ (T3.image (fun p => (p.2.1, p.1, p.2.2)) ∪
      T3.image (fun p => (p.2.1, p.2.2, p.1))) := by
    rintro ⟨v, y, z⟩ hp
    obtain ⟨hp, hR⟩ := mem_filter.1 hp
    simp only [mem_product] at hp hR
    obtain ⟨hv, hy, hz⟩ := hp
    have hyz : (y, z) ∈ X ×ˢ X := mk_mem_product (hD hy) (hD hz)
    by_cases h1 : (y, z) ∈ G
    · refine mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨(y, z), h1, ?_⟩))
      exact mem_image.2 ⟨v, mem_filter.2 ⟨hD hv, h23 _ _ _ (h12 _ _ _ hR)⟩, rfl⟩
    by_cases h2 : y ∈ B
    · refine mem_union_right _ (mem_union_left _ (mem_image.2 ⟨(y, v, z), ?_, rfl⟩))
      exact mem_filter.2 ⟨mem_filter.2 ⟨mk_mem_product (hD hy) (mk_mem_product (hD hv) (hD hz)),
        h12 _ _ _ hR⟩, h2⟩
    by_cases h3 : z ∈ B
    · refine mem_union_right _ (mem_union_right _ (mem_image.2 ⟨(z, v, y), ?_, rfl⟩))
      exact mem_filter.2 ⟨mem_filter.2 ⟨mk_mem_product (hD hz) (mk_mem_product (hD hv) (hD hy)),
        h12 _ _ _ (h23 _ _ _ hR)⟩, h3⟩
    refine mem_union_left _ (mem_union_left _ (mem_biUnion.2 ⟨v, hv, ?_⟩))
    refine mem_image.2 ⟨(y, z), mem_filter.2 ⟨hyz, hR, h1, ?_, ?_⟩, rfl⟩
    · exact lt_of_not_ge fun h => h2 (mem_filter.2 ⟨hD hy, h⟩)
    · exact lt_of_not_ge fun h => h3 (mem_filter.2 ⟨hD hz, h⟩)
  have hXr : (0 : ℝ) < #X := by exact_mod_cast hX
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have c1 : (#T1 : ℝ) ≤ t / 4 := by
    have a : (#T1 : ℝ) ≤ ∑ v ∈ D, (#(new R X θ v G) : ℝ) := by
      exact_mod_cast card_biUnion_le.trans (sum_le_sum fun v _ => card_image_le)
    have b : ∑ v ∈ D, (#(new R X θ v G) : ℝ) ≤ #D * (t / (4 * #X)) := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ hη
    have c : (#D : ℝ) ≤ #X := by exact_mod_cast card_le_card hD
    calc (#T1 : ℝ) ≤ #D * (t / (4 * #X)) := a.trans b
      _ ≤ #X * (t / (4 * #X)) := by gcongr
      _ = t / 4 := by field_simp
  have c2 : (#T2 : ℝ) ≤ t / 16 := by
    have a : #T2 ≤ #G * Δ := by
      refine card_biUnion_le_card_mul _ _ _ fun p hp => ?_
      have := mem_product.1 (hG hp)
      exact card_image_le.trans (hΔ _ this.1 _ this.2)
    calc (#T2 : ℝ) ≤ #G * Δ := by exact_mod_cast a
      _ ≤ θ * t / 16 * Δ := by gcongr
      _ = θ * Δ * (t / 16) := by ring
      _ ≤ 1 * (t / 16) := by gcongr
      _ = t / 16 := one_mul _
  have c3 : (#T3 : ℝ) ≤ t / 16 := by
    have a : θ * #T3 ≤ #G := by
      rw [card_first R hBX, card_graph hG]
      push_cast
      rw [mul_sum]
      calc ∑ x ∈ B, θ * (dg R X x : ℝ) ≤ ∑ x ∈ B, (#(nb X G x) : ℝ) :=
            sum_le_sum fun x hx => (mem_filter.1 hx).2
        _ ≤ ∑ x ∈ X, (#(nb X G x) : ℝ) :=
            sum_le_sum_of_subset_of_nonneg hBX fun _ _ _ => Nat.cast_nonneg _
    have b : θ * #T3 ≤ θ * (t / 16) := by linarith
    exact le_of_mul_le_mul_left b hθ
  have c4 : #(triples R D) ≤ (#T1 + #T2) + (#T3 + #T3) :=
    (card_le_card hsub).trans <| (card_union_le _ _).trans <| Nat.add_le_add
      (card_union_le _ _) ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have c5 : (#(triples R D) : ℝ) ≤ (#T1 + #T2) + (#T3 + #T3) := by exact_mod_cast c4
  have : (64 : ℝ) * #(triples R D) ≤ 63 * t := by linarith
  exact_mod_cast this

/-- If the graph `G` is large and all elements of `D` have few neighbours outside of `W`, then many
triples of `X` are not triples of `D`. -/
lemma bound_two (X : Finset V) (Δ : ℕ) (hX : 0 < #X) (θ : ℝ) (hθ : 0 < θ)
    (h2 : 128 * (Δ : ℝ) * #X ≤ θ * #(triples R X)) (G : Finset (V × V)) (hG : G ⊆ X ×ˢ X)
    (hsym : ∀ x y, (x, y) ∈ G → (y, x) ∈ G)
    (hdeg : ∀ x ∈ X, (#(nb X G x) : ℝ) ≤ θ * dg R X x + Δ)
    (hG0 : θ * #(triples R X) / 16 ≤ (#G : ℝ)) (W D : Finset V) (hW : W ⊆ X) (hD : D ⊆ X \ W)
    (hψ : ∀ v ∈ D, (#(nb X G v \ W) : ℝ) ≤ θ * #(triples R X) / (64 * #X)) :
    64 * #(triples R D) ≤ 63 * #(triples R X) := by
  set t := #(triples R X) with ht
  have hDX : D ⊆ X := hD.trans sdiff_subset
  have hXr : (0 : ℝ) < #X := by exact_mod_cast hX
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have c1 : #(triples R D) + ∑ x ∈ X \ D, dg R X x ≤ t := by
    rw [← card_first R sdiff_subset, ← card_union_of_disjoint]
    · refine card_le_card (union_subset ?_ (filter_subset _ _))
      exact filter_subset_filter _ (product_subset_product hDX (product_subset_product hDX hDX))
    · refine disjoint_left.2 fun p hp hp' => ?_
      exact (mem_sdiff.1 (mem_filter.1 hp').2).2 (mem_product.1 (mem_filter.1 hp).1).1
  have c2 : ∑ x ∈ D, #(nb X G x ∩ W) ≤ ∑ x ∈ X \ D, #(nb X G x) := by
    calc ∑ x ∈ D, #(nb X G x ∩ W) ≤ ∑ x ∈ D, #{w ∈ W | (x, w) ∈ G} := by
          refine sum_le_sum fun x _ => card_le_card fun w hw => ?_
          obtain ⟨h, h'⟩ := mem_inter.1 hw
          exact mem_filter.2 ⟨h', (mem_filter.1 h).2⟩
      _ = ∑ w ∈ W, #{x ∈ D | (x, w) ∈ G} :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun x w => (x, w) ∈ G
      _ ≤ ∑ w ∈ W, #(nb X G w) := by
          refine sum_le_sum fun w _ => card_le_card fun x hx => ?_
          obtain ⟨h, h'⟩ := mem_filter.1 hx
          exact mem_filter.2 ⟨hDX h, hsym _ _ h'⟩
      _ ≤ ∑ x ∈ X \ D, #(nb X G x) := by
          refine sum_le_sum_of_subset fun w hw => mem_sdiff.2 ⟨hW hw, fun h => ?_⟩
          exact (mem_sdiff.1 (hD h)).2 hw
  have c3 : ∑ x ∈ D, (#(nb X G x \ W) : ℝ) ≤ θ * t / 64 := by
    calc ∑ x ∈ D, (#(nb X G x \ W) : ℝ) ≤ #D * (θ * t / (64 * #X)) := by
          rw [← nsmul_eq_mul]
          exact sum_le_card_nsmul _ _ _ hψ
      _ ≤ #X * (θ * t / (64 * #X)) := by
          have c : (#D : ℝ) ≤ #X := by exact_mod_cast card_le_card hDX
          gcongr
      _ = θ * t / 64 := by field_simp
  have c4 : (#G : ℝ) = ∑ x ∈ X \ D, (#(nb X G x) : ℝ) +
      (∑ x ∈ D, (#(nb X G x ∩ W) : ℝ) + ∑ x ∈ D, (#(nb X G x \ W) : ℝ)) := by
    rw [card_graph hG, ← sum_sdiff hDX, ← sum_add_distrib]
    push_cast
    congr 1
    refine sum_congr rfl fun x _ => ?_
    exact_mod_cast (card_inter_add_card_sdiff _ _).symm
  have c5 : ∑ x ∈ X \ D, (#(nb X G x) : ℝ) ≤ θ * ∑ x ∈ X \ D, (dg R X x : ℝ) + #X * Δ := by
    calc ∑ x ∈ X \ D, (#(nb X G x) : ℝ) ≤ ∑ x ∈ X \ D, (θ * dg R X x + Δ) :=
          sum_le_sum fun x hx => hdeg x (mem_sdiff.1 hx).1
      _ = θ * ∑ x ∈ X \ D, (dg R X x : ℝ) + #(X \ D) * Δ := by
          rw [sum_add_distrib, mul_sum, sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          have c : (#(X \ D) : ℝ) ≤ #X := by exact_mod_cast card_le_card sdiff_subset
          gcongr
  have c2' : ∑ x ∈ D, (#(nb X G x ∩ W) : ℝ) ≤ ∑ x ∈ X \ D, (#(nb X G x) : ℝ) := by
    exact_mod_cast c2
  have c1' : (#(triples R D) : ℝ) + ∑ x ∈ X \ D, (dg R X x : ℝ) ≤ t := by exact_mod_cast c1
  have c6 : (t : ℝ) / 64 ≤ ∑ x ∈ X \ D, (dg R X x : ℝ) := by
    refine le_of_mul_le_mul_left ?_ hθ
    linarith
  have : (64 : ℝ) * #(triples R D) ≤ 63 * t := by linarith
  exact_mod_cast this

/-- The properties of the graphs in the first phase, for an independent set `I`. -/
structure Good (X : Finset V) (θ : ℝ) (Δ : ℕ) (I : Finset V) (G : Finset (V × V)) : Prop where
  sub : G ⊆ X ×ˢ X
  symm : ∀ x y, (x, y) ∈ G → (y, x) ∈ G
  deg : ∀ x ∈ X, (#(nb X G x) : ℝ) ≤ θ * dg R X x + Δ
  indep : ∀ x y, (x, y) ∈ G → x ∈ I → y ∉ I

variable {R}

/-- One step of the first phase keeps the properties. -/
lemma Good.union_new (h23 : ∀ x y z, R x y z → R x z y)
    {X : Finset V} {Δ : ℕ} (hΔ : ∀ x ∈ X, ∀ y ∈ X, #{z ∈ X | R x y z} ≤ Δ)
    {θ : ℝ} {I : Finset V} (hIX : I ⊆ X) (hI : Indep R I) {G : Finset (V × V)}
    (hG : Good R X θ Δ I G) {v : V} (hv : v ∈ I) : Good R X θ Δ I (G ∪ new R X θ v G) where
  sub := union_subset hG.sub (filter_subset _ _)
  symm x y h := by
    rcases mem_union.1 h with h | h
    · exact mem_union_left _ (hG.symm _ _ h)
    · obtain ⟨h, h1, h2, h3, h4⟩ := mem_filter.1 h
      have h := mem_product.1 h
      exact mem_union_right _ (mem_filter.2 ⟨mk_mem_product h.2 h.1, h23 _ _ _ h1,
        fun h => h2 (hG.symm _ _ h), h4, h3⟩)
  indep x y h hx hy := by
    rcases mem_union.1 h with h | h
    · exact hG.indep _ _ h hx hy
    · exact hI v hv x hx y hy (mem_filter.1 h).2.1
  deg x hx := by
    by_cases hB : (#(nb X G x) : ℝ) < θ * dg R X x
    · have h1 : nb X (G ∪ new R X θ v G) x ⊆ nb X G x ∪ {z ∈ X | R v x z} := by
        intro y hy
        obtain ⟨hy, h⟩ := mem_filter.1 hy
        rcases mem_union.1 h with h | h
        · exact mem_union_left _ (mem_filter.2 ⟨hy, h⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨hy, (mem_filter.1 h).2.1⟩)
      have h2 : #(nb X (G ∪ new R X θ v G) x) ≤ #(nb X G x) + Δ :=
        (card_le_card h1).trans <| (card_union_le _ _).trans <|
          Nat.add_le_add_left (hΔ v (hIX hv) x hx) _
      have h3 : (#(nb X (G ∪ new R X θ v G) x) : ℝ) ≤ #(nb X G x) + Δ := by exact_mod_cast h2
      linarith
    · have h1 : nb X (G ∪ new R X θ v G) x ⊆ nb X G x := by
        intro y hy
        obtain ⟨hy, h⟩ := mem_filter.1 hy
        rcases mem_union.1 h with h | h
        · exact mem_filter.2 ⟨hy, h⟩
        · exact absurd (mem_filter.1 h).2.2.2.1 hB
      exact le_trans (by exact_mod_cast card_le_card h1) (hG.deg x hx)

end Step

open Step

/-- One step of the container method for a symmetric ternary relation in which two elements have at
most `Δ` common partners. -/
theorem exists_containers_step (R : V → V → V → Prop) [∀ x y z, Decidable (R x y z)]
    (h12 : ∀ x y z, R x y z → R y x z) (h23 : ∀ x y z, R x y z → R x z y)
    (X : Finset V) (Δ : ℕ) (hΔ : ∀ x ∈ X, ∀ y ∈ X, #{z ∈ X | R x y z} ≤ Δ)
    (ht : 0 < #(triples R X)) (θ : ℝ) (hθ : 0 < θ)
    (h1 : 64 * (#X : ℝ) ≤ θ ^ 2 * #(triples R X))
    (h2 : 128 * (Δ : ℝ) * #X ≤ θ * #(triples R X)) (h3 : θ * Δ ≤ 1)
    (q : ℕ) (hq : 2 * θ * #X + 3 ≤ q) :
    ∃ 𝒟 : Finset (Finset V), #𝒟 ≤ (#X + 1) ^ q ∧
      (∀ D ∈ 𝒟, D ⊆ X ∧ 64 * #(triples R D) ≤ 63 * #(triples R X)) ∧
      ∀ I ⊆ X, Indep R I → ∃ D ∈ 𝒟, I ⊆ D := by
  classical
  set t := #(triples R X) with htt
  have hX : 0 < #X := by
    obtain ⟨p, hp⟩ := card_pos.1 ht
    exact card_pos.2 ⟨p.1, (mem_product.1 (mem_filter.1 hp).1).1⟩
  have hXr : (0 : ℝ) < #X := by exact_mod_cast hX
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  set η : ℝ := t / (4 * #X) with hη
  set ψ : ℝ := θ * t / (64 * #X) with hψ
  set q₁ := ⌈θ * #X / 4⌉₊ with hq₁
  set q₂ := ⌈θ * #X⌉₊ with hq₂
  let 𝒢 := fam X (fun v G => G ∪ new R X θ v G) ∅ q₁
  let 𝒲 : Finset (V × V) → Finset (Finset V) := fun G =>
    fam X (fun v W => W ∪ (nb X G v \ W)) ∅ q₂
  let D₁ : Finset (V × V) → Finset V := fun G => {v ∈ X | (#(new R X θ v G) : ℝ) < η}
  let D₂ : Finset (V × V) → Finset V → Finset V := fun G W =>
    {v ∈ X \ W | (#(nb X G v \ W) : ℝ) < ψ}
  refine ⟨{D ∈ 𝒢.image D₁ ∪ 𝒢.biUnion fun G => (𝒲 G).image (D₂ G) |
    D ⊆ X ∧ 64 * #(triples R D) ≤ 63 * t}, ?_, fun D hD => (mem_filter.1 hD).2, ?_⟩
  · have a1 : #𝒢 ≤ (#X + 1) ^ q₁ := card_fam _ _ _ _
    have a2 : #(𝒢.biUnion fun G => (𝒲 G).image (D₂ G)) ≤ #𝒢 * (#X + 1) ^ q₂ :=
      card_biUnion_le_card_mul _ _ _ fun G _ => card_image_le.trans (card_fam _ _ _ _)
    have a3 : q₁ + q₂ + 1 ≤ q := by
      have b1 : (q₁ : ℝ) < θ * #X / 4 + 1 := Nat.ceil_lt_add_one (by positivity)
      have b2 : (q₂ : ℝ) < θ * #X + 1 := Nat.ceil_lt_add_one (by positivity)
      have b3 : 0 < θ * #X := by positivity
      have : ((q₁ + q₂ + 1 : ℕ) : ℝ) ≤ q := by push_cast; linarith
      exact_mod_cast this
    calc _ ≤ #(𝒢.image D₁ ∪ 𝒢.biUnion fun G => (𝒲 G).image (D₂ G)) := card_filter_le _ _
      _ ≤ #𝒢 + #𝒢 * (#X + 1) ^ q₂ :=
          (card_union_le _ _).trans (Nat.add_le_add card_image_le a2)
      _ ≤ (#X + 1) ^ q₁ * (#X + 1) ^ q₂ + (#X + 1) ^ q₁ * (#X + 1) ^ q₂ :=
          Nat.add_le_add (a1.trans (Nat.le_mul_of_pos_right _ (by positivity)))
            (Nat.mul_le_mul_right _ a1)
      _ = (#X + 1) ^ (q₁ + q₂) * 2 := by rw [pow_add]; ring
      _ ≤ (#X + 1) ^ (q₁ + q₂) * (#X + 1) := Nat.mul_le_mul_left _ (by lia)
      _ = (#X + 1) ^ (q₁ + q₂ + 1) := (pow_succ _ _).symm
      _ ≤ (#X + 1) ^ q := Nat.pow_le_pow_right (by lia) a3
  intro I hIX hI
  obtain ⟨G, hG𝒢, hG, hGs⟩ := exists_mem_fam X (fun v G => G ∪ new R X θ v G) ∅
    (Good R X θ Δ I) (fun G => θ * t / 16 ≤ #G ∨ ∀ v ∈ I, (#(new R X θ v G) : ℝ) < η)
    card η ⟨by simp, by simp, fun x _ => by simp only [nb]; simp; positivity, by simp⟩ (by
      intro G hG hs
      push Not at hs
      obtain ⟨v, hv, hv'⟩ := hs.2
      refine ⟨v, hIX hv, hG.union_new h23 hΔ hIX hI hv, ?_⟩
      rw [card_union_of_disjoint (disjoint_right.2 fun p hp => (mem_filter.1 hp).2.2.1)]
      push_cast
      linarith) q₁
  have hGs' : θ * t / 16 ≤ #G ∨ ((#G : ℝ) ≤ θ * t / 16 ∧
      ∀ v ∈ I, (#(new R X θ v G) : ℝ) < η) := by
    have : θ * t / 16 ≤ q₁ * η := by
      calc θ * t / 16 = θ * #X / 4 * η := by rw [hη]; field_simp; norm_num
        _ ≤ q₁ * η := by gcongr; exact Nat.le_ceil _
    rcases le_total (θ * t / 16) (#G : ℝ) with h | h
    · exact Or.inl h
    · rcases hGs with (h' | h') | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h, h'⟩
      · exact Or.inl (this.trans h')
  rcases hGs' with hlarge | ⟨hsmall, hstop⟩
  · obtain ⟨W, hW𝒲, ⟨hWX, hWI⟩, hWs⟩ := exists_mem_fam X (fun v W => W ∪ (nb X G v \ W)) ∅
      (fun W => W ⊆ X ∧ Disjoint W I) (fun W => ∀ v ∈ I, (#(nb X G v \ W) : ℝ) < ψ)
      card ψ ⟨by simp, by simp⟩ (by
        intro W hW hs
        push Not at hs
        obtain ⟨v, hv, hv'⟩ := hs
        refine ⟨v, hIX hv, ⟨union_subset hW.1 (sdiff_subset.trans (filter_subset _ _)), ?_⟩, ?_⟩
        · refine disjoint_union_left.2 ⟨hW.2, disjoint_left.2 fun y hy => ?_⟩
          exact hG.indep v y (mem_filter.1 (mem_sdiff.1 hy).1).2 hv
        · rw [card_union_of_disjoint disjoint_sdiff]
          push_cast
          linarith) q₂
    have hWs' : ∀ v ∈ I, (#(nb X G v \ W) : ℝ) < ψ := by
      rcases hWs with h | h
      · exact h
      · have h' : (#X : ℝ) ≤ #W := by
          calc (#X : ℝ) ≤ θ ^ 2 * t / 64 := by linarith
            _ = θ * #X * ψ := by rw [hψ]; field_simp
            _ ≤ q₂ * ψ := by gcongr; exact Nat.le_ceil _
            _ ≤ #W := h
        have hWe : W = X := eq_of_subset_of_card_le hWX (by exact_mod_cast h')
        intro v hv
        exact absurd hv (disjoint_left.1 hWI (hWe ▸ hIX hv))
    refine ⟨D₂ G W, mem_filter.2 ⟨mem_union_right _ (mem_biUnion.2
      ⟨G, hG𝒢, mem_image_of_mem _ hW𝒲⟩), (filter_subset _ _).trans sdiff_subset, ?_⟩, ?_⟩
    · exact bound_two R X Δ hX θ hθ h2 G hG.sub hG.symm hG.deg hlarge W _ hWX (filter_subset _ _)
        fun v hv => (mem_filter.1 hv).2.le
    · intro v hv
      exact mem_filter.2 ⟨mem_sdiff.2 ⟨hIX hv, disjoint_right.1 hWI hv⟩, hWs' v hv⟩
  · refine ⟨D₁ G, mem_filter.2 ⟨mem_union_left _ (mem_image_of_mem _ hG𝒢), filter_subset _ _, ?_⟩,
      fun v hv => mem_filter.2 ⟨hIX hv, hstop v hv⟩⟩
    exact bound_one R h12 h23 X Δ hΔ hX θ hθ h3 G hG.sub hsmall _ (filter_subset _ _)
      fun v hv => (mem_filter.1 hv).2.le

end Erdos589

/-
Copyright 2026 Brett Kuprel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import E589.Defs

/-!
# A random sample

Take `k` random points of `V`. Few of them coincide, few quadruples are bad, and no set of the
family `𝒞` contains `r` of them. Removing some points gives the set `P`.
-/

@[expose] public section

open Finset

namespace Erdos589

section Average

variable {ι β κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Fintype κ]
  [DecidableEq κ]

omit [DecidableEq β] in
/-- For an injective `e`, the restriction of a uniformly random function `φ` along `e` is a
uniformly random function. -/
private theorem card_comp_mul (e : κ → ι) (he : Function.Injective e) (Q : (κ → β) → Prop)
    [DecidablePred Q] :
    #{φ : ι → β | Q (φ ∘ e)} * Fintype.card β ^ Fintype.card κ =
      #{ψ : κ → β | Q ψ} * Fintype.card β ^ Fintype.card ι := by
  classical
  let E : κ ⊕ ↥(Set.range e)ᶜ ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective e he) (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  have hE : ∀ x, E (Sum.inl x) = e x := fun x => by simp [E]
  let F : (ι → β) ≃ (κ → β) × (↥(Set.range e)ᶜ → β) :=
    (Equiv.arrowCongr E.symm (Equiv.refl β)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hF : ∀ φ, (F φ).1 = φ ∘ e := fun φ => by
    funext x
    simp [F, Equiv.sumArrowEquivProdArrow, hE]
  have h1 : #{φ : ι → β | Q (φ ∘ e)} =
      #{ψ : κ → β | Q ψ} * Fintype.card (↥(Set.range e)ᶜ → β) := by
    rw [← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_equiv F fun φ => ?_
    simp [hF]
  have h2 : Fintype.card ι = Fintype.card κ + Fintype.card ↥(Set.range e)ᶜ := by
    rw [← Fintype.card_congr E, Fintype.card_sum]
  rw [h1, h2, Fintype.card_fun, pow_add]
  ring

omit [DecidableEq β] in
/-- The number of injective `t`-tuples of indices at which `φ` has the property `Q`, summed over
all functions `φ`. -/
private theorem sum_card_le (t : ℕ) (Q : (Fin t → β) → Prop) [DecidablePred Q] :
    (∑ φ : ι → β, #{e : Fin t → ι | Function.Injective e ∧ Q (φ ∘ e)}) * Fintype.card β ^ t ≤
      Fintype.card ι ^ t * #{ψ : Fin t → β | Q ψ} * Fintype.card β ^ Fintype.card ι := by
  have h1 : (∑ φ : ι → β, #{e : Fin t → ι | Function.Injective e ∧ Q (φ ∘ e)}) =
      ∑ e : Fin t → ι, #{φ : ι → β | Function.Injective e ∧ Q (φ ∘ e)} := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [h1, Finset.sum_mul]
  have h2 : ∀ e ∈ (univ : Finset (Fin t → ι)),
      #{φ : ι → β | Function.Injective e ∧ Q (φ ∘ e)} * Fintype.card β ^ t ≤
        #{ψ : Fin t → β | Q ψ} * Fintype.card β ^ Fintype.card ι := by
    intro e _
    by_cases he : Function.Injective e
    · have := card_comp_mul e he Q
      rw [Fintype.card_fin] at this
      simp only [he, true_and]
      exact this.le
    · simp [he]
  refine (Finset.sum_le_card_nsmul _ _ _ h2).trans (le_of_eq ?_)
  simp [mul_assoc]

private theorem pow_self_le (r : ℕ) : r ^ r ≤ 3 ^ r * r.factorial := by
  have h1 := Real.pow_div_factorial_le_exp (r : ℝ) (Nat.cast_nonneg r) r
  have h2 : Real.exp r ≤ 3 ^ r := by
    rw [← mul_one (r : ℝ), Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_one_lt_d9.le.trans (by norm_num)) r
  have h3 : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  have h4 := (div_le_iff₀ h3).1 (h1.trans h2)
  exact_mod_cast h4

/-- Few functions take at least `r` values in a small set. -/
private theorem card_many_le (D : Finset β) (r : ℕ)
    (hr : 6 * Fintype.card ι * #D ≤ r * Fintype.card β) (hβ : 0 < Fintype.card β) :
    2 ^ r * #{φ : ι → β | r ≤ #{i | φ i ∈ D}} ≤ Fintype.card β ^ Fintype.card ι := by
  set N := Fintype.card β
  set k := Fintype.card ι
  set B : Finset (ι → β) := {φ : ι → β | r ≤ #{i | φ i ∈ D}} with hB
  have h1 := sum_card_le (ι := ι) r (fun ψ : Fin r → β => ∀ x, ψ x ∈ D)
  have h2 : #{ψ : Fin r → β | ∀ x, ψ x ∈ D} = #D ^ r := by
    have : ({ψ : Fin r → β | ∀ x, ψ x ∈ D} : Finset _) = Fintype.piFinset fun _ => D := by
      ext ψ; simp
    rw [this, Fintype.card_piFinset_const]
  rw [h2] at h1
  have h3 : ∀ φ ∈ B, r.factorial ≤
      #{e : Fin r → ι | Function.Injective e ∧ ∀ x, (φ ∘ e) x ∈ D} := by
    intro φ hφ
    have hφ' : r ≤ #{i | φ i ∈ D} := by simpa [hB] using hφ
    have h4 : Fintype.card (Fin r ↪ ({i | φ i ∈ D} : Finset ι)) =
        (#{i | φ i ∈ D}).descFactorial r := by
      rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
    have h5 : r.factorial ≤ (#{i | φ i ∈ D}).descFactorial r := by
      rw [← Nat.descFactorial_self]
      exact Nat.descFactorial_le r hφ'
    refine h5.trans (h4.symm.le.trans ?_)
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun f x => (f x : ι)) ?_ ?_
    · intro f _
      have h6 : ∀ x, φ (f x) ∈ D := fun x => (Finset.mem_filter.1 (f x).2).2
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Function.comp_apply]
      exact ⟨fun x y hxy => f.injective (Subtype.ext hxy), h6⟩
    · intro f _ g _ hfg
      ext x
      exact congrFun hfg x
  have h4 : #B * r.factorial ≤
      ∑ φ : ι → β, #{e : Fin r → ι | Function.Injective e ∧ ∀ x, (φ ∘ e) x ∈ D} := by
    rw [← smul_eq_mul]
    exact (Finset.card_nsmul_le_sum _ _ _ h3).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ B))
  have h5 : 6 ^ r * (k ^ r * #D ^ r) ≤ r ^ r * N ^ r := by
    rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_assoc]
    exact Nat.pow_le_pow_left hr r
  have h6 := pow_self_le r
  have hpos : 0 < 3 ^ r * r.factorial * N ^ r := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc 3 ^ r * r.factorial * N ^ r * (2 ^ r * #B)
      = 6 ^ r * (#B * r.factorial * N ^ r) := by
        rw [show 6 = 3 * 2 by norm_num, mul_pow]; ring
    _ ≤ 6 ^ r * (k ^ r * #D ^ r * N ^ k) :=
        Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ h4).trans h1)
    _ = 6 ^ r * (k ^ r * #D ^ r) * N ^ k := by ring
    _ ≤ r ^ r * N ^ r * N ^ k := Nat.mul_le_mul_right _ h5
    _ ≤ 3 ^ r * r.factorial * N ^ r * N ^ k := by gcongr

/-- Few functions have many collisions or many bad quadruples. -/
private theorem card_defects_le (Q : (Fin 4 → β) → Prop) [DecidablePred Q]
    (hk : 0 < Fintype.card ι) (h2 : 8 * Fintype.card ι ≤ Fintype.card β)
    (h4 : 16 * Fintype.card ι ^ 3 * #{ψ : Fin 4 → β | Q ψ} ≤ Fintype.card β ^ 4) :
    8 * #{φ : ι → β | Fintype.card ι <
        2 * (#{e : Fin 2 → ι | Function.Injective e ∧ (φ ∘ e) 0 = (φ ∘ e) 1} +
          #{e : Fin 4 → ι | Function.Injective e ∧ Q (φ ∘ e)})} ≤
      3 * Fintype.card β ^ Fintype.card ι := by
  set N := Fintype.card β
  set k := Fintype.card ι
  have hN : 0 < N := by omega
  have a1 := sum_card_le (ι := ι) 2 (fun ψ : Fin 2 → β => ψ 0 = ψ 1)
  have a2 := sum_card_le (ι := ι) 4 Q
  set S1 := ∑ φ : ι → β, #{e : Fin 2 → ι | Function.Injective e ∧ (φ ∘ e) 0 = (φ ∘ e) 1}
  set S2 := ∑ φ : ι → β, #{e : Fin 4 → ι | Function.Injective e ∧ Q (φ ∘ e)}
  have b1 : #{ψ : Fin 2 → β | ψ 0 = ψ 1} ≤ N := by
    refine (Finset.card_le_card_of_injOn (t := univ) (fun ψ => ψ 0) (by simp) ?_).trans
      Finset.card_univ.le
    intro ψ hψ χ hχ h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hψ hχ h
    funext x
    fin_cases x
    · exact h
    · exact hψ.symm.trans (h.trans hχ)
  have c1 : 8 * S1 ≤ k * N ^ k := by
    have hpos : 0 < k * N ^ 2 := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc k * N ^ 2 * (8 * S1) = 8 * k * (S1 * N ^ 2) := by ring
      _ ≤ N * (k ^ 2 * N * N ^ k) :=
        Nat.mul_le_mul h2 (a1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b1)))
      _ = k * N ^ 2 * (k * N ^ k) := by ring
  have c2 : 16 * S2 ≤ k * N ^ k := by
    have hpos : 0 < N ^ 4 := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc N ^ 4 * (16 * S2) = 16 * (S2 * N ^ 4) := by ring
      _ ≤ 16 * (k ^ 4 * #{ψ : Fin 4 → β | Q ψ} * N ^ k) := Nat.mul_le_mul_left _ a2
      _ = 16 * k ^ 3 * #{ψ : Fin 4 → β | Q ψ} * (k * N ^ k) := by ring
      _ ≤ N ^ 4 * (k * N ^ k) := Nat.mul_le_mul_right _ h4
  set B : Finset (ι → β) := {φ : ι → β | k <
        2 * (#{e : Fin 2 → ι | Function.Injective e ∧ (φ ∘ e) 0 = (φ ∘ e) 1} +
          #{e : Fin 4 → ι | Function.Injective e ∧ Q (φ ∘ e)})} with hB
  have d : #B * k ≤ 2 * (S1 + S2) := by
    have : ∀ φ ∈ B, k ≤
        2 * (#{e : Fin 2 → ι | Function.Injective e ∧ (φ ∘ e) 0 = (φ ∘ e) 1} +
          #{e : Fin 4 → ι | Function.Injective e ∧ Q (φ ∘ e)}) := fun φ hφ =>
      (Finset.mem_filter.1 hφ).2.le
    rw [← smul_eq_mul]
    refine (Finset.card_nsmul_le_sum _ _ _ this).trans
      ((Finset.sum_le_sum_of_subset (Finset.subset_univ B)).trans (le_of_eq ?_))
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
  refine Nat.le_of_mul_le_mul_left ?_ hk
  calc k * (8 * #B) = 8 * (#B * k) := by ring
    _ ≤ 8 * (2 * (S1 + S2)) := Nat.mul_le_mul_left _ d
    _ = 2 * (8 * S1) + 16 * S2 := by ring
    _ ≤ 2 * (k * N ^ k) + k * N ^ k := by gcongr
    _ = k * (3 * N ^ k) := by ring

/-- A function with few defects that takes fewer than `r` values in each set of the family. -/
private theorem exists_good {γ : Type*} (Q : (Fin 4 → β) → Prop) [DecidablePred Q]
    (hk : 0 < Fintype.card ι) (h2 : 8 * Fintype.card ι ≤ Fintype.card β)
    (h4 : 16 * Fintype.card ι ^ 3 * #{ψ : Fin 4 → β | Q ψ} ≤ Fintype.card β ^ 4)
    (𝒞 : Finset γ) (D : γ → Finset β) (r : ℕ)
    (hr : ∀ C ∈ 𝒞, 6 * Fintype.card ι * #(D C) ≤ r * Fintype.card β) (hC : 2 * #𝒞 < 2 ^ r) :
    ∃ φ : ι → β, 2 * (#{e : Fin 2 → ι | Function.Injective e ∧ (φ ∘ e) 0 = (φ ∘ e) 1} +
          #{e : Fin 4 → ι | Function.Injective e ∧ Q (φ ∘ e)}) ≤ Fintype.card ι ∧
      ∀ C ∈ 𝒞, #{i | φ i ∈ D C} < r := by
  have hβ : 0 < Fintype.card β := by omega
  have a := card_defects_le (ι := ι) Q hk h2 h4
  by_contra! hcon
  set B : Finset (ι → β) := {φ : ι → β | Fintype.card ι <
        2 * (#{e : Fin 2 → ι | Function.Injective e ∧ (φ ∘ e) 0 = (φ ∘ e) 1} +
          #{e : Fin 4 → ι | Function.Injective e ∧ Q (φ ∘ e)})} with hB
  have h1 : (univ : Finset (ι → β)) ⊆
      B ∪ 𝒞.biUnion fun C => {φ : ι → β | r ≤ #{i | φ i ∈ D C}} := by
    intro φ _
    by_cases hφ : φ ∈ B
    · exact Finset.mem_union_left _ hφ
    · obtain ⟨C, hC1, hC2⟩ := hcon φ (by simpa [hB] using hφ)
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨C, hC1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hC2⟩⟩)
  have h3 := (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_biUnion_le _))
  rw [Finset.card_univ, Fintype.card_fun] at h3
  set W := Fintype.card β ^ Fintype.card ι
  set S := ∑ C ∈ 𝒞, #{φ : ι → β | r ≤ #{i | φ i ∈ D C}}
  have hW : 0 < W := by positivity
  have h5 : 2 ^ r * S ≤ #𝒞 * W := by
    rw [Finset.mul_sum, ← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun C hC' => card_many_le _ r (hr C hC') hβ
  have h6 : 2 * S < W := by
    refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ r) ?_
    calc 2 ^ r * (2 * S) = 2 * (2 ^ r * S) := by ring
      _ ≤ 2 * (#𝒞 * W) := Nat.mul_le_mul_left _ h5
      _ = 2 * #𝒞 * W := by ring
      _ < 2 ^ r * W := Nat.mul_lt_mul_of_pos_right hC hW
  omega

end Average

/-- A subset without bad quadruples that meets every member of the family in fewer than `r`
points. -/
theorem exists_sample {α : Type*} [DecidableEq α] {V : Finset α} (hV : V.Nonempty)
    (Bad : α → α → α → α → Prop) [∀ a b c d, Decidable (Bad a b c d)]
    {𝒞 : Finset (Finset α)} {k r M : ℕ} (h2 : 8 * k ≤ #V)
    (h4 : 16 * k ^ 3 * #{p ∈ V ×ˢ V ×ˢ V ×ˢ V | Bad p.1 p.2.1 p.2.2.1 p.2.2.2} ≤ #V ^ 4)
    (hM : ∀ C ∈ 𝒞, #C ≤ M) (hr : 6 * k * M ≤ r * #V) (hC : 2 * #𝒞 < 2 ^ r) :
    ∃ P ⊆ V, k ≤ 2 * #P ∧
      (∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        ¬ Bad a b c d) ∧
      ∀ C ∈ 𝒞, #(P ∩ C) < r := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨∅, Finset.empty_subset _, by simp, by simp, fun C hC' => ?_⟩
    have h1 : 0 < #𝒞 := Finset.card_pos.2 ⟨C, hC'⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp only [pow_zero] at hC
      omega
    · simpa using hr0
  have hN : 0 < #V := hV.card_pos
  let Q : (Fin 4 → V) → Prop := fun ψ => Bad (ψ 0) (ψ 1) (ψ 2) (ψ 3)
  have hQ : #{ψ : Fin 4 → V | Q ψ} ≤
      #{p ∈ V ×ˢ V ×ˢ V ×ˢ V | Bad p.1 p.2.1 p.2.2.1 p.2.2.2} := by
    refine Finset.card_le_card_of_injOn
      (fun ψ => ((ψ 0 : α), (ψ 1 : α), (ψ 2 : α), (ψ 3 : α))) ?_ ?_
    · intro ψ hψ
      have hψ' : Q ψ := by simpa using hψ
      simpa using hψ'
    · intro ψ _ χ _ h
      simp only [Prod.mk.injEq] at h
      funext x
      apply Subtype.ext
      fin_cases x
      · exact h.1
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2
  have hD : ∀ C ∈ 𝒞, #{x : V | (x : α) ∈ C} ≤ M := fun C hC' =>
    (Finset.card_le_card_of_injOn (fun x : V => (x : α)) (fun x hx => by simpa using hx)
      Subtype.val_injective.injOn).trans (hM C hC')
  obtain ⟨φ, hφ1, hφ2⟩ := exists_good (ι := Fin k) (β := V) Q (by simpa using hk)
    (by simpa using h2)
    (by simpa using (Nat.mul_le_mul_left (16 * k ^ 3) hQ).trans h4) 𝒞
    (fun C => {x : V | (x : α) ∈ C}) r
    (fun C hC' => by
      simpa using (Nat.mul_le_mul_left (6 * k) (hD C hC')).trans hr) hC
  rw [Fintype.card_fin] at hφ1
  set E2 : Finset (Fin 2 → Fin k) := {e | Function.Injective e ∧ (φ ∘ e) 0 = (φ ∘ e) 1} with hE2
  set E4 : Finset (Fin 4 → Fin k) := {e | Function.Injective e ∧ Q (φ ∘ e)} with hE4
  let R : Finset (Fin k) := E2.image (fun e => e 0) ∪ E4.image (fun e => e 0)
  have hR : #R ≤ #E2 + #E4 := (Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have hinj : Set.InjOn (fun i => (φ i : α)) (Rᶜ : Finset (Fin k)) := by
    intro i hi j _ hij
    by_contra hne
    have hij' : φ i = φ j := Subtype.ext hij
    have hi' : i ∉ R := by simpa using hi
    refine hi' (Finset.mem_union_left _ (Finset.mem_image.2 ⟨![i, j], ?_, rfl⟩))
    rw [hE2, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, by simpa using hij'⟩
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  refine ⟨Rᶜ.image fun i => (φ i : α), ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    exact (φ i).2
  · rw [Finset.card_image_of_injOn hinj, Finset.card_compl, Fintype.card_fin]
    omega
  · intro a ha b hb c hc d hd hab hac had hbc hbd hcd hbad
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 hd
    refine (Finset.mem_compl.1 hi)
      (Finset.mem_union_right _ (Finset.mem_image.2 ⟨![i, j, l, n], ?_, rfl⟩))
    rw [hE4, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, hbad⟩
    refine Function.Injective.of_comp (f := fun i => (φ i : α)) ?_
    intro x y hxy
    fin_cases x <;> fin_cases y <;> first | rfl | (exfalso; first
      | exact hab hxy | exact hac hxy | exact had hxy | exact hbc hxy | exact hbd hxy
      | exact hcd hxy | exact hab hxy.symm | exact hac hxy.symm | exact had hxy.symm
      | exact hbc hxy.symm | exact hbd hxy.symm | exact hcd hxy.symm)
  · intro C hC'
    refine lt_of_le_of_lt ?_ (hφ2 C hC')
    have : (Rᶜ.image fun i => (φ i : α)) ∩ C ⊆
        (univ.filter fun i => φ i ∈ ({x : V | (x : α) ∈ C} : Finset V)).image
          fun i => (φ i : α) := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_inter.1 hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx1
      exact Finset.mem_image.2 ⟨i, by simpa using hx2, rfl⟩
    exact (Finset.card_le_card this).trans Finset.card_image_le

end Erdos589

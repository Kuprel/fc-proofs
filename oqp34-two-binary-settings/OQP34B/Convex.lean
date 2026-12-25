/-
Copyright 2026 Brett Kuprel. Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import OQP34B.Defs

/-!
# The set of matrix strategies is convex
-/

@[expose] public section

open scoped Matrix

namespace OpenQuantumProblem34

namespace Convex

/-- A projective measurement stays one when the basis is renamed. -/
theorem isPM_submatrix {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : J ≃ I) {M : Fin 2 → Fin 2 → Matrix I I ℂ} (h : IsPM M) :
    IsPM (fun x a => (M x a).submatrix e e) where
  isHermitian x a := (h.isHermitian x a).submatrix e
  mul_self x a := by rw [Matrix.submatrix_mul_equiv, h.mul_self]
  mul_of_ne x a b hab := by
    rw [Matrix.submatrix_mul_equiv, h.mul_of_ne x a b hab, Matrix.submatrix_zero]; rfl
  sum_eq x := by
    have := congrArg (fun N : Matrix I I ℂ => N.submatrix e e) (h.sum_eq x)
    simpa [Fin.sum_univ_two, Matrix.submatrix_add] using this

/-- Renaming the local bases does not lose any table. -/
theorem matTables_subset {n : ℕ} {I J : Fin n → Type*} [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (e : ∀ i, J i ≃ I i) : MatTables I ⊆ MatTables J := by
  rintro t ⟨M, ξ, hM, hξ, rfl⟩
  refine ⟨fun i x a => (M i x a).submatrix (e i) (e i), fun q => ξ (Equiv.piCongrRight e q),
    fun i => isPM_submatrix (e i) (hM i), ?_, ?_⟩
  · rw [← hξ]
    exact Equiv.sum_comp (Equiv.piCongrRight e) (fun p => ‖ξ p‖ ^ 2)
  · funext x a
    unfold matTable
    congr 1
    rw [← Equiv.sum_comp (Equiv.piCongrRight e)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Equiv.sum_comp (Equiv.piCongrRight e)]
    rfl

/-- The direct sum of two projective measurements is a projective measurement. -/
theorem isPM_fromBlocks {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {M : Fin 2 → Fin 2 → Matrix I I ℂ} {N : Fin 2 → Fin 2 → Matrix J J ℂ}
    (h : IsPM M) (k : IsPM N) : IsPM (fun x a => Matrix.fromBlocks (M x a) 0 0 (N x a)) where
  isHermitian x a := by
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, (h.isHermitian x a).eq,
      (k.isHermitian x a).eq, Matrix.conjTranspose_zero, Matrix.conjTranspose_zero]
  mul_self x a := by simp [Matrix.fromBlocks_multiply, h.mul_self, k.mul_self]
  mul_of_ne x a b hab := by
    simp [Matrix.fromBlocks_multiply, h.mul_of_ne x a b hab, k.mul_of_ne x a b hab]
  sum_eq x := by
    have h1 := h.sum_eq x
    have k1 := k.sum_eq x
    rw [Fin.sum_univ_two] at h1 k1 ⊢
    rw [Matrix.fromBlocks_add, h1, k1, add_zero, add_zero, Matrix.fromBlocks_one]

section Sum

variable {n : ℕ} {A B : Fin n → Type*}

/-- The index choices that lie in the first block for every party. -/
def left (p : ∀ i, A i) : ∀ i, A i ⊕ B i := fun i => Sum.inl (p i)

/-- The index choices that lie in the second block for every party. -/
def right (q : ∀ i, B i) : ∀ i, A i ⊕ B i := fun i => Sum.inr (q i)

theorem left_injective : Function.Injective (left (A := A) (B := B)) := fun _ _ h =>
  funext fun i => Sum.inl_injective (congrFun h i)

theorem right_injective : Function.Injective (right (A := A) (B := B)) := fun _ _ h =>
  funext fun i => Sum.inr_injective (congrFun h i)

theorem left_ne_right (i : Fin n) (p : ∀ i, A i) (q : ∀ i, B i) :
    left (B := B) p ≠ right q := fun h => Sum.inl_ne_inr (congrFun h i)

/-- The vector with coordinates `ξ` on the first blocks, `η` on the second blocks, and zero on
the mixed blocks. -/
noncomputable def glue (ξ : (∀ i, A i) → ℂ) (η : (∀ i, B i) → ℂ) : (∀ i, A i ⊕ B i) → ℂ :=
  Function.extend left ξ (Function.extend right η 0)

theorem glue_left (ξ : (∀ i, A i) → ℂ) (η : (∀ i, B i) → ℂ) (p : ∀ i, A i) :
    glue ξ η (left p) = ξ p := left_injective.extend_apply _ _ _

theorem glue_right (i : Fin n) (ξ : (∀ i, A i) → ℂ) (η : (∀ i, B i) → ℂ) (q : ∀ i, B i) :
    glue ξ η (right q) = η q := by
  unfold glue
  rw [Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => left_ne_right i p q hp]
  exact right_injective.extend_apply _ _ _

theorem glue_of_notMem (ξ : (∀ i, A i) → ℂ) (η : (∀ i, B i) → ℂ) (s : ∀ i, A i ⊕ B i)
    (hs : s ∉ Set.range (Sum.elim (left (A := A) (B := B)) right)) : glue ξ η s = 0 := by
  have h1 : ¬∃ p, left p = s := fun ⟨p, hp⟩ => hs ⟨Sum.inl p, hp⟩
  have h2 : ¬∃ q, right q = s := fun ⟨q, hq⟩ => hs ⟨Sum.inr q, hq⟩
  unfold glue
  rw [Function.extend_apply' _ _ _ h1, Function.extend_apply' _ _ _ h2]
  rfl

variable [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

/-- A sum of terms that vanish on the mixed blocks is the sum over the two pure blocks. -/
theorem sum_split {E : Type*} [AddCommMonoid E] (i : Fin n) (f : (∀ i, A i ⊕ B i) → E)
    (hf : ∀ s, s ∉ Set.range (Sum.elim (left (A := A) (B := B)) right) → f s = 0) :
    ∑ s, f s = ∑ p, f (left p) + ∑ q, f (right q) := by
  have hinj : Function.Injective (Sum.elim (left (A := A) (B := B)) right) :=
    left_injective.sumElim right_injective (left_ne_right i)
  rw [← Fintype.sum_of_injective _ hinj (fun z => f (Sum.elim left right z)) f hf fun _ => rfl,
    Fintype.sum_sum_type]
  rfl

/-- The table of a direct sum of two strategies is the sum of the two tables. -/
theorem matTable_glue (i : Fin n) (M : ∀ i, Fin 2 → Fin 2 → Matrix (A i) (A i) ℂ)
    (N : ∀ i, Fin 2 → Fin 2 → Matrix (B i) (B i) ℂ) (ξ : (∀ i, A i) → ℂ)
    (η : (∀ i, B i) → ℂ) :
    matTable (fun i x a => Matrix.fromBlocks (M i x a) 0 0 (N i x a)) (glue ξ η) =
      matTable M ξ + matTable N η := by
  funext x a
  have h1 (p : ∀ i, A i) (q : ∀ i, B i) :
      ∏ i, Matrix.fromBlocks (M i (x i) (a i)) 0 0 (N i (x i) (a i)) (left p i) (right q i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) rfl
  have h2 (p : ∀ i, A i) (q : ∀ i, B i) :
      ∏ i, Matrix.fromBlocks (M i (x i) (a i)) 0 0 (N i (x i) (a i)) (right q i) (left p i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) rfl
  simp only [matTable, Pi.add_apply]
  rw [← Complex.add_re]
  congr 1
  rw [sum_split i _ fun s hs => by simp [glue_of_notMem ξ η s hs]]
  congr 1 <;> refine Finset.sum_congr rfl fun p _ => ?_
  · rw [sum_split i _ fun s hs => by simp [glue_of_notMem ξ η s hs]]
    simp only [h1, glue_left, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rfl
  · rw [sum_split i _ fun s hs => by simp [glue_of_notMem ξ η s hs]]
    simp only [h2, glue_right i, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
    rfl

/-- The squared norm of a glued vector is the sum of the squared norms. -/
theorem sum_norm_glue (i : Fin n) (ξ : (∀ i, A i) → ℂ) (η : (∀ i, B i) → ℂ) :
    ∑ s, ‖glue ξ η s‖ ^ 2 = ∑ p, ‖ξ p‖ ^ 2 + ∑ q, ‖η q‖ ^ 2 := by
  rw [sum_split i _ fun s hs => by simp [glue_of_notMem ξ η s hs]]
  simp only [glue_left, glue_right i]

/-- Scaling the vector by the square root of a weight scales the table by the weight. -/
theorem matTable_sqrt (M : ∀ i, Fin 2 → Fin 2 → Matrix (A i) (A i) ℂ) (ξ : (∀ i, A i) → ℂ)
    {c : ℝ} (hc : 0 ≤ c) :
    matTable M (fun p => (√c : ℂ) * ξ p) = c • matTable M ξ := by
  funext x a
  have hs : (√c : ℂ) * (√c : ℂ) = (c : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  simp only [matTable, Pi.smul_apply, smul_eq_mul]
  rw [← Complex.re_ofReal_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [star_mul', ← hs, Complex.star_def, Complex.conj_ofReal]
  ring

theorem sum_norm_sqrt (ξ : (∀ i, A i) → ℂ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ p, ‖(√c : ℂ) * ξ p‖ ^ 2 = c * ∑ p, ‖ξ p‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hc]

variable [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]

/-- A mixture of a table on the spaces `A` and a table on the spaces `B` is a table on the direct
sums, if there is at least one party. -/
theorem mix_mem (i : Fin n) {s t : BTable n} (hs : s ∈ MatTables A) (ht : t ∈ MatTables B)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • s + b • t ∈ MatTables (fun i => A i ⊕ B i) := by
  obtain ⟨M, ξ, hM, hξ, rfl⟩ := hs
  obtain ⟨N, η, hN, hη, rfl⟩ := ht
  refine ⟨fun i x a => Matrix.fromBlocks (M i x a) 0 0 (N i x a),
    glue (fun p => (√a : ℂ) * ξ p) (fun q => (√b : ℂ) * η q),
    fun i => isPM_fromBlocks (hM i) (hN i), ?_, ?_⟩
  · rw [sum_norm_glue i, sum_norm_sqrt ξ ha, sum_norm_sqrt η hb, hξ, hη, mul_one, mul_one, hab]
  · rw [matTable_glue i, matTable_sqrt M ξ ha, matTable_sqrt N η hb]

end Sum

/-- Without parties the only table is the constant `1`. -/
theorem eq_one_of_mem {I : Fin 0 → Type*} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    {t : BTable 0} (ht : t ∈ MatTables I) : t = 1 := by
  obtain ⟨M, ξ, -, hξ, rfl⟩ := ht
  funext x a
  rw [Fintype.sum_unique] at hξ
  simp only [matTable, Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
    Pi.one_apply]
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    hξ]

end Convex

/-- The tables of all finite-dimensional strategies form a convex set: two strategies are combined
in the direct sums of the local spaces, with weights on the two blocks. (For `n = 0` there is only
one table.) -/
theorem convex_iUnion_matTables (n : ℕ) :
    Convex ℝ (⋃ (d : Fin n → ℕ) (_ : ∀ i, 1 ≤ d i), MatTables (fun i => Fin (d i))) := by
  intro s hs t ht a b ha hb hab
  simp only [Set.mem_iUnion] at hs ht ⊢
  obtain ⟨d, hd, hs⟩ := hs
  obtain ⟨e, he, ht⟩ := ht
  cases n with
  | zero =>
    refine ⟨d, hd, ?_⟩
    have hst : a • s + b • t = s := by
      rw [Convex.eq_one_of_mem ht, Convex.eq_one_of_mem hs, ← add_smul, hab, one_smul]
    rwa [hst]
  | succ n =>
    exact ⟨fun i => d i + e i, fun i => (hd i).trans (Nat.le_add_right _ _),
      Convex.matTables_subset (fun _ => finSumFinEquiv.symm) (Convex.mix_mem 0 hs ht ha hb hab)⟩

/-- The tables of qubit strategies are tables of strategies in finite dimension. -/
theorem qubitTables_subset_iUnion_matTables (n : ℕ) :
    QubitTables n ⊆ ⋃ (d : Fin n → ℕ) (_ : ∀ i, 1 ≤ d i), MatTables (fun i => Fin (d i)) :=
  Set.subset_iUnion₂_of_subset (fun _ => 2) (fun _ => one_le_two) subset_rfl

end OpenQuantumProblem34

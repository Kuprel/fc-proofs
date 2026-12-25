/-
Copyright 2026 Brett Kuprel. Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import OQP34B.Defs

/-!
# Changing the spaces of a strategy by local isometries
-/

@[expose] public section

open scoped Matrix

namespace OpenQuantumProblem34

namespace Transport

/-- The tensor product of the matrices `A i`, with one index for each party. -/
def tens {n : ℕ} {I J : Fin n → Type} (A : ∀ i, Matrix (J i) (I i) ℂ) :
    Matrix (∀ i, J i) (∀ i, I i) ℂ := fun p q => ∏ i, A i (p i) (q i)

/-- The product of tensor products is the tensor product of the products. -/
theorem tens_mul {n : ℕ} {I J L : Fin n → Type} [∀ i, Fintype (I i)]
    (A : ∀ i, Matrix (J i) (I i) ℂ) (B : ∀ i, Matrix (I i) (L i) ℂ) :
    tens A * tens B = tens fun i => A i * B i := by
  classical
  ext p q
  simp only [tens, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.prod_mul_distrib]

/-- The adjoint of a tensor product is the tensor product of the adjoints. -/
theorem tens_conjTranspose {n : ℕ} {I J : Fin n → Type} (A : ∀ i, Matrix (J i) (I i) ℂ) :
    (tens A)ᴴ = tens fun i => (A i)ᴴ := by
  ext p q
  simp only [tens, Matrix.conjTranspose_apply, star_prod]

/-- The tensor product of identity matrices is the identity. -/
theorem tens_one {n : ℕ} {I : Fin n → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] :
    tens (fun i => (1 : Matrix (I i) (I i) ℂ)) = 1 := by
  ext p q
  simp only [tens, Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one,
    Finset.mem_univ, true_imp_iff, funext_iff]

/-- The table of a strategy, written with the tensor product of the operators. -/
theorem matTable_eq {n : ℕ} {I : Fin n → Type} [∀ i, Fintype (I i)]
    (M : ∀ i, Fin 2 → Fin 2 → Matrix (I i) (I i) ℂ) (ξ : (∀ i, I i) → ℂ) (x a : Fin n → Fin 2) :
    matTable M ξ x a = (star ξ ⬝ᵥ (tens fun i => M i (x i) (a i)) *ᵥ ξ).re := by
  simp only [matTable, tens, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]

/-- The sum of the squared norms of the coordinates is the inner product with itself. -/
theorem sum_norm_sq {I : Type*} [Fintype I] (v : I → ℂ) :
    ∑ p, ‖v p‖ ^ 2 = (star v ⬝ᵥ v).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- An isometry that intertwines two matrices carries one quadratic form to the other. -/
theorem quad_of_intertwine {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (W : Matrix J I ℂ) (hW : Wᴴ * W = 1) (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    (h : W * A = B * W) (ξ : I → ℂ) :
    star (W *ᵥ ξ) ⬝ᵥ B *ᵥ (W *ᵥ ξ) = star ξ ⬝ᵥ A *ᵥ ξ := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, hW, Matrix.one_mul]

end Transport

/-- If party `i`'s operators `M i x a` are intertwined with operators `N i x a` on another space by
an isometry `V i`, then the two strategies give the same table, for the vector `ξ` and its image
under the tensor product of the isometries, and the image has the same norm. -/
theorem matTable_of_intertwine {n : ℕ} {I J : Fin n → Type} [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (M : ∀ i, Fin 2 → Fin 2 → Matrix (I i) (I i) ℂ) (N : ∀ i, Fin 2 → Fin 2 → Matrix (J i) (J i) ℂ)
    (V : ∀ i, Matrix (J i) (I i) ℂ) (hV : ∀ i, (V i)ᴴ * V i = 1)
    (hint : ∀ i x a, V i * M i x a = N i x a * V i) (ξ : (∀ i, I i) → ℂ) :
    matTable N (fun p : (∀ i, J i) => ∑ q, (∏ i, V i (p i) (q i)) * ξ q) = matTable M ξ ∧
      ∑ p : (∀ i, J i), ‖∑ q, (∏ i, V i (p i) (q i)) * ξ q‖ ^ 2 = ∑ q, ‖ξ q‖ ^ 2 := by
  classical
  have hW : (Transport.tens V)ᴴ * Transport.tens V = 1 := by
    rw [Transport.tens_conjTranspose, Transport.tens_mul]
    simp only [hV, Transport.tens_one]
  change matTable N (Transport.tens V *ᵥ ξ) = _ ∧ ∑ p, ‖(Transport.tens V *ᵥ ξ) p‖ ^ 2 = _
  constructor
  · funext x a
    rw [Transport.matTable_eq, Transport.matTable_eq]
    refine congrArg Complex.re (Transport.quad_of_intertwine _ hW _ _ ?_ ξ)
    simp only [Transport.tens_mul, hint]
  · rw [Transport.sum_norm_sq, Transport.sum_norm_sq]
    have h := Transport.quad_of_intertwine _ hW 1 1 (by rw [Matrix.mul_one, Matrix.one_mul]) ξ
    rw [Matrix.one_mulVec, Matrix.one_mulVec] at h
    rw [h]

end OpenQuantumProblem34

/-
Copyright 2026 Brett Kuprel. Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import OQP34B.Defs

/-!
# Block-diagonal strategies are convex combinations of qubit strategies
-/

@[expose] public section

open scoped Matrix

namespace OpenQuantumProblem34

namespace Blocks

/-- The part of a joint vector in the block with labels `κ`. -/
def part {n : ℕ} {K : Fin n → Type} (η : (∀ i, Fin 2 × K i) → ℂ) (κ : ∀ i, K i) :
    (Fin n → Fin 2) → ℂ := fun r => η fun i => (r i, κ i)

/-- A sum over joint indices is a sum over the block labels and the qubit indices. -/
theorem sum_split {n : ℕ} {K : Fin n → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    {R : Type*} [AddCommMonoid R] (f : (∀ i, Fin 2 × K i) → R) :
    ∑ p, f p = ∑ κ : ∀ i, K i, ∑ r : Fin n → Fin 2, f fun i => (r i, κ i) := by
  rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 2) K).symm.sum_comp,
    Fintype.sum_prod_type_right]
  rfl

/-- A product of block-diagonal entries vanishes unless all the block labels agree. -/
theorem prod_blockDiagonal {n : ℕ} {K : Fin n → Type} [∀ i, DecidableEq (K i)]
    (A : ∀ i, K i → Matrix (Fin 2) (Fin 2) ℂ) (r s : Fin n → Fin 2) (κ μ : ∀ i, K i) :
    ∏ i, Matrix.blockDiagonal (A i) (r i, κ i) (s i, μ i) =
      if κ = μ then ∏ i, A i (κ i) (r i) (s i) else 0 := by
  simp only [Matrix.blockDiagonal_apply, Finset.prod_ite_zero, Finset.mem_univ, true_imp_iff,
    funext_iff]

/-- The table of a block-diagonal strategy is the sum of the tables of the blocks. -/
theorem matTable_blockDiagonal {n : ℕ} {K : Fin n → Type} [∀ i, Fintype (K i)]
    [∀ i, DecidableEq (K i)] (Q : ∀ i, K i → Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (η : (∀ i, Fin 2 × K i) → ℂ) :
    matTable (fun i x a => Matrix.blockDiagonal (fun k => Q i k x a)) η =
      ∑ κ : ∀ i, K i, matTable (fun i => Q i (κ i)) (part η κ) := by
  funext x a
  simp only [Finset.sum_apply, matTable, ← Complex.re_sum]
  refine congrArg Complex.re ?_
  rw [sum_split]
  refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun r _ => ?_
  rw [sum_split, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [prod_blockDiagonal, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, part]

/-- Scaling the vector by a real number scales the table by its square. -/
theorem matTable_smul {n : ℕ} {I : Fin n → Type} [∀ i, Fintype (I i)]
    (M : ∀ i, Fin 2 → Fin 2 → Matrix (I i) (I i) ℂ) (c : ℝ) (ξ : (∀ i, I i) → ℂ) :
    matTable M (fun p => (c : ℂ) * ξ p) = c ^ 2 • matTable M ξ := by
  funext x a
  simp only [matTable, Pi.smul_apply, smul_eq_mul]
  rw [← Complex.re_ofReal_mul, Finset.mul_sum]
  refine congrArg Complex.re (Finset.sum_congr rfl fun p _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

/-- The table of a nonzero vector is its squared norm times the table of a unit vector. -/
theorem exists_unit {n : ℕ} (M : Fin n → Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ i, IsPM (M i)) (ξ : (Fin n → Fin 2) → ℂ) (h : ∑ r, ‖ξ r‖ ^ 2 ≠ 0) :
    ∃ z ∈ QubitTables n, matTable M ξ = (∑ r, ‖ξ r‖ ^ 2) • z := by
  set w := ∑ r, ‖ξ r‖ ^ 2 with hw
  have hw0 : 0 ≤ w := Finset.sum_nonneg fun r _ => sq_nonneg _
  have hsq : ((√w)⁻¹) ^ 2 = w⁻¹ := by rw [inv_pow, Real.sq_sqrt hw0]
  refine ⟨matTable M fun r => (((√w)⁻¹ : ℝ) : ℂ) * ξ r, ⟨M, _, hM, ?_, rfl⟩, ?_⟩
  · simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← Finset.mul_sum, ← hw, hsq, inv_mul_cancel₀ h]
  · rw [matTable_smul, hsq, smul_inv_smul₀ h]

/-- The table of the zero vector is zero. -/
theorem matTable_eq_zero {n : ℕ} (M : Fin n → Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (ξ : (Fin n → Fin 2) → ℂ) (h : ∑ r, ‖ξ r‖ ^ 2 = 0) : matTable M ξ = 0 := by
  have h0 : ∀ r, ξ r = 0 := fun r => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg ‖ξ r‖).1 h r (Finset.mem_univ r)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  funext x a
  simp only [matTable, h0, mul_zero, Finset.sum_const_zero, Complex.zero_re, Pi.zero_apply]

end Blocks

/-- If every party's operators are block diagonal with a qubit measurement in each block, the table
of a unit vector is a convex combination of tables of qubit strategies. -/
theorem matTable_blockDiagonal_mem_convexHull {n : ℕ} {K : Fin n → Type} [∀ i, Fintype (K i)]
    [∀ i, DecidableEq (K i)]
    (Q : ∀ i, K i → Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (hQ : ∀ i k, IsPM (Q i k))
    (η : (∀ i, Fin 2 × K i) → ℂ) (hη : ∑ p, ‖η p‖ ^ 2 = 1) :
    matTable (fun i x a => Matrix.blockDiagonal (fun k => Q i k x a)) η ∈
      convexHull ℝ (QubitTables n) := by
  have hw : ∑ κ : ∀ i, K i, ∑ r, ‖Blocks.part η κ r‖ ^ 2 = 1 := by
    rw [← hη, Blocks.sum_split]
    rfl
  obtain ⟨κ₀, -, h₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw.trans_ne one_ne_zero)
  obtain ⟨z₀, hz₀, -⟩ := Blocks.exists_unit _ (fun i => hQ i (κ₀ i)) _ h₀
  have key : ∀ κ : ∀ i, K i, ∃ z ∈ QubitTables n, matTable (fun i => Q i (κ i)) (Blocks.part η κ) =
      (∑ r, ‖Blocks.part η κ r‖ ^ 2) • z := fun κ => by
    by_cases h : ∑ r, ‖Blocks.part η κ r‖ ^ 2 = 0
    · exact ⟨z₀, hz₀, by rw [Blocks.matTable_eq_zero _ _ h, h, zero_smul]⟩
    · exact Blocks.exists_unit _ (fun i => hQ i (κ i)) _ h
  choose z hz hzt using key
  rw [Blocks.matTable_blockDiagonal, Finset.sum_congr rfl fun κ _ => hzt κ]
  exact (convex_convexHull ℝ _).sum_mem
    (fun κ _ => Finset.sum_nonneg fun r _ => sq_nonneg _) hw
    fun κ _ => subset_convexHull ℝ _ (hz κ)

end OpenQuantumProblem34

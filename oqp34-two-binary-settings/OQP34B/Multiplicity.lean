/-
Copyright 2026 Brett Kuprel. Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import OQP34B.Main

/-!
# Strategies with a vector-valued state

Matrix strategies whose state has coordinates in a Hilbert space `H` instead of `ℂ`. Such a state
has finitely many coordinates, so its Gram matrix is a finite sum of rank-one matrices, and the
table is a convex combination of tables of ordinary matrix strategies.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace OpenQuantumProblem34

namespace Multiplicity

/-- The table of matrix operators `M` and a state `η` with coordinates in `H`. -/
noncomputable def gramTable {n : ℕ} {I : Fin n → Type} [∀ i, Fintype (I i)] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : ∀ i, Fin 2 → Fin 2 → Matrix (I i) (I i) ℂ) (η : (∀ i, I i) → H) : BTable n :=
  fun x a => (∑ p, ∑ q, (∏ i, M i (x i) (a i) (p i) (q i)) * ⟪η p, η q⟫_ℂ).re

/-- The table of a nonzero vector is its squared norm times the table of a unit vector. -/
theorem exists_unit {n : ℕ} {I : Fin n → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (M : ∀ i, Fin 2 → Fin 2 → Matrix (I i) (I i) ℂ)
    (hM : ∀ i, IsPM (M i)) (ξ : (∀ i, I i) → ℂ) (h : ∑ r, ‖ξ r‖ ^ 2 ≠ 0) :
    ∃ z ∈ MatTables I, matTable M ξ = (∑ r, ‖ξ r‖ ^ 2) • z := by
  set w := ∑ r, ‖ξ r‖ ^ 2 with hw
  have hw0 : 0 ≤ w := Finset.sum_nonneg fun r _ => sq_nonneg _
  have hsq : ((√w)⁻¹) ^ 2 = w⁻¹ := by rw [inv_pow, Real.sq_sqrt hw0]
  refine ⟨matTable M fun r => (((√w)⁻¹ : ℝ) : ℂ) * ξ r, ⟨M, _, hM, ?_, rfl⟩, ?_⟩
  · simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← Finset.mul_sum, ← hw, hsq, inv_mul_cancel₀ h]
  · rw [Blocks.matTable_smul, hsq, smul_inv_smul₀ h]

/-- The table of the zero vector is zero. -/
theorem matTable_eq_zero {n : ℕ} {I : Fin n → Type} [∀ i, Fintype (I i)]
    (M : ∀ i, Fin 2 → Fin 2 → Matrix (I i) (I i) ℂ)
    (ξ : (∀ i, I i) → ℂ) (h : ∑ r, ‖ξ r‖ ^ 2 = 0) : matTable M ξ = 0 := by
  have h0 : ∀ r, ξ r = 0 := fun r => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg ‖ξ r‖).1 h r (Finset.mem_univ r)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  funext x a
  simp only [matTable, h0, mul_zero, Finset.sum_const_zero, Complex.zero_re, Pi.zero_apply]

open scoped MatrixOrder ComplexOrder in
/-- The Gram matrix of finitely many vectors is `Bᴴ * B` for a matrix `B` of the same size. -/
theorem exists_gram {J : Type} [Fintype J] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (η : J → H) :
    ∃ B : J → J → ℂ, ∀ p q, ⟪η p, η q⟫_ℂ = ∑ j, star (B j p) * B j q := by
  classical
  obtain ⟨B, hB⟩ :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.posSemidef_gram ℂ η).nonneg
  exact ⟨B, fun p q => congrFun (congrFun hB p) q⟩

/-- After normalisation, the table of a state with coordinates in `H` lies in every convex set that
contains the tables of matrix strategies of the same size. -/
theorem smul_gramTable_mem {n : ℕ} {I : Fin n → Type} [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : ∀ i, Fin 2 → Fin 2 → Matrix (I i) (I i) ℂ) (hM : ∀ i, IsPM (M i)) (η : (∀ i, I i) → H)
    (hη : 0 < ∑ p, ‖η p‖ ^ 2) {C : Set (BTable n)} (hC : Convex ℝ C) (hI : MatTables I ⊆ C) :
    (∑ p, ‖η p‖ ^ 2)⁻¹ • gramTable M η ∈ C := by
  obtain ⟨B, hB⟩ := exists_gram η
  have hw : ∑ p, ‖η p‖ ^ 2 = ∑ j, ∑ p, ‖B j p‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h := congrArg Complex.re (hB p p)
    rw [Complex.re_sum] at h
    have h' : ‖η p‖ ^ 2 = (⟪η p, η p⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) (η p)).symm
    refine (h'.trans h).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have ht : gramTable M η = ∑ j, matTable M (B j) := by
    funext x a
    simp only [Finset.sum_apply, matTable, gramTable, ← Complex.re_sum]
    refine congrArg Complex.re (Eq.symm ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hB, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hw] at hη ⊢
  obtain ⟨j₀, -, h₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hη.ne'
  obtain ⟨z₀, hz₀, -⟩ := exists_unit M hM _ h₀
  have key : ∀ j, ∃ z ∈ MatTables I, matTable M (B j) = (∑ p, ‖B j p‖ ^ 2) • z := fun j => by
    by_cases h : ∑ p, ‖B j p‖ ^ 2 = 0
    · exact ⟨z₀, hz₀, by rw [matTable_eq_zero _ _ h, h, zero_smul]⟩
    · exact exists_unit M hM _ h
  choose z hz hzt using key
  rw [ht, Finset.sum_congr rfl fun j _ => hzt j]
  exact hC.centerMass_mem (t := Finset.univ) (w := fun j => ∑ p, ‖B j p‖ ^ 2)
    (fun j _ => Finset.sum_nonneg fun p _ => sq_nonneg _) hη fun j _ => hI (hz j)

end Multiplicity

end OpenQuantumProblem34

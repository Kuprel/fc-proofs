/-
Copyright 2026 Brett Kuprel. Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import OQP34B.Defs

/-!
# Two reflections and a finite path

Two reflections `R 0` and `R 1` generate a quotient of the infinite dihedral group. The products
`1, R 0, R 0 * R 1, R 0 * R 1 * R 0, …` are attached to the points `0, 1, 2, …` of a path.
Multiplication by `R 0` or `R 1` from the right moves from one point to a neighbour. On the finite
path `0, …, m + 1` this gives two permutations of order two, and the rule is exact except at the
two end points.
-/

@[expose] public section

namespace OpenQuantumProblem34

namespace Dihedral

/-! ### The permutations of the path -/

/-- The permutation of the path `0, …, m + 1` for the setting `x`. It exchanges `k` and `k + 1` for
every `k` with the parity of `x`. An end point without a partner is fixed. -/
def partner (m : ℕ) (x : Fin 2) (k : Fin (m + 2)) : Fin (m + 2) :=
  if k.val % 2 = x.val then
    if h : k.val + 1 < m + 2 then ⟨k.val + 1, h⟩ else k
  else ⟨k.val - 1, by omega⟩

theorem partner_involutive (m : ℕ) (x : Fin 2) : Function.Involutive (partner m x) := by
  intro k
  have hx := x.isLt
  have hk := k.isLt
  apply Fin.ext
  unfold partner
  split_ifs <;> simp_all <;> omega

/-- The matrix of the permutation `partner`. -/
noncomputable def partnerMatrix (m : ℕ) (x : Fin 2) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
  (partner_involutive m x).toPerm.permMatrix ℂ

theorem partnerMatrix_apply (m : ℕ) (x : Fin 2) (k l : Fin (m + 2)) :
    partnerMatrix m x k l = if partner m x k = l then 1 else 0 := by
  simp [partnerMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

theorem partnerMatrix_mul_self (m : ℕ) (x : Fin 2) : partnerMatrix m x * partnerMatrix m x = 1 := by
  rw [partnerMatrix, ← Matrix.permMatrix_mul]
  have h : (partner_involutive m x).toPerm * (partner_involutive m x).toPerm = 1 :=
    Equiv.ext fun k => partner_involutive m x k
  rw [h, Matrix.permMatrix_one]

theorem partnerMatrix_conjTranspose (m : ℕ) (x : Fin 2) :
    (partnerMatrix m x).conjTranspose = partnerMatrix m x := by
  rw [partnerMatrix, Matrix.conjTranspose_permMatrix]
  rfl

/-! ### The measurement of a reflection -/

/-- The sign of an outcome: `1` for the outcome `0` and `-1` for the outcome `1`. -/
def sgn (a : Fin 2) : ℂ := if a = 0 then 1 else -1

theorem norm_sgn (a : Fin 2) : ‖sgn a‖ = 1 := by
  unfold sgn
  split_ifs <;> simp

/-- The product of two operators of the form `(1 + s R) / 2`, where `R` has square one. -/
theorem half_mul_half {A : Type*} [Ring A] [Algebra ℂ A] {R : A} (hR : R * R = 1) (s t : ℂ) :
    ((1 / 2 : ℂ) • (1 + s • R)) * ((1 / 2 : ℂ) • (1 + t • R)) =
      (1 / 4 : ℂ) • ((1 + s * t) • (1 : A) + (s + t) • R) := by
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hR]
  module

/-- The two-outcome measurements of the two permutations of the path. -/
noncomputable def meas (m : ℕ) (x a : Fin 2) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
  (1 / 2 : ℂ) • (1 + sgn a • partnerMatrix m x)

theorem isPM_meas (m : ℕ) : IsPM (meas m) where
  isHermitian x a := by
    have h : star (sgn a) = sgn a := by unfold sgn; split_ifs <;> simp
    rw [Matrix.IsHermitian, meas, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, partnerMatrix_conjTranspose, h]
    simp
  mul_self x a := by
    rw [meas, half_mul_half (partnerMatrix_mul_self m x)]
    fin_cases a <;> simp only [sgn, Fin.zero_eta, Fin.mk_one, ite_true, one_ne_zero, ite_false] <;>
      module
  mul_of_ne x a b hab := by
    rw [meas, meas, half_mul_half (partnerMatrix_mul_self m x)]
    have h1 : sgn a * sgn b = -1 := by
      fin_cases a <;> fin_cases b <;> simp_all [sgn]
    have h2 : sgn a + sgn b = 0 := by
      fin_cases a <;> fin_cases b <;> simp_all [sgn]
    rw [h1, h2]
    simp
  sum_eq x := by
    simp only [Fin.sum_univ_two, meas, sgn, ite_true, one_ne_zero, ite_false]
    module

/-- A row of the measurement `meas` applied to a family of vectors. -/
theorem sum_meas_smul {A : Type*} [AddCommGroup A] [Module ℂ A] (m : ℕ) (x a : Fin 2)
    (k : Fin (m + 2)) (f : Fin (m + 2) → A) :
    ∑ l, meas m x a k l • f l = (1 / 2 : ℂ) • (f k + sgn a • f (partner m x k)) := by
  simp only [meas, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, partnerMatrix_apply,
    smul_eq_mul, mul_smul, add_smul, ← Finset.smul_sum, Finset.sum_add_distrib, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-! ### Products along the path -/

/-- The alternating product `R 0 * R 1 * R 0 * ⋯` with `k` factors. -/
def walk {A : Type*} [Monoid A] (R : Fin 2 → A) : ℕ → A
  | 0 => 1
  | k + 1 => walk R k * R (Fin.ofNat 2 k)

/-- Away from the end points of the path, moving to the partner of `k` is multiplication by the
reflection. -/
theorem walk_partner {A : Type*} [Monoid A] (R : Fin 2 → A) (m : ℕ) (x : Fin 2) (hR : R x * R x = 1)
    (k : Fin (m + 2)) (h0 : 0 < k.val) (h1 : k.val < m + 1) :
    walk R (partner m x k) = walk R k * R x := by
  have hx := x.isLt
  by_cases h : k.val % 2 = x.val
  · have e : (partner m x k).val = k.val + 1 := by
      unfold partner
      rw [ite_eq_left h, dite_eq_left (by omega)]
    have e' : Fin.ofNat 2 k.val = x := Fin.ext h
    rw [e, walk, e']
  · have e : (partner m x k).val = k.val - 1 := by
      unfold partner
      rw [ite_eq_right h]
    obtain ⟨j, hj⟩ : ∃ j, k.val = j + 1 := ⟨k.val - 1, by omega⟩
    have e' : Fin.ofNat 2 j = x := Fin.ext (show j % 2 = x.val by omega)
    rw [e, hj, Nat.add_sub_cancel, walk, e', mul_assoc, hR, mul_one]

theorem walk_mem {A : Type*} [Monoid A] (S : Submonoid A) (R : Fin 2 → A) (hR : ∀ x, R x ∈ S)
    (k : ℕ) : walk R k ∈ S := by
  induction k with
  | zero => exact S.one_mem
  | succ k ih => exact S.mul_mem ih (hR _)

theorem walk_commute {A : Type*} [Monoid A] (R : Fin 2 → A) (b : A) (h : ∀ x, Commute (R x) b)
    (k : ℕ) : Commute (walk R k) b := by
  induction k with
  | zero => exact Commute.one_left b
  | succ k ih => exact ih.mul_left (h _)

end Dihedral

end OpenQuantumProblem34

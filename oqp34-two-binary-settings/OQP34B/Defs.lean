/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib

/-!
# Definitions

The first part copies the definitions of `FormalConjectures/OpenQuantumProblems/34.lean` and
`FormalConjecturesForMathlib/Algebra/MvPolynomial/Semialgebraic.lean` of Google DeepMind's
formal-conjectures repository. The second part describes the same strategies with matrices.
-/

@[expose] public section

open scoped InnerProductSpace

/-- A set of real vectors with coordinates indexed by `σ` is semialgebraic if it is a finite
Boolean combination of sets `{v | f(v) = 0}` and `{v | 0 < f(v)}`, where `f` is a real polynomial
in the coordinates. Mathlib's `generateSetAlgebra` closes a family of sets under complements and
finite unions. -/
def IsSemialgebraic {σ : Type*} (S : Set (σ → ℝ)) : Prop :=
  S ∈ MeasureTheory.generateSetAlgebra
    (Set.range (fun f : MvPolynomial σ ℝ => {v | MvPolynomial.eval v f = 0}) ∪
      Set.range (fun f : MvPolynomial σ ℝ => {v | 0 < MvPolynomial.eval v f}))

noncomputable section

namespace OpenQuantumProblem34

/-! ### Tables and semialgebraic sets of tables -/

/-- A table of joint probabilities `p(a | x)` for `n` parties, where party `i` has settings `X i`
and outcomes `A i`. The type contains every real table; that the entries are probabilities comes
from membership in `Cq`, `Cqa` or `Cqc`. -/
abbrev Table {n : ℕ} (X A : Fin n → Type*) : Type _ :=
  ((i : Fin n) → X i) → ((i : Fin n) → A i) → ℝ

/-- A set of tables is semialgebraic if it is semialgebraic as a set of real vectors, with one
coordinate for each entry `(x, a)` of the table. -/
def IsSemialgebraicTables {n : ℕ} {X A : Fin n → Type*} (C : Set (Table X A)) : Prop :=
  IsSemialgebraic ((fun (p : Table X A) (q : ((i : Fin n) → X i) × ((i : Fin n) → A i)) =>
    p q.1 q.2) '' C)

/-! ### Measurements and strategies -/

/-- A projective measurement for each setting: for every setting `x` the operators `E x a` are
orthogonal projections, projections for different outcomes are orthogonal to each other, and they
sum to the identity. -/
def IsProjectiveMeasurement {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {X A : Type*} [Fintype A] (E : X → A → H →L[ℂ] H) : Prop :=
  (∀ x a, IsStarProjection (E x a)) ∧ (∀ x a b, a ≠ b → E x a * E x b = 0) ∧
    ∀ x, ∑ a, E x a = 1

/-- The Born rule: `p(a | x) = Re ⟪ξ, E 0 (x 0) (a 0) ⋯ E (n-1) (x (n-1)) (a (n-1)) ξ⟫`. In `Cq`
and `Cqc` the operators of different parties commute, so their order does not matter and the
inner product is a real number in `[0, 1]`. -/
def bornTable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
    {X A : Fin n → Type*} (E : (i : Fin n) → X i → A i → H →L[ℂ] H) (ξ : H) : Table X A :=
  fun x a => (⟪ξ, (List.ofFn fun i => E i (x i) (a i)).prod ξ⟫_ℂ).re

/-- The tensor product `ℂ^(d 0) ⊗ ⋯ ⊗ ℂ^(d (n-1))`, as the space of vectors with one coordinate
for each choice of a basis vector for every party. -/
abbrev JointSpace {n : ℕ} (d : Fin n → ℕ) : Type :=
  EuclideanSpace ℂ ((i : Fin n) → Fin (d i))

/-- Party `i`'s operator `T` acting on the joint space, with the identity on the other parties: it
applies `T` to the coordinate of party `i` and leaves the other coordinates fixed. -/
def onParty {n : ℕ} {d : Fin n → ℕ} (i : Fin n)
    (T : EuclideanSpace ℂ (Fin (d i)) →L[ℂ] EuclideanSpace ℂ (Fin (d i))) :
    JointSpace d →L[ℂ] JointSpace d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ => WithLp.toLp 2 fun p =>
        T (WithLp.toLp 2 fun k => ξ (Function.update p i k)) (p i)
      map_add' := fun ξ η => by
        ext p; exact congrFun (congrArg WithLp.ofLp (map_add T
          (WithLp.toLp 2 fun k => ξ (Function.update p i k))
          (WithLp.toLp 2 fun k => η (Function.update p i k)))) (p i)
      map_smul' := fun c ξ => by
        ext p; exact congrFun (congrArg WithLp.ofLp (map_smul T c
          (WithLp.toLp 2 fun k => ξ (Function.update p i k)))) (p i) }

section Sets

variable {n : ℕ} (X A : Fin n → Type*) [∀ i, Fintype (A i)]

/-- $\mathcal C_q$: party `i` has a space `ℂ^(d i)` of some finite dimension `d i ≥ 1` and a
projective measurement on it for each setting, and the parties share a unit vector in the tensor
product. -/
def Cq : Set (Table X A) :=
  {p | ∃ d : Fin n → ℕ, (∀ i, 1 ≤ d i) ∧
    ∃ (E : (i : Fin n) → X i → A i →
        EuclideanSpace ℂ (Fin (d i)) →L[ℂ] EuclideanSpace ℂ (Fin (d i)))
      (ξ : JointSpace d),
      (∀ i, IsProjectiveMeasurement (E i)) ∧ ‖ξ‖ = 1 ∧
      p = bornTable (fun i x a => onParty i (E i x a)) ξ}

/-- $\mathcal C_{qa}$: the closure of $\mathcal C_q$, in the space of all tables. -/
def Cqa : Set (Table X A) := closure (Cq X A)

/-- $\mathcal C_{qc}$: all the parties measure one Hilbert space, of any dimension. Each party has
a projective measurement for each setting, operators of different parties commute, and the state
is a unit vector. (The space is in `Type`. For finitely many settings this is no restriction,
because the closed span of the vectors that the operators make from `ξ` is separable.) -/
def Cqc : Set (Table X A) :=
  {p | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (E : (i : Fin n) → X i → A i → H →L[ℂ] H) (ξ : H),
      (∀ i, IsProjectiveMeasurement (E i)) ∧
      (∀ i j, i ≠ j → ∀ x y a b, E i x a * E j y b = E j y b * E i x a) ∧
      ‖ξ‖ = 1 ∧ p = bornTable E ξ}

end Sets

/-! ### General measurements and mixed states -/

/-- A general measurement (POVM) for each setting: positive operators that sum to the identity. -/
def IsGeneralMeasurement {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {X A : Type*} [Fintype A] (M : X → A → H →L[ℂ] H) : Prop :=
  (∀ x a, (M x a).IsPositive) ∧ ∀ x, ∑ a, M x a = 1

/-- The tables of finite-dimensional strategies with general measurements and a density operator
`ρ` on the tensor product:
`p(a | x) = Re Tr(ρ (M 0 (x 0) (a 0) ⊗ ⋯ ⊗ M (n-1) (x (n-1)) (a (n-1))))`. -/
def CqGeneral {n : ℕ} (X A : Fin n → Type*) [∀ i, Fintype (A i)] : Set (Table X A) :=
  {p | ∃ d : Fin n → ℕ, (∀ i, 1 ≤ d i) ∧
    ∃ (M : (i : Fin n) → X i → A i →
        EuclideanSpace ℂ (Fin (d i)) →L[ℂ] EuclideanSpace ℂ (Fin (d i)))
      (ρ : JointSpace d →L[ℂ] JointSpace d),
      (∀ i, IsGeneralMeasurement (M i)) ∧ ρ.IsPositive ∧
      LinearMap.trace ℂ (JointSpace d) (ρ : JointSpace d →ₗ[ℂ] JointSpace d) = 1 ∧
      p = fun x a => (LinearMap.trace ℂ (JointSpace d)
        ((ρ * (List.ofFn fun i => onParty i (M i (x i) (a i))).prod :
          JointSpace d →L[ℂ] JointSpace d) : JointSpace d →ₗ[ℂ] JointSpace d)).re}

/-! ### Strategies in matrix form, for binary settings and outcomes -/

/-- Tables for `n` parties with two settings and two outcomes each. -/
abbrev BTable (n : ℕ) := Table (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2)

/-- Party `i` measures on `ℂ^(I i)`; `M i x a` is the operator of outcome `a` for setting `x`, and
`ξ` is the shared vector, with one coordinate for each choice of a basis index for every party.
The entry `(x, a)` is `Re ∑ p q, conj (ξ p) (∏ i, M i (x i) (a i) (p i) (q i)) ξ q`. -/
def matTable {n : ℕ} {I : Fin n → Type*} [∀ i, Fintype (I i)]
    (M : ∀ i, Fin 2 → Fin 2 → Matrix (I i) (I i) ℂ) (ξ : (∀ i, I i) → ℂ) : BTable n :=
  fun x a => (∑ p, ∑ q, star (ξ p) * (∏ i, M i (x i) (a i) (p i) (q i)) * ξ q).re

/-- For each of two settings, a projective measurement with two outcomes, in matrix form. -/
structure IsPM {I : Type*} [Fintype I] [DecidableEq I] (M : Fin 2 → Fin 2 → Matrix I I ℂ) :
    Prop where
  isHermitian : ∀ x a, (M x a).IsHermitian
  mul_self : ∀ x a, M x a * M x a = M x a
  mul_of_ne : ∀ x a b, a ≠ b → M x a * M x b = 0
  sum_eq : ∀ x, ∑ a, M x a = 1

/-- The tables of matrix strategies in which party `i` has the space `ℂ^(I i)`. -/
def MatTables {n : ℕ} (I : Fin n → Type*) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] :
    Set (BTable n) :=
  {t | ∃ (M : ∀ i, Fin 2 → Fin 2 → Matrix (I i) (I i) ℂ) (ξ : (∀ i, I i) → ℂ),
    (∀ i, IsPM (M i)) ∧ ∑ p, ‖ξ p‖ ^ 2 = 1 ∧ t = matTable M ξ}

/-- The tables of strategies in which every party measures one qubit. -/
def QubitTables (n : ℕ) : Set (BTable n) := MatTables (fun _ : Fin n => Fin 2)

end OpenQuantumProblem34

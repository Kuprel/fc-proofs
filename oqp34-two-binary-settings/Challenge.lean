/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Challenge: quantum correlations with two binary settings for each party

`n` parties share an entangled state. Each party chooses one of two measurements, and each
measurement has two outcomes. The joint probabilities `p(a | x)` of the outcomes `a` for the choices
`x` form a table. `Cq` is the set of tables of finite-dimensional quantum strategies and `Cqa` is
its closure.

* `oqp_34.variants.two_binary_settings`: `Cqa` is semialgebraic, for every number of parties
  (Tsirelson 1980 for two parties, Masanes 2005 for any number).
* `cqa_two_binary_settings_eq_convexHull`: `Cqa` is the convex hull of the tables of strategies in
  which every party measures one qubit.
* `cq_two_binary_settings_eq_cqa`: `Cq` is already closed in this scenario.
* `extremePoints_two_binary_settings`: every extreme point of `Cqa` is the table of a strategy in
  which every party has one qubit, the state is pure and the measurements are projective (Masanes).
* `cqGeneral_two_binary_settings_eq_cq`: general measurements on a density operator give the same
  tables as projective measurements on a unit vector.
* `extremePoints_cqGeneral_two_binary_settings`: Masanes's theorem for the set of tables of general
  measurements on density operators.
* `cqc_two_binary_settings_eq_cq`: projective measurements with commuting operators on one Hilbert
  space of any dimension give the same tables as finite-dimensional tensor products.
* `exists_qubit_strategy_forall_le`: every real linear functional on tables (a Bell inequality) has
  a largest value on the set of commuting strategies, and one qubit for each party attains it.

The definitions and `oqp_34.variants.two_binary_settings` are copied from
`FormalConjectures/OpenQuantumProblems/34.lean` and
`FormalConjecturesForMathlib/Algebra/MvPolynomial/Semialgebraic.lean` of Google DeepMind's
formal-conjectures repository at commit `15bd5c6`. Changes: the import is replaced by `Mathlib`; the
attributes are removed; this docstring replaces the original one; the other theorems are left out.
The definitions `IsGeneralMeasurement` and `CqGeneral` and the last seven theorems are not in the
formal-conjectures file.

Each `sorry` marks a statement to be proved; it is not a proof.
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

/-! ### Two binary settings for each party -/

/-- For any number of parties with two binary settings each, $\mathcal C_{qa}$ is semialgebraic
(Tsirelson 1980 for two parties, Masanes 2005 for any number). The extreme points come from
projective measurements on a pure state of qubits, and the Tarski–Seidenberg theorem gives a
semialgebraic description. This says nothing about the problem page's stricter form, a finite list
of inequalities $f_i \ge 0$. -/
theorem oqp_34.variants.two_binary_settings (n : ℕ) :
    IsSemialgebraicTables (Cqa (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2)) := by
  sorry

/-- For any number of parties with two binary settings each, $\mathcal C_{qa}$ is the convex hull of
the tables of strategies in which every party has the space `ℂ^2`. -/
theorem cqa_two_binary_settings_eq_convexHull (n : ℕ) :
    Cqa (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2) =
      convexHull ℝ {p | ∃ (E : Fin n → Fin 2 → Fin 2 →
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (ξ : JointSpace fun _ : Fin n => 2),
        (∀ i, IsProjectiveMeasurement (E i)) ∧ ‖ξ‖ = 1 ∧
        p = bornTable (fun i x a => onParty i (E i x a)) ξ} := by
  sorry

/-- For any number of parties with two binary settings each, $\mathcal C_q$ is closed. -/
theorem cq_two_binary_settings_eq_cqa (n : ℕ) :
    Cq (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2) =
      Cqa (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2) := by
  sorry

/-- **Masanes's theorem.** For any number of parties with two binary settings each, every extreme
point of $\mathcal C_{qa}$ is the table of projective measurements on a pure state of one qubit for
each party. -/
theorem extremePoints_two_binary_settings (n : ℕ) :
    Set.extremePoints ℝ (Cqa (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2)) ⊆
      {p | ∃ (E : Fin n → Fin 2 → Fin 2 →
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (ξ : JointSpace fun _ : Fin n => 2),
        (∀ i, IsProjectiveMeasurement (E i)) ∧ ‖ξ‖ = 1 ∧
        p = bornTable (fun i x a => onParty i (E i x a)) ξ} := by
  sorry

/-- For any number of parties with two binary settings each, general measurements on a density
operator give the same tables as projective measurements on a unit vector. -/
theorem cqGeneral_two_binary_settings_eq_cq (n : ℕ) :
    CqGeneral (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2) =
      Cq (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2) := by
  sorry

/-- **Masanes's theorem for general measurements and mixed states.** For any number of parties with
two binary settings each, every extreme point of the set of tables of general measurements on a
density operator is the table of projective measurements on a pure state of one qubit for each
party. -/
theorem extremePoints_cqGeneral_two_binary_settings (n : ℕ) :
    Set.extremePoints ℝ (CqGeneral (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2)) ⊆
      {p | ∃ (E : Fin n → Fin 2 → Fin 2 →
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (ξ : JointSpace fun _ : Fin n => 2),
        (∀ i, IsProjectiveMeasurement (E i)) ∧ ‖ξ‖ = 1 ∧
        p = bornTable (fun i x a => onParty i (E i x a)) ξ} := by
  sorry

/-- **Commuting operators.** For any number of parties with two binary settings each, projective
measurements with commuting operators on one Hilbert space of any dimension give exactly the tables
of finite-dimensional tensor-product strategies: $\mathcal C_{qc} = \mathcal C_q$. -/
theorem cqc_two_binary_settings_eq_cq (n : ℕ) :
    Cqc (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2) =
      Cq (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2) := by
  sorry

/-- **Bell inequalities.** For any number of parties with two binary settings each, every real
linear functional on tables has a largest value on $\mathcal C_{qc}$, and projective measurements on
a pure state of one qubit for each party attain it. -/
theorem exists_qubit_strategy_forall_le (n : ℕ)
    (f : Table (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2) →ₗ[ℝ] ℝ) :
    ∃ (E : Fin n → Fin 2 → Fin 2 →
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (ξ : JointSpace fun _ : Fin n => 2),
        (∀ i, IsProjectiveMeasurement (E i)) ∧ ‖ξ‖ = 1 ∧
        ∀ p ∈ Cqc (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2),
          f p ≤ f (bornTable (fun i x a => onParty i (E i x a)) ξ) := by
  sorry

end OpenQuantumProblem34

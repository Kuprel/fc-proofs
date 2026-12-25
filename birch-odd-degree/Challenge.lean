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
# Challenge: Birch's theorem on forms of odd degree

A form is a homogeneous polynomial. A form of even degree, such as `x₁² + ⋯ + xₙ²`, may have only
the trivial zero over the rational numbers, for every `n`. Birch (1957) proved that this does not
happen in odd degree if there are enough variables: every form of odd degree with rational
coefficients in sufficiently many variables has a nontrivial rational zero. The same holds for
systems of forms of odd degrees and for linear spaces of zeros.

* `green_98.variants.birch`: for every odd `d` there is `ν` such that every form of degree `d` with
  integer coefficients in more than `ν` variables has a nontrivial integer zero.
* `exists_common_zero_subspace`: for all `d`, `r` and `m` there is `N` such that any `r` forms with
  rational coefficients, of odd degrees at most `d`, in `n ≥ N` variables vanish on a common linear
  subspace of `ℚⁿ` of dimension `m`. The degrees may be different.
* `exists_diagonal_zero`: for every odd `d` there is `s` such that every equation
  `a₁ t₁ᵈ + ⋯ + aₛ tₛᵈ = 0` with integer coefficients has a nontrivial integer solution.

The numbers `ν`, `N` and `s` depend only on the degrees, on the number of forms and on `m`, not on
the coefficients. The statements assert that these numbers exist and give no bound for them.

The zero polynomial counts as homogeneous of every degree, so it is allowed in all statements.

The definition `HasNontrivialZero` and the theorem `green_98.variants.birch` are copied from
`FormalConjectures/GreensOpenProblems/98.lean` of Google DeepMind's formal-conjectures repository at
commit `15bd5c6`. Changes: the import is replaced by `Mathlib`; the `category` and `AMS` attributes
are removed; this docstring replaces the original one and the docstring of the theorem is
shortened; the line `open Filter Asymptotics` and the other definitions and statements of the file
are left out. In particular Green's question about the size of the least possible `ν` is not
treated. The other two theorems are not in the formal-conjectures file.

*Reference:*
- [Bi57] B. J. Birch, *Homogeneous forms of odd degree in a large number of variables*,
  Mathematika 4 (1957), 102–105.

Each `sorry` marks a statement to be proved; it is not a proof.
-/

@[expose] public section

open Module

namespace Green98

/--
`HasNontrivialZero d n` says that every homogeneous polynomial $F \in \mathbb{Z}[x_1, \dots, x_n]$
of degree `d` has a zero $x \in \mathbb{Z}^n \setminus \{0\}$. The zero polynomial counts as
homogeneous of every degree; it has nonzero zeros as soon as $n \ge 1$. For $n = 0$ there is no
nonzero $x$, so `HasNontrivialZero d 0` is false.
-/
def HasNontrivialZero (d n : ℕ) : Prop :=
  ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous d →
    ∃ x : Fin n → ℤ, x ≠ 0 ∧ MvPolynomial.eval x F = 0

/--
**Birch's theorem** [Bi57] for one form over the integers. For every odd $d$ there is $\nu$ such
that every homogeneous integral form of degree $d$ in more than $\nu$ variables has a nontrivial
integer zero.
-/
theorem green_98.variants.birch :
    ∀ d : ℕ, Odd d → ∃ ν : ℕ, ∀ n : ℕ, ν < n → HasNontrivialZero d n := by
  sorry

/-- **Birch's theorem** for systems over the rational numbers: `r` forms of odd degrees at most `d`
in sufficiently many variables vanish on a common rational subspace of dimension `m`. The number of
variables that suffices depends only on `d`, `r` and `m`. -/
theorem exists_common_zero_subspace (d r m : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (k : Fin r → ℕ) (F : Fin r → MvPolynomial (Fin n) ℚ),
      (∀ i, Odd (k i) ∧ k i ≤ d ∧ (F i).IsHomogeneous (k i)) →
        ∃ W : Submodule ℚ (Fin n → ℚ), finrank ℚ W = m ∧
          ∀ i, ∀ w ∈ W, MvPolynomial.eval w (F i) = 0 := by
  sorry

/-- For every odd `d` there is `s` such that every diagonal form of degree `d` with integer
coefficients in `s` variables has a nontrivial integer zero. -/
theorem exists_diagonal_zero (d : ℕ) (hd : Odd d) :
    ∃ s : ℕ, ∀ a : Fin s → ℤ, ∃ t : Fin s → ℤ, t ≠ 0 ∧ ∑ i, a i * t i ^ d = 0 := by
  sorry

end Green98

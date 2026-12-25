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
# Challenge: point sets with no four points on a line and few points in general position

Let `g(n)` be the largest number such that every set of `n` points in the plane with no four points
on a line contains `g(n)` points with no three on a line. Erdős asked for the order of `g(n)`
(problem 589 on erdosproblems.com). Balogh and Solymosi [BaSo18] proved the upper bound
`g(n) ≤ n^(5/6 + o(1))`.

* `exists_point_set`: there is a constant `C` such that for every `n ≥ 2` there are `n` points in
  the plane, no four on a line, for which every subset without three points on a line has at most
  `C n^(5/6) (log n)^3` points. The logarithm is the natural one. The value of `C` is not specified.
* `erdos_589.variants.balogh_solymosi`: for every `ε > 0`, `g(n) = O(n^(5/6 + ε))`.
* `erdos_589.variants.sublinear`: `g(n) = o(n)`.

The first theorem implies the other two. No lower bound for `g(n)` is stated, and the order of
`g(n)` is not determined.

In `g` the supremum is taken over the numbers `m ≤ n` such that every set of `n` points without four
on a line has a subset of exactly `m` points without three on a line. Subsets of a set without three
points on a line have the same property, so these are all numbers from `0` to `g(n)`.

Copied from Google DeepMind's formal-conjectures repository at commit `15bd5c6`:

* from `FormalConjecturesForMathlib/Geometry/2d.lean`: the notation `ℝ²` and the definition
  `EuclideanGeometry.NonCollinearFor`, with the variables that it uses. The variables `n`,
  `[Module.Oriented ℝ V (Fin 2)]` and `[Fact (Module.finrank ℝ V = 2)]` of that file, which the
  definition does not use, are left out;
* from `FormalConjectures/ErdosProblems/589.lean`: the definition `g` and the theorems
  `erdos_589.variants.sublinear` and `erdos_589.variants.balogh_solymosi`, with their docstrings.

Changes: the imports are replaced by `Mathlib`; the `category` and `AMS` attributes are removed;
this docstring replaces the original one; the order of the two theorems is reversed; the other
declarations of both files are left out. The theorem `exists_point_set` is not in the
formal-conjectures repository.

*References:*
- [Fu91b] Füredi, Zoltán, *Maximal independent subsets in Steiner systems and in planar
  sets*. SIAM J. Discrete Math. (1991), 196–199.
- [BaSo18] Balogh, József and Solymosi, József, *On the number of points in general
  position in the plane*. Discrete Anal. (2018), Paper No. 16, 20.

Each `sorry` marks a statement to be proved; it is not a proof.
-/

@[expose] public section

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace EuclideanGeometry

variable {V P : Type*}

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- We say a subset `S` of points is non-collinear for $n$ points
if it contains no $n$ points that lie on the same line. -/
def NonCollinearFor (n : ℕ) (S : Set P) : Prop :=
  ∀ (A : Set P), A ⊆ S → A.Finite → A.ncard = n → ¬ Collinear ℝ A

end EuclideanGeometry

open EuclideanGeometry Filter Asymptotics

namespace Erdos589

/-- The largest $m \leq n$ such that every set of $n$ points in $\mathbb{R}^2$ with no
four points on a line contains a subset of $m$ points with no three points on a line. -/
noncomputable def g (n : ℕ) : ℕ :=
  sSup {m | m ≤ n ∧ ∀ S : Finset ℝ², S.card = n → NonCollinearFor 4 (S : Set ℝ²) →
    ∃ T ⊆ S, T.card = m ∧ NonCollinearFor 3 (T : Set ℝ²)}

/-- **Theorem of Balogh and Solymosi** [BaSo18] with an explicit power of the logarithm. For every
`n ≥ 2` there are `n` points in the plane, no four on a line, such that every subset without three
points on a line has at most `C * n ^ (5 / 6) * (log n) ^ 3` points. The constant `C` does not
depend on `n`. -/
theorem exists_point_set : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    ∃ S : Finset ℝ², S.card = n ∧ NonCollinearFor 4 (S : Set ℝ²) ∧
      ∀ T ⊆ S, NonCollinearFor 3 (T : Set ℝ²) →
        (T.card : ℝ) ≤ C * (n : ℝ) ^ (5 / 6 : ℝ) * Real.log n ^ 3 := by
  sorry

/-- Balogh and Solymosi [BaSo18] improved the upper bound to
$g(n)\ll n^{5/6+o(1)}$. Equivalently, for every $\varepsilon>0$,
$g(n)\ll n^{5/6+\varepsilon}$. -/
theorem erdos_589.variants.balogh_solymosi :
    ∀ ε : ℝ, 0 < ε → (fun n => (g n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (5 / 6 + ε : ℝ)) := by
  sorry

/-- Erdős thought that $g(n)\gg n$, but in fact $g(n)=o(n)$.
Füredi [Fu91b] proved this using the density Hales–Jewett theorem. -/
theorem erdos_589.variants.sublinear :
    (fun n => (g n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  sorry

end Erdos589

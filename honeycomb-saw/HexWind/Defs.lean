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
# Definitions

`SelfAvoidingWalk.hexagonalLattice`, `SelfAvoidingWalk.numSAWFrom` and
`SelfAvoidingWalk.connectiveConstant` are copied from
`FormalConjectures/Wikipedia/SelfAvoidingWalk.lean` in google-deepmind/formal-conjectures.
The other definitions describe the turning of polygonal paths in the plane and place the
lattice in the plane as a regular honeycomb with unit edges.
-/

@[expose] public section

open Complex Real Filter

open scoped Topology

namespace SelfAvoidingWalk

/--
The hexagonal (honeycomb) lattice, in its *brick-wall* presentation on $\mathbb{Z}^2$.  The
vertices are the points of $\mathbb{Z}^2$; every point is joined to its two horizontal neighbours
$(x \pm 1, y)$, and a vertical edge joins $(x, y)$ to $(x, y + 1)$ exactly when $x + y$ is even.
The resulting graph is $3$-regular and isomorphic to the honeycomb lattice: its bounded faces are
hexagons, for instance $(0,0), (1,0), (2,0), (2,1), (1,1), (0,1)$.
-/
def hexagonalLattice : SimpleGraph (ℤ × ℤ) where
  Adj a b :=
    (|a.1 - b.1| = 1 ∧ a.2 = b.2) ∨
      (a.1 = b.1 ∧ |a.2 - b.2| = 1 ∧ Even (a.1 + min a.2 b.2))
  symm := by
    constructor
    rintro a b (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨by rw [abs_sub_comm]; exact h1, h2.symm⟩
    · refine Or.inr ⟨h1.symm, by rw [abs_sub_comm]; exact h2, ?_⟩
      rw [← h1, min_comm]
      exact h3
  loopless := by
    constructor
    rintro a (⟨h, -⟩ | ⟨-, h, -⟩) <;> simp at h

/--
The number of self-avoiding walks of length $n$ on a simple graph $G$, starting at vertex
$v$.  A self-avoiding walk is a walk whose vertex sequence has no repetition, modelled as a
`SimpleGraph.Walk` whose support list is `Nodup` (i.e. `IsPath`).  The count is taken over
all possible endpoint vertices.
-/
noncomputable def numSAWFrom {V : Type*} (G : SimpleGraph V) (v : V) (n : ℕ) : ℕ :=
  Set.ncard {p : Σ u, G.Walk v u | p.2.IsPath ∧ p.2.length = n}

/--
The *connective constant* $\mu(G) = \lim_{n \to \infty} c_n^{1/n}$ of a graph `G` based at a vertex
`v`, where $c_n$ is the number of self-avoiding walks of length $n$ from `v`.  For every
vertex-transitive graph this limit exists, by the submultiplicativity $c_{m+n} \le c_m c_n$
(Hammersley and Morton, 1954, via Fekete's subadditive lemma), and is independent of the base
vertex `v`; on graphs where the normalised counts do not converge, the value is the junk default
of `limUnder`.
-/
noncomputable def connectiveConstant {V : Type*} (G : SimpleGraph V) (v : V) : ℝ :=
  limUnder atTop (fun n => (numSAWFrom G v n : ℝ) ^ (1 / (n : ℝ)))

end SelfAvoidingWalk

namespace HexWind

/-- The turning of the polygonal path through `z 0, z 1, …, z N`: the sum of the signed angles
between consecutive segments, measured at the vertices `z 1, …, z (N - 1)`. -/
noncomputable def turning (z : ℕ → ℂ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N - 1), arg ((z (k + 2) - z (k + 1)) / (z (k + 1) - z k))

/-- The turning of the closed polygon through `z 0, …, z (N - 1)` and back to `z N = z 0`,
including the angle at `z 0`. It is meant for a function `z` of period `N`. -/
noncomputable def loopTurning (z : ℕ → ℂ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, arg ((z (k + 2) - z (k + 1)) / (z (k + 1) - z k))

/-- The position of a vertex of the brick-wall lattice in the regular honeycomb with unit edges.
A vertex `(x, y)` with `x + y` even is joined upward to `(x, y + 1)`, one with `x + y` odd
downward to `(x, y - 1)`; horizontal edges point in the directions `±π/6` and `π ± π/6`. -/
noncomputable def hexPos (v : ℤ × ℤ) : ℂ :=
  ⟨Real.sqrt 3 / 2 * v.1, 3 / 2 * v.2 - if Even (v.1 + v.2) then 0 else 1 / 2⟩

/-- The polygonal path that starts at the midpoint of the edge from `v 0` to `v 1`, runs through
the vertices `v 1, …, v m` and ends at the midpoint of the edge from `v m` to `e`. -/
noncomputable def midPath (v : ℕ → ℤ × ℤ) (m : ℕ) (e : ℤ × ℤ) : ℕ → ℂ := fun k =>
  if k = 0 then midpoint ℝ (hexPos (v 0)) (hexPos (v 1))
  else if k ≤ m then hexPos (v k) else midpoint ℝ (hexPos (v m)) (hexPos e)

end HexWind

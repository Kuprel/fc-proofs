# Few points in general position: the upper bound of Balogh and Solymosi

Let `g(n)` be the largest number such that every set of `n` points in the plane with no four points on a
line contains `g(n)` points with no three on a line. Erdős asked for the order of `g(n)`
([problem 589](https://www.erdosproblems.com/589)). This project proves in Lean 4:

| Theorem | Meaning |
| --- | --- |
| `exists_point_set` | There is a constant `C` such that for every `n ≥ 2` there are `n` points in the plane, no four on a line, for which every subset without three on a line has at most `C n^(5/6) (log n)^3` points. |
| `erdos_589.variants.balogh_solymosi` | `g(n) = O(n^(5/6 + ε))` for every `ε > 0`. |
| `erdos_589.variants.sublinear` | `g(n) = o(n)`. |

The first theorem implies the other two. The proof gives a constant `C` of about `6 * 10^15`, which the
statement does not name; the result is an asymptotic one. The bound `n^(5/6 + o(1))` is due to Balogh and
Solymosi (2018), and `g(n) = o(n)` to Füredi (1991). No lower bound is proved, and the order of `g(n)` is
open.

The last two statements and the definitions `g` and `NonCollinearFor` are copied from
[ErdosProblems/589.lean](https://github.com/google-deepmind/formal-conjectures/blob/15bd5c6c7ce128f62e04c2862108ca4358e4c0e3/FormalConjectures/ErdosProblems/589.lean)
and `Geometry/2d.lean` in Google DeepMind's formal-conjectures repository, where the statements are marked
solved and have no proof.

## The proof

The points come from the grid `{0, ..., m - 1}³` with `m = s³`.

1. `Supersat.lean`: a set of `N ≥ 12 m²` grid points contains at least `N⁴ / (4000 m⁶)` ordered collinear
   triples. The proof counts triples on lines in many directions and uses convexity.
2. `Step.lean`: one step of the container method. If a set has many collinear triples, then a small family
   of subsets, each with at most `63/64` of the triples, covers all subsets without collinear triples.
3. `Family.lean`: the step is repeated a number of times of order `log s`. All sets of grid points without three on a line
   lie in a small family of sets with at most `100 s⁸` points each.
4. `Lines.lean`, `Sample.lean`: the grid has at most `500 m⁶ (1 + log m)` ordered collinear quadruples. So
   about `s⁶ / log s` random points remain without four on a line after a few are removed, and no set of
   the family contains more than about `s⁵ (log s)²` of them.
5. `Plane.lean`, `Main.lean`: the map `(x, y, z) ↦ (x + Kz, y + K²z)` with a large integer `K` sends these
   points to the plane and creates no new collinear triples. The choice of `s` gives the theorem.

Balogh and Solymosi quote the container theorem of Saxton and Thomason, and count triples on lines whose
direction has a prime coordinate. Here the container step is proved directly, and the directions have two
coprime coordinates.

## Sources

- J. Balogh, J. Solymosi, *On the number of points in general position in the plane*,
  [Discrete Analysis 2018:16](https://doi.org/10.19086/da.4438), [arXiv:1704.05089](https://arxiv.org/abs/1704.05089),
  Theorem 2.1.
- Z. Füredi, *Maximal independent subsets in Steiner systems and in planar sets*,
  [SIAM J. Discrete Math. 4 (1991), 196–199](https://doi.org/10.1137/0404019). Not read.
- Another Lean proof of `g(n) = O(n^(5/6 + ε))` and of `g(n) = o(n)` is in the repository of the site
  [Left to Solve](https://github.com/lefttosolve2/open-math-agents/blob/e820ca5994bcf57344b1b44cd0158272474aa396/proofs/erdos-589.R1.H2.R1.H2.lean).
  It was found after this proof was finished, and no code is shared. `exists_point_set` is not stated there.
- `formalization.yaml` lists background and related Lean projects. Among them is a registered proof of
  Füredi's lower bound `sqrt(n log n) = O(g(n))`, PALOMAR-2026-12-22-000069.

All Lean code outside the copied statements is written by AI (Claude), and no human has read it. The Lean
kernel checks the proofs; `Challenge.lean` holds the statements to read.

## Build

Lean 4.38.0-rc2 with Mathlib at its tag `v4.38.0-rc2`: run `lake exe cache get` and `lake build` in this
folder. The compared theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
Licence: Apache-2.0 (`LICENSE` in the repository root).

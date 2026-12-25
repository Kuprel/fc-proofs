# The connective constant of the honeycomb lattice

A self-avoiding walk is a walk on a graph that never visits a vertex twice. Let `c_n` be the number of
self-avoiding walks of length `n` from a fixed vertex. Then `c_(m+n) ≤ c_m c_n`, so `c_n^(1/n)` has a
limit `μ`, the connective constant. This project proves in Lean 4 the theorem of Duminil-Copin and
Smirnov (2012): on the hexagonal (honeycomb) lattice, `μ = √(2 + √2)`. Nienhuis predicted this value in
1982.

| Theorem | Meaning |
| --- | --- |
| `SelfAvoidingWalk.connectiveConstant_hexagonalLattice` | `connectiveConstant hexagonalLattice (0, 0) = √(2 + √2)` |

The statement and the three definitions it uses are copied from
[Wikipedia/SelfAvoidingWalk.lean](https://github.com/google-deepmind/formal-conjectures/blob/298946568015f92ad375c8c8ad30f3a176ca0483/FormalConjectures/Wikipedia/SelfAvoidingWalk.lean)
in Google DeepMind's formal-conjectures repository, where the statement is marked solved and has no
proof. The definitions are:
- `hexagonalLattice`: the lattice drawn as a brick wall on `ℤ²`. Each point is joined to its two
  horizontal neighbours, and to the point above it when `x + y` is even.
- `numSAWFrom`: the number of paths (`SimpleGraph.Walk` with no repeated vertex) of a given length from
  a vertex, counted with `Set.ncard`.
- `connectiveConstant`: `limUnder atTop` of `c_n^(1/n)`.

The proof shows that this limit exists. It uses identical copies of the three definitions, in
`HexWind/Defs.lean`, which also places the lattice in the plane (`hexPos`) and defines the turning of a
path.

## The proof

The proof follows the paper. Walks run from a fixed mid-edge, and a walk through `n` vertices has
weight `x^n` times a phase given by its winding.

1. `Arg.lean`, `Hopf.lean`, `Honeycomb.lean`, `WindingAux.lean`, `Winding.lean`: the winding of a walk
   on the honeycomb. A discrete form of Hopf's Umlaufsatz holds for simple paths and loops. It gives
   the winding of a walk that leaves through the top or the bottom of the domain used in step 3
   (`Winding.lean`); `Boundary.lean` uses it for the slanted sides.
2. `Sym.lean`, `Walk.lean`: symmetries of the lattice, and walks in a domain with their weights. A walk
   can be extended by one step, and a loop at its end can be reversed.
3. `Vertex.lean`, `Boundary.lean`: at the critical weight `x_c = 1/√(2 + √2)`, with `σ = 5/8`, the
   weighted walks ending next to a vertex cancel (Lemma 1 of the paper). Summed over a trapezoid this
   gives the identity `B + cos(3π/8) A + cos(π/4) E = 1` between the walks that end on each side (the
   lemma of Section 3). The trapezoid has the shape of the paper's domain turned a quarter turn
   counterclockwise, so walks that leave through its top, bottom and slanted sides have the paper's
   windings `0`, `±π` and `±2π/3`. Unlike the paper's domain, it is not symmetric about the starting
   mid-edge; the proof takes real parts instead of using that symmetry.
4. `StripCut.lean`, `Strip.lean`: by step 3, bridges have sum at most 1 at `x_c`. Cutting a walk at
   its first visit to the far side gives the recursion of the paper in the form
   `A_(T+1) − A_T ≤ B_(T+1)² / x_c`. The paper prints `x_c B_(T+1)²`, but the two pieces together have
   one vertex more than the walk, which gives the factor `1/x_c`; either constant works in the
   argument. With it, the walks in a half-plane have infinite weighted sum at `x_c`.
5. `Count.lean`: self-avoiding walks as lists. `numSAWFrom` is the size of a finite set, and
   `c_(m+n) ≤ c_m c_n`.
6. `HWBridge.lean`, `HWLink.lean`: the Hammersley–Welsh decomposition of a walk into bridges of
   decreasing widths. Below `x_c` the bridge sums decay geometrically in the width, so the weighted sum
   of all walks is finite.
7. `Main.lean`: Fekete's lemma (`Submultiplicative.tendsto_lim` in Mathlib) gives the limit. Steps 4
   and 6 bound it from below and from above by `1/x_c`.

## Sources and limits

- H. Duminil-Copin and S. Smirnov, *The connective constant of the honeycomb lattice equals √(2+√2)*,
  [Ann. of Math. 175 (2012), 1653–1665](https://doi.org/10.4007/annals.2012.175.3.14),
  [arXiv:1007.0575](https://arxiv.org/abs/1007.0575). The arXiv source (June 2011) was read.
- J. M. Hammersley and D. J. A. Welsh,
  [Quart. J. Math. Oxford 13 (1962), 108–110](https://doi.org/10.1093/qmath/13.1.108), for the
  decomposition into bridges. The paper was not read; the argument is the one given by Duminil-Copin
  and Smirnov.
- This is not the first Lean proof of the theorem. Five solutions of the lean-eval problem
  `honeycomb_connective_constant` were accepted from August 5 to September 5, 2026; their sources are
  private or no longer online. The public proofs are [vbeffara/SAW](https://github.com/vbeffara/SAW)
  (made with Aristotle; last changed in August 2026) and two in
  [facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean): the current one in
  `library/MathlibExt/Combinatorics`, added in December 2026, and an older one that was in the
  repository from August to December 2026. They use their own definitions, none is registered with
  Palomar, and none was used here. This project proves the formal-conjectures statement with that
  file's definitions. `formalization.yaml` lists these projects.
- Nothing is proved about the critical exponents or the scaling limit.
- All Lean code outside the copied definitions and statement is written by AI (Claude), and no human
  has read it. The Lean kernel checks the proofs; `Challenge.lean` holds the statement to read.

## Build

Lean 4.38.0-rc2 with Mathlib at its tag `v4.38.0-rc2`: run `lake exe cache get` and `lake build` in this
folder. The theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
Licence: Apache-2.0 (`LICENSE` in the repository root).

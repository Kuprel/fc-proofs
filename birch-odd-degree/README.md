# Birch's theorem on forms of odd degree

A form is a homogeneous polynomial. A form of even degree, such as `x₁² + ⋯ + xₙ²`, may have only the
trivial rational zero, for every `n`. In odd degree this does not happen if there are enough variables.
This project proves in Lean 4 the theorem of Birch (1957) over the rational numbers:

| Theorem | Meaning |
| --- | --- |
| `green_98.variants.birch` | For every odd `d` there is `ν` such that every form of degree `d` with integer coefficients in more than `ν` variables has a nontrivial integer zero. |
| `exists_common_zero_subspace` | For all `d`, `r`, `m` there is `N` such that any `r` rational forms of odd degrees at most `d` in `n ≥ N` variables vanish on a common subspace of `ℚⁿ` of dimension `m`. |
| `exists_diagonal_zero` | For every odd `d` there is `s` such that every equation `a₁t₁ᵈ + ⋯ + aₛtₛᵈ = 0` with integer coefficients has a nontrivial integer solution. |

The numbers `ν`, `N` and `s` do not depend on the coefficients. The theorems only assert that they
exist. No bound for them is proved.

The first statement and its definition `HasNontrivialZero` are copied from
[GreensOpenProblems/98.lean](https://github.com/google-deepmind/formal-conjectures/blob/15bd5c6c7ce128f62e04c2862108ca4358e4c0e3/FormalConjectures/GreensOpenProblems/98.lean)
in Google DeepMind's formal-conjectures repository, where it is marked solved and has no proof. Green's
[Problem 98](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf) asks for bounds on the
least `ν`; that question is not treated here.

## The proof

1. `Recur.lean`, `Weyl.lean`: Weyl's inequality in inverse form. If an exponential sum over a
   polynomial is large, then the leading coefficient is close to a fraction with small denominator.
2. `Moment.lean`, `Compare.lean`: high moments of these sums have the expected order. So a diagonal
   form in many variables takes the value `0` in a box at least as often, up to a small error, as it
   takes a value `n` with `M ∣ n` and `|n| ≤ H` on average, for suitable `M` and `H`. This is the circle
   method, used to compare counts; no asymptotic formula is needed.
3. `PAdic.lean`, `Gauss.lean`, `Local.lean`: such a form in `s` variables has at least `c M^(s-1)` zeros
   modulo every `M`, with `c > 0` independent of `M`. The proof uses Hensel's lemma for each prime `p`,
   the Erdős–Ginzburg–Ziv theorem if `p` divides `d` and the Chevalley–Warning theorem if it does not,
   and exponential sums modulo `p` for large `p`.
4. `NearZeros.lean`, `Diagonal.lean`: near a real zero, each zero modulo `M` gives many points with
   small values divisible by `M`. With steps 2 and 3 this gives a nontrivial zero.
5. `Splitting.lean`, `Forms.lean`, `Main.lean`: Birch's induction on the degree. The mixed terms in
   `F(tx + y)` have odd degree less than `d` in `x` or in `y`, so they vanish for suitable `x ≠ 0` and all
   `y` in a large subspace. Repeating this makes the form diagonal on a subspace, and step 4 applies.
   The vectors are found one at a time. According to Lampert and Snowden, Birch finds them all at once.

## Sources and limits

- B. J. Birch, *Homogeneous forms of odd degree in a large number of variables*,
  [Mathematika 4 (1957), 102–105](https://doi.org/10.1112/S0025579300001145). The paper was not read.
  Its statement and method are taken from the introductions of
  [Wooley 1998](https://doi.org/10.4064/aa-85-1-79-96) and
  [Lampert and Snowden 2024](https://arxiv.org/abs/2406.18498) and from the
  [Wikipedia article](https://en.wikipedia.org/wiki/Birch%27s_theorem). Birch treats all number fields;
  here the field is `ℚ`.
- H. Davenport, *Analytic Methods for Diophantine Equations and Diophantine Inequalities*
  ([2nd ed., 2005](https://doi.org/10.1017/CBO9780511542893)), is a textbook account. It was not read.
- Wooley (1998) gives explicit bounds for the number of variables.
  [Lampert, Snowden and Ziegler (2025)](https://arxiv.org/abs/2512.00697) prove that, for each bound `d`
  on the degrees, a number of variables polynomial in the number of forms is enough. Neither result is
  proved here.
- `formalization.yaml` lists related Lean projects.
- All Lean code outside the copied statement is written by AI (Claude), and no human has read it. The
  Lean kernel checks the proofs; `Challenge.lean` holds the statements to read.

## Build

Lean 4.38.0-rc2 with Mathlib at its tag `v4.38.0-rc2`: run `lake exe cache get` and `lake build` in this
folder. The compared theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
Licence: Apache-2.0 (`LICENSE` in the repository root).

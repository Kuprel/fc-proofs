# Quantum correlations with two binary settings per party

`n` parties share an entangled state. Each party chooses one of two measurements, and each
measurement has two outcomes. The joint probabilities `p(a | x)` of the outcomes `a` for the choices
`x` form a table. `Cq` is the set of tables that finite-dimensional quantum strategies produce, and
`Cqa` is its closure.

This project proves in Lean 4, for every number of parties:

| Theorem | Meaning |
| --- | --- |
| `oqp_34.variants.two_binary_settings` | `Cqa` is semialgebraic: a finite Boolean combination of polynomial equations and inequalities describes it. |
| `cqa_two_binary_settings_eq_convexHull` | `Cqa` is the convex hull of the tables of strategies with one qubit for each party. |
| `cq_two_binary_settings_eq_cqa` | `Cq` is already closed. |
| `extremePoints_two_binary_settings` | Every extreme point of `Cqa` comes from projective measurements on a pure state with one qubit for each party (Masanes 2005). |
| `cqGeneral_two_binary_settings_eq_cq` | General measurements (POVMs) on a density operator give the same tables as projective measurements on a unit vector. |
| `extremePoints_cqGeneral_two_binary_settings` | Masanes's theorem for the set of tables of general measurements on density operators. |
| `cqc_two_binary_settings_eq_cq` | Projective measurements with commuting operators on one Hilbert space of any dimension give the same tables as finite-dimensional tensor products. |
| `exists_qubit_strategy_forall_le` | Bell inequalities: every real linear functional on tables has a largest value on the set of commuting strategies, and one qubit for each party attains it. |

The first statement and the definitions, except those of general measurements, are copied from
[OpenQuantumProblems/34.lean](https://github.com/google-deepmind/formal-conjectures/blob/15bd5c6c7ce128f62e04c2862108ca4358e4c0e3/FormalConjectures/OpenQuantumProblems/34.lean)
in Google DeepMind's formal-conjectures repository, where it is marked solved and has no proof. Open
Quantum Problem 34 asks whether `Cqa` is semialgebraic in every Bell scenario. The answer is no
(Gao, Ji and Liu 2026), but it is yes with two binary settings for each party. The
[problem page](https://oqp.iqoqi.oeaw.ac.at/the-geometry-of-quantum-nonlocality/) credits the
description of the extreme points to Tsirelson (1980, two parties) and
[Masanes](https://arxiv.org/abs/quant-ph/0512100) (2005, any number of parties), and derives
semialgebraicity from it as in step 6 below.

The reduction to qubits is used in the study of Bell inequalities and in device-independent
cryptography, for example in the security proof of
[Pironio et al. 2009](https://arxiv.org/abs/0903.4460) for a protocol based on the CHSH inequality.

## The proof

1. `Born.lean`: strategies on `ℂ^(d 1) ⊗ ⋯ ⊗ ℂ^(d n)` are rewritten with matrices.
2. `Jordan.lean`: Jordan's lemma. Two projections on a finite-dimensional space split it into
   invariant subspaces of dimension at most two, so each party's space embeds isometrically into
   copies of `ℂ²` on which both measurements are block diagonal.
3. `Transport.lean`, `Blocks.lean`: the embedding does not change the table, and the table of a
   block-diagonal strategy is a convex combination of tables of qubit strategies. So `Cq` lies in the
   convex hull of the qubit tables.
4. `Convex.lean`: direct sums of strategies show that `Cq` is convex, so `Cq` equals that hull.
5. `Compact.lean`, `Caratheodory.lean`: the qubit tables form a compact set, and in finite dimension
   the convex hull of a compact set is compact. So `Cq` is closed and equal to `Cqa`.
6. `Semialg.lean`: by Carathéodory's theorem the hull is the image of a set given by polynomial
   equations and inequalities under a polynomial map, and the Tarski–Seidenberg theorem, imported
   from the [Tau Ceti](https://github.com/TauCetiProject/TauCeti) library, shows that such an image
   is semialgebraic.
7. `General.lean`: a density operator is a sum of rank-one operators, so its table is a convex
   combination of tables of unit vectors. Two general measurements with two outcomes are compressions
   of two projective measurements on two copies of the space (Halmos's dilation).
8. `Local.lean`, `Dihedral.lean`, `Multiplicity.lean`, `Commuting.lean`: in a commuting strategy each
   party has two reflections. They are replaced by permutations of a finite path that swap
   neighbouring points. The new table is in `Cq`, and it differs from the old one only through the
   end points of the paths, whose share goes to zero. So the old table is in the closed set `Cq`.
   The qubit tables are compact and `Cq` is their convex hull, so a linear functional attains its
   largest value at a qubit table.

`Final.lean` puts steps 1 to 7 together.

## Limits

- General measurements and density operators are treated for finite-dimensional tensor products. The
  commuting-operator set uses projective measurements and unit vectors, as in the
  formal-conjectures file.
- All theorems are for two settings and two outcomes per party.
- The proof gives no explicit list of inequalities.
- All Lean code outside the copied statement and definitions is written by AI (Claude), and no human
  has read it. The Lean kernel checks the proofs; `Challenge.lean` holds the statements to read.

## Build

Lean 4.38.0-rc2 with Mathlib and Tau Ceti at their tags `v4.38.0-rc2`. In this folder:

```
lake exe cache get
lake build
```

The compared theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`. Licence:
Apache-2.0 (`LICENSE` in the repository root).

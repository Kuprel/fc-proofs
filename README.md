# Lean proofs for solved Formal Conjectures

Google DeepMind's [formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
collects open and solved problems as Lean 4 statements. Many of the solved ones have a published proof
on paper but no link to a Lean proof. Each folder here gives Lean proofs for one or more of these
statements, often together with a stronger theorem behind them.

| Folder | Result | Formal-conjectures statement |
| --- | --- | --- |
| [birch-odd-degree](birch-odd-degree) | Forms of odd degree in sufficiently many variables have nontrivial rational zeros, and systems of them have linear spaces of zeros (Birch 1957) | [GreensOpenProblems/98](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/98.lean) |
| [oqp34-two-binary-settings](oqp34-two-binary-settings) | Quantum correlations with two binary settings per party: extreme points are qubit strategies, the set is closed and semialgebraic, and commuting operators give nothing new (Tsirelson 1980, Masanes 2005) | [OpenQuantumProblems/34](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OpenQuantumProblems/34.lean) |
| [erdos589-general-position](erdos589-general-position) | There are `n` points in the plane, no four on a line, for which every subset without three points on a line has at most `C n^(5/6) (log n)^3` points (Balogh and Solymosi 2018) | [ErdosProblems/589](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/589.lean) |
| [honeycomb-saw](honeycomb-saw) | The connective constant of the honeycomb lattice is `√(2 + √2)` (Duminil-Copin and Smirnov 2012). Earlier Lean proofs with other definitions exist; the folder's README lists them | [Wikipedia/SelfAvoidingWalk](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/SelfAvoidingWalk.lean) |

Every folder is a separate Lean project (Lean 4.38.0-rc2, Mathlib v4.38.0-rc2) with its own README:

- `Challenge.lean` holds the statements, with a `sorry` in place of each proof. It is the file to read.
- `Solution.lean` holds the same statements with their proofs, which are in the folder's library.
- `comparator.json` lists the theorems that [Palomar](https://palomar-registry.org) compares between
  the two files, and `formalization.yaml` describes sources, scope and authorship.

To build one of them:

```
cd birch-odd-degree
lake exe cache get
lake build
```

All Lean code outside the copied statements is written by AI (Claude), and no human has read it. The
Lean kernel checks the proofs; the proofs use only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

Licence: Apache-2.0.

/-
Copyright 2026 Brett Kuprel. Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import OQP34B.Born
public import OQP34B.Jordan
public import OQP34B.Transport
public import OQP34B.Blocks
public import OQP34B.Convex
public import OQP34B.Compact
public import OQP34B.Caratheodory

/-!
# Two binary settings: the quantum correlations are the convex hull of the qubit tables
-/

@[expose] public section

open scoped Matrix

namespace OpenQuantumProblem34

/-- The table of every finite-dimensional strategy is a convex combination of tables of qubit
strategies: decompose each party's space by Jordan's lemma. -/
theorem matTables_subset_convexHull {n : ℕ} (d : Fin n → ℕ) :
    MatTables (fun i => Fin (d i)) ⊆ convexHull ℝ (QubitTables n) := by
  rintro t ⟨M, ξ, hM, hξ, rfl⟩
  choose K fK dK V Q hQ hV hint using fun i => jordan (M i) (hM i)
  have h := matTable_of_intertwine M (fun i x a => Matrix.blockDiagonal (fun k => Q i k x a)) V hV
    hint ξ
  rw [← h.1]
  exact matTable_blockDiagonal_mem_convexHull Q hQ _ (h.2.trans hξ)

/-- The set `Cq` is the set of tables of matrix strategies of all finite dimensions. -/
theorem cq_eq_iUnion_matTables (n : ℕ) :
    Cq (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2) =
      ⋃ (d : Fin n → ℕ) (_ : ∀ i, 1 ≤ d i), MatTables (fun i => Fin (d i)) := by
  ext p
  simp only [Set.mem_iUnion, ← setOf_bornTable_eq_matTables, Cq, Set.mem_ofPred_eq, exists_prop]

/-- With two binary settings for each party, `Cq` is the convex hull of the qubit tables. -/
theorem cq_eq_convexHull (n : ℕ) :
    Cq (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2) = convexHull ℝ (QubitTables n) := by
  rw [cq_eq_iUnion_matTables]
  exact (Set.iUnion₂_subset fun d _ => matTables_subset_convexHull d).antisymm
    (convexHull_min (qubitTables_subset_iUnion_matTables n) (convex_iUnion_matTables n))

/-- With two binary settings for each party, `Cq` is closed. -/
theorem isClosed_cq (n : ℕ) : IsClosed (Cq (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2)) := by
  rw [cq_eq_convexHull]
  exact (Caratheodory.isCompact_convexHull (isCompact_qubitTables n)).isClosed

/-- With two binary settings for each party, `Cqa` is the convex hull of the qubit tables. -/
theorem cqa_eq_convexHull (n : ℕ) :
    Cqa (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2) = convexHull ℝ (QubitTables n) := by
  rw [Cqa, (isClosed_cq n).closure_eq, cq_eq_convexHull]

end OpenQuantumProblem34

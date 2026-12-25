/-
Copyright 2026 Brett Kuprel. Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import OQP34B.General
public import OQP34B.Main
public import OQP34B.Semialg

/-!
# The statements of `Challenge.lean` for the closure, and Masanes's theorem
-/

@[expose] public section

open scoped InnerProductSpace

namespace OpenQuantumProblem34

/-- The tables of qubit strategies in operator form are the tables `QubitTables`. -/
theorem setOf_qubit_strategies_eq (n : ℕ) :
    {p : BTable n | ∃ (E : Fin n → Fin 2 → Fin 2 →
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (ξ : JointSpace fun _ : Fin n => 2),
        (∀ i, IsProjectiveMeasurement (E i)) ∧ ‖ξ‖ = 1 ∧
        p = bornTable (fun i x a => onParty i (E i x a)) ξ} = QubitTables n :=
  setOf_bornTable_eq_matTables fun _ => 2

/-- For any number of parties with two binary settings each, $\mathcal C_{qa}$ is semialgebraic
(Tsirelson 1980 for two parties, Masanes 2005 for any number). The extreme points come from
projective measurements on a pure state of qubits, and the Tarski–Seidenberg theorem gives a
semialgebraic description. This says nothing about the problem page's stricter form, a finite list
of inequalities $f_i \ge 0$. -/
theorem oqp_34.variants.two_binary_settings (n : ℕ) :
    IsSemialgebraicTables (Cqa (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2)) := by
  rw [cqa_eq_convexHull]
  exact isSemialgebraicTables_convexHull_qubitTables n

/-- For any number of parties with two binary settings each, $\mathcal C_{qa}$ is the convex hull of
the tables of strategies in which every party has the space `ℂ^2`. -/
theorem cqa_two_binary_settings_eq_convexHull (n : ℕ) :
    Cqa (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2) =
      convexHull ℝ {p | ∃ (E : Fin n → Fin 2 → Fin 2 →
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (ξ : JointSpace fun _ : Fin n => 2),
        (∀ i, IsProjectiveMeasurement (E i)) ∧ ‖ξ‖ = 1 ∧
        p = bornTable (fun i x a => onParty i (E i x a)) ξ} := by
  rw [setOf_qubit_strategies_eq, cqa_eq_convexHull]

/-- For any number of parties with two binary settings each, $\mathcal C_q$ is closed. -/
theorem cq_two_binary_settings_eq_cqa (n : ℕ) :
    Cq (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2) =
      Cqa (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2) := by
  rw [Cqa, (isClosed_cq n).closure_eq]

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
  rw [setOf_qubit_strategies_eq, cqa_eq_convexHull]
  exact extremePoints_convexHull_subset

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
  rw [cqGeneral_two_binary_settings_eq_cq, cq_two_binary_settings_eq_cqa]
  exact extremePoints_two_binary_settings n

end OpenQuantumProblem34

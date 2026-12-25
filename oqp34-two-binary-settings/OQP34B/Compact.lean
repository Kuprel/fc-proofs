/-
Copyright 2026 Brett Kuprel. Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import OQP34B.Defs

/-!
# The set of qubit tables is compact
-/

@[expose] public section

open scoped Matrix

namespace OpenQuantumProblem34

namespace Compact

/-- The space of pairs (measurement operators, vector) for qubits. -/
abbrev Data (n : ℕ) : Type :=
  (∀ _ : Fin n, Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) × ((Fin n → Fin 2) → ℂ)

/-- The qubit strategies. -/
def strategies (n : ℕ) : Set (Data n) :=
  {z | (∀ i, IsPM (z.1 i)) ∧ ∑ p, ‖z.2 p‖ ^ 2 = 1}

/-- A box, given by a bound on every coordinate. -/
noncomputable def box (n : ℕ) : Set (Data n) :=
  (Set.univ.pi fun _ => Set.univ.pi fun _ => Set.univ.pi fun _ =>
    Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall 0 1) ×ˢ
    (Set.univ.pi fun _ => Metric.closedBall 0 1)

theorem isCompact_box (n : ℕ) : IsCompact (box n) :=
  (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_univ_pi (X := fun _ : Fin 2 => Fin 2 → ℂ) fun _ =>
      isCompact_univ_pi fun _ => isCompact_closedBall 0 1).prod
    (isCompact_univ_pi fun _ => isCompact_closedBall 0 1)

/-- The entries of a Hermitian idempotent matrix have norm at most one. -/
theorem norm_entry_le {P : Matrix (Fin 2) (Fin 2) ℂ} (h : P.IsHermitian) (hP : P * P = P)
    (k l : Fin 2) : ‖P k l‖ ≤ 1 := by
  have hs : ((∑ j, ‖P k j‖ ^ 2 : ℝ) : ℂ) = P k k := by
    conv_rhs => rw [← hP, Matrix.mul_apply]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← h.apply j k, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hle (j : Fin 2) : ‖P k j‖ ^ 2 ≤ ∑ j, ‖P k j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖P k j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hn : ‖P k k‖ = ∑ j, ‖P k j‖ ^ 2 := by
    rw [← hs, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have h1 := hle k
  have h2 := hle l
  rw [← hn] at h1 h2
  have h3 : ‖P k k‖ ≤ 1 := by nlinarith [norm_nonneg (P k k)]
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 (h2.trans h3)

theorem strategies_subset_box (n : ℕ) : strategies n ⊆ box n := by
  rintro ⟨M, ξ⟩ ⟨hM, hξ⟩
  refine ⟨fun i _ x _ a _ k _ l _ => ?_, fun p _ => ?_⟩
  · rw [mem_closedBall_zero_iff]
    exact norm_entry_le ((hM i).isHermitian x a) ((hM i).mul_self x a) k l
  · rw [mem_closedBall_zero_iff]
    have h : ‖ξ p‖ ^ 2 ≤ ∑ p, ‖ξ p‖ ^ 2 :=
      Finset.single_le_sum (f := fun p => ‖ξ p‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ p)
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 (h.trans hξ.le)

theorem continuous_op {n : ℕ} (i : Fin n) (x a : Fin 2) :
    Continuous fun z : Data n => z.1 i x a := by fun_prop

/-- The conditions on a projective measurement are equations between continuous functions. -/
theorem isClosed_isPM {n : ℕ} (i : Fin n) : IsClosed {z : Data n | IsPM (z.1 i)} := by
  have h : {z : Data n | IsPM (z.1 i)} =
      {z | ∀ x a, (z.1 i x a)ᴴ = z.1 i x a} ∩ {z | ∀ x a, z.1 i x a * z.1 i x a = z.1 i x a} ∩
      {z | ∀ x a b, a ≠ b → z.1 i x a * z.1 i x b = 0} ∩ {z | ∀ x, ∑ a, z.1 i x a = 1} := by
    ext z
    exact ⟨fun h => ⟨⟨⟨h.1, h.2⟩, h.3⟩, h.4⟩, fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩
  rw [h]
  simp only [Set.ofPred_forall]
  have c := continuous_op i
  refine ((IsClosed.inter ?_ ?_).inter ?_).inter ?_
  · exact isClosed_iInter fun x => isClosed_iInter fun a =>
      isClosed_eq (c x a).matrix_conjTranspose (c x a)
  · exact isClosed_iInter fun x => isClosed_iInter fun a =>
      isClosed_eq ((c x a).matrix_mul (c x a)) (c x a)
  · exact isClosed_iInter fun x => isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_iInter fun _ => isClosed_eq ((c x a).matrix_mul (c x b)) continuous_const
  · exact isClosed_iInter fun x =>
      isClosed_eq (continuous_finsetSum _ fun a _ => c x a) continuous_const

theorem isClosed_strategies (n : ℕ) : IsClosed (strategies n) := by
  have h : strategies n =
      (⋂ i, {z : Data n | IsPM (z.1 i)}) ∩ {z | ∑ p, ‖z.2 p‖ ^ 2 = 1} := by
    ext z
    simp [strategies]
  rw [h]
  exact (isClosed_iInter isClosed_isPM).inter (isClosed_eq (by fun_prop) continuous_const)

/-- The table depends continuously on the strategy. -/
theorem continuous_matTable (n : ℕ) : Continuous fun z : Data n => matTable z.1 z.2 := by
  refine continuous_pi fun x => continuous_pi fun a => ?_
  have c (i : Fin n) (k l : Fin 2) : Continuous fun z : Data n => z.1 i (x i) (a i) k l :=
    (continuous_op i (x i) (a i)).matrix_elem k l
  unfold matTable
  fun_prop

end Compact

/-- The tables of qubit strategies form a compact set: it is the image of a closed and bounded set
of pairs (measurements, vector) under a continuous map. -/
theorem isCompact_qubitTables (n : ℕ) : IsCompact (QubitTables n) := by
  have h : QubitTables n =
      (fun z : Compact.Data n => matTable z.1 z.2) '' Compact.strategies n := by
    ext t
    constructor
    · rintro ⟨M, ξ, hM, hξ, rfl⟩
      exact ⟨(M, ξ), ⟨hM, hξ⟩, rfl⟩
    · rintro ⟨⟨M, ξ⟩, ⟨hM, hξ⟩, rfl⟩
      exact ⟨M, ξ, hM, hξ, rfl⟩
  rw [h]
  exact ((Compact.isCompact_box n).of_isClosed_subset (Compact.isClosed_strategies n)
    (Compact.strategies_subset_box n)).image (Compact.continuous_matTable n)

end OpenQuantumProblem34

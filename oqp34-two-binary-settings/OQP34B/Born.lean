/-
Copyright 2026 Brett Kuprel. Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import OQP34B.Defs

/-!
# Strategies as matrices

The Born-rule table of operators acting on the joint space is the table `matTable` of their
matrices.
-/

@[expose] public section

open scoped InnerProductSpace

namespace OpenQuantumProblem34

namespace Born

/-- A matrix acting on one party's coordinate of the joint space. -/
lemma onParty_apply {n : ℕ} {d : Fin n → ℕ} (i : Fin n)
    (m : Matrix (Fin (d i)) (Fin (d i)) ℂ) (ξ : JointSpace d) (p : ∀ i, Fin (d i)) :
    onParty i (Matrix.toEuclideanCLM (𝕜 := ℂ) m) ξ p =
      ∑ k, m (p i) k * ξ (Function.update p i k) := rfl

/-- The matrix entry of the parties in `l`, with a Kronecker delta for every other party. -/
def entry {n : ℕ} {d : Fin n → ℕ} (m : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) (l : List (Fin n))
    (p q : ∀ i, Fin (d i)) : ℂ :=
  ∏ i, if i ∈ l then m i (p i) (q i) else if p i = q i then 1 else 0

/-- With no parties, the matrix entry is the entry of the identity. -/
lemma entry_nil {n : ℕ} {d : Fin n → ℕ} (m : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (p q : ∀ i, Fin (d i)) : entry m [] p q = if p = q then 1 else 0 := by
  simp [entry, Finset.prod_ite_zero, funext_iff]

/-- Applying one more party's matrix collapses the sum over that party's index. -/
lemma entry_cons {n : ℕ} {d : Fin n → ℕ} (m : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (i : Fin n) (l : List (Fin n)) (hi : i ∉ l) (p q : ∀ i, Fin (d i)) :
    ∑ k, m i (p i) k * entry m l (Function.update p i k) q = entry m (i :: l) p q := by
  have h (k : Fin (d i)) : entry m l (Function.update p i k) q =
      (if k = q i then 1 else 0) * ∏ j ∈ Finset.univ.erase i,
        if j ∈ i :: l then m j (p j) (q j) else if p j = q j then 1 else 0 := by
    rw [entry, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [hi]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hj' := Finset.ne_of_mem_erase hj
      simp [hj']
  rw [entry, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [h, ← mul_assoc, ← Finset.sum_mul]
  simp

/-- The product of the operators of the parties in a duplicate-free list, in coordinates. -/
lemma prod_apply {n : ℕ} {d : Fin n → ℕ} (m : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (ξ : JointSpace d) (l : List (Fin n)) (hl : l.Nodup) (p : ∀ i, Fin (d i)) :
    (l.map fun i => onParty i (Matrix.toEuclideanCLM (𝕜 := ℂ) (m i))).prod ξ p =
      ∑ q, entry m l p q * ξ q := by
  induction l generalizing p with
  | nil => simp [entry_nil]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, onParty_apply]
    simp only [ih hl.2, Finset.mul_sum, ← entry_cons m i l hl.1, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]

/-- The Born-rule table of matrices acting on the joint space is their matrix table. -/
lemma bornTable_eq {n : ℕ} {d : Fin n → ℕ}
    (M : ∀ i, Fin 2 → Fin 2 → Matrix (Fin (d i)) (Fin (d i)) ℂ) (ξ : JointSpace d) :
    bornTable (fun i x a => onParty i (Matrix.toEuclideanCLM (𝕜 := ℂ) (M i x a))) ξ =
      matTable M (WithLp.ofLp ξ) := by
  funext x a
  have h := prod_apply (fun i => M i (x i) (a i)) ξ (List.finRange n) (List.nodup_finRange n)
  simp only [bornTable, matTable, List.ofFn_eq_map, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [h p]
  simp only [entry, List.mem_finRange, ite_true, RCLike.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [starRingEnd_apply]
  ring

/-- Matrices form a projective measurement exactly when their operators do. -/
lemma isPM_iff {k : ℕ} (M : Fin 2 → Fin 2 → Matrix (Fin k) (Fin k) ℂ) :
    IsProjectiveMeasurement (fun x a => Matrix.toEuclideanCLM (𝕜 := ℂ) (M x a)) ↔ IsPM M := by
  have hinj := EquivLike.injective (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ))
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x a => hinj ?_, fun x a => hinj ?_, fun x a b hab => hinj ?_, fun x => hinj ?_⟩
    · rw [← Matrix.star_eq_conjTranspose, map_star]
      exact (h1 x a).isSelfAdjoint
    · rw [map_mul]
      exact (h1 x a).isIdempotentElem
    · rw [map_mul, map_zero]
      exact h2 x a b hab
    · rw [map_sum, map_one]
      exact h3 x
  · intro h
    refine ⟨fun x a => ⟨?_, ?_⟩, fun x a b hab => ?_, fun x => ?_⟩
    · rw [IsIdempotentElem, ← map_mul, h.mul_self]
    · rw [IsSelfAdjoint, ← map_star, Matrix.star_eq_conjTranspose, h.isHermitian x a]
    · rw [← map_mul, h.mul_of_ne x a b hab, map_zero]
    · rw [← map_sum, h.sum_eq, map_one]

/-- A vector is a unit vector exactly when its squared coordinates sum to one. -/
lemma norm_eq_one_iff {n : ℕ} {d : Fin n → ℕ} (ξ : JointSpace d) :
    ‖ξ‖ = 1 ↔ ∑ p, ‖ξ p‖ ^ 2 = 1 := by
  rw [← EuclideanSpace.norm_sq_eq, pow_eq_one_iff_of_nonneg (norm_nonneg ξ) two_ne_zero]

end Born

/-- The tables of strategies in which party `i` has the space `ℂ^(d i)` are the tables of matrix
strategies with index sets `Fin (d i)`. -/
theorem setOf_bornTable_eq_matTables {n : ℕ} (d : Fin n → ℕ) :
    {p : BTable n | ∃ (E : (i : Fin n) → Fin 2 → Fin 2 →
        EuclideanSpace ℂ (Fin (d i)) →L[ℂ] EuclideanSpace ℂ (Fin (d i))) (ξ : JointSpace d),
      (∀ i, IsProjectiveMeasurement (E i)) ∧ ‖ξ‖ = 1 ∧
      p = bornTable (fun i x a => onParty i (E i x a)) ξ} =
    MatTables (fun i => Fin (d i)) := by
  ext t
  constructor
  · rintro ⟨E, ξ, hE, hξ, rfl⟩
    obtain ⟨M, rfl⟩ : ∃ M : ∀ i, Fin 2 → Fin 2 → Matrix (Fin (d i)) (Fin (d i)) ℂ,
        E = fun i x a => Matrix.toEuclideanCLM (𝕜 := ℂ) (M i x a) :=
      ⟨fun i x a => (Matrix.toEuclideanCLM (n := Fin (d i)) (𝕜 := ℂ)).symm (E i x a), by simp⟩
    exact ⟨M, WithLp.ofLp ξ, fun i => (Born.isPM_iff (M i)).1 (hE i),
      (Born.norm_eq_one_iff ξ).1 hξ, Born.bornTable_eq M ξ⟩
  · rintro ⟨M, ξ, hM, hξ, rfl⟩
    exact ⟨fun i x a => Matrix.toEuclideanCLM (𝕜 := ℂ) (M i x a), WithLp.toLp 2 ξ,
      fun i => (Born.isPM_iff (M i)).2 (hM i), (Born.norm_eq_one_iff _).2 hξ,
      (Born.bornTable_eq M (WithLp.toLp 2 ξ)).symm⟩

end OpenQuantumProblem34

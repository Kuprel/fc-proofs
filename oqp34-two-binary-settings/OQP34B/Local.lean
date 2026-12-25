/-
Copyright 2026 Brett Kuprel. Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import OQP34B.Born
public import OQP34B.Transport

/-!
# Tensor-product strategies are commuting strategies

An operator of one party acts on the joint space by the tensor product of its matrix with identity
matrices. This action respects sums, products and adjoints, and the actions of different parties
commute.
-/

@[expose] public section

namespace OpenQuantumProblem34

namespace Local

variable {n : ℕ} {d : Fin n → ℕ}

/-- Party `i`'s operator on the joint space, as a tensor product of matrices. -/
theorem onParty_eq (i : Fin n) (m : Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    onParty i (Matrix.toEuclideanCLM (𝕜 := ℂ) m) =
      Matrix.toEuclideanCLM (n := ∀ i, Fin (d i)) (𝕜 := ℂ)
        (Transport.tens (Pi.mulSingle (M := fun j => Matrix (Fin (d j)) (Fin (d j)) ℂ) i m)) := by
  refine ContinuousLinearMap.ext fun ξ => PiLp.ext fun p => ?_
  have h := Born.prod_apply
    (Pi.mulSingle (M := fun j => Matrix (Fin (d j)) (Fin (d j)) ℂ) i m) ξ [i]
    (List.nodup_singleton i) p
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Pi.mulSingle_eq_same] at h
  rw [h]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj, Matrix.one_apply]

/-- Every operator on a coordinate space is the operator of a matrix. -/
theorem exists_matrix {k : ℕ} (T : EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)) :
    ∃ m : Matrix (Fin k) (Fin k) ℂ, Matrix.toEuclideanCLM (𝕜 := ℂ) m = T :=
  ⟨(Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ)).symm T, by simp⟩

theorem onParty_mul (i : Fin n)
    (S T : EuclideanSpace ℂ (Fin (d i)) →L[ℂ] EuclideanSpace ℂ (Fin (d i))) :
    onParty i (S * T) = onParty i S * onParty i T := by
  obtain ⟨s, rfl⟩ := exists_matrix S
  obtain ⟨t, rfl⟩ := exists_matrix T
  rw [← map_mul, onParty_eq, onParty_eq, onParty_eq, ← map_mul, Transport.tens_mul,
    Pi.mulSingle_mul]
  rfl

theorem onParty_star (i : Fin n)
    (S : EuclideanSpace ℂ (Fin (d i)) →L[ℂ] EuclideanSpace ℂ (Fin (d i))) :
    star (onParty i S) = onParty i (star S) := by
  obtain ⟨s, rfl⟩ := exists_matrix S
  rw [← map_star, onParty_eq, onParty_eq, ← map_star, Matrix.star_eq_conjTranspose,
    Transport.tens_conjTranspose]
  congr 2
  funext j
  by_cases hj : j = i
  · subst hj
    simp [Matrix.star_eq_conjTranspose]
  · simp [hj]

theorem onParty_one (i : Fin n) : onParty (d := d) i 1 = 1 := by
  rw [← map_one (Matrix.toEuclideanCLM (n := Fin (d i)) (𝕜 := ℂ)), onParty_eq, Pi.mulSingle_one,
    ← map_one (Matrix.toEuclideanCLM (n := ∀ i, Fin (d i)) (𝕜 := ℂ))]
  exact congrArg _ Transport.tens_one

theorem onParty_zero (i : Fin n) : onParty (d := d) i 0 = 0 := rfl

theorem onParty_add (i : Fin n)
    (S T : EuclideanSpace ℂ (Fin (d i)) →L[ℂ] EuclideanSpace ℂ (Fin (d i))) :
    onParty i (S + T) = onParty i S + onParty i T := rfl

theorem onParty_commute {i j : Fin n} (hij : i ≠ j)
    (S : EuclideanSpace ℂ (Fin (d i)) →L[ℂ] EuclideanSpace ℂ (Fin (d i)))
    (T : EuclideanSpace ℂ (Fin (d j)) →L[ℂ] EuclideanSpace ℂ (Fin (d j))) :
    onParty i S * onParty j T = onParty j T * onParty i S := by
  obtain ⟨s, rfl⟩ := exists_matrix S
  obtain ⟨t, rfl⟩ := exists_matrix T
  rw [onParty_eq, onParty_eq, ← map_mul, ← map_mul, Transport.tens_mul, Transport.tens_mul]
  refine congrArg _ (congrArg Transport.tens ?_)
  exact Pi.mulSingle_commute (f := fun j => Matrix (Fin (d j)) (Fin (d j)) ℂ) hij s t

/-- A measurement of one party is a measurement on the joint space. -/
theorem isProjectiveMeasurement_onParty (i : Fin n) {E : Fin 2 → Fin 2 →
      EuclideanSpace ℂ (Fin (d i)) →L[ℂ] EuclideanSpace ℂ (Fin (d i))}
    (h : IsProjectiveMeasurement E) :
    IsProjectiveMeasurement fun x a => onParty (d := d) i (E x a) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun x a => ⟨?_, ?_⟩, fun x a b hab => ?_, fun x => ?_⟩
  · rw [IsIdempotentElem, ← onParty_mul, (h1 x a).isIdempotentElem.eq]
  · rw [IsSelfAdjoint, onParty_star, (h1 x a).isSelfAdjoint.star_eq]
  · rw [← onParty_mul, h2 x a b hab, onParty_zero]
  · have := h3 x
    rw [Fin.sum_univ_two] at this ⊢
    rw [← onParty_add, this, onParty_one]

end Local

/-- Every table of a finite-dimensional tensor-product strategy is a table of a strategy with
commuting operators on one Hilbert space. -/
theorem cq_subset_cqc (n : ℕ) :
    Cq (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2) ⊆
      Cqc (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2) := by
  rintro p ⟨d, -, E, ξ, hE, hξ, rfl⟩
  exact ⟨JointSpace d, inferInstance, inferInstance, inferInstance,
    fun i x a => onParty i (E i x a), ξ,
    fun i => Local.isProjectiveMeasurement_onParty i (hE i),
    fun i j hij x y a b => Local.onParty_commute hij _ _, hξ, rfl⟩

end OpenQuantumProblem34

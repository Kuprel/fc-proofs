/-
Copyright 2026 Brett Kuprel. Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib

/-!
# The convex hull of a compact set in finite dimension is compact
-/

@[expose] public section

open Module

namespace OpenQuantumProblem34.Caratheodory

/-- **Carathéodory's theorem** with a fixed number of points: in dimension `N` every point of a
convex hull is a convex combination of `N + 1` points. -/
theorem exists_weights {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} {x : E} (hx : x ∈ convexHull ℝ s) :
    ∃ (w : Fin (finrank ℝ E + 1) → ℝ) (z : Fin (finrank ℝ E + 1) → E),
      (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, z j ∈ s) ∧ ∑ j, w j • z j = x := by
  obtain ⟨ι, _, z, w, hz, hai, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hcard : Fintype.card ι ≤ Fintype.card (Fin (finrank ℝ E + 1)) := by
    rw [Fintype.card_fin]
    exact hai.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨y, hy⟩ : s.Nonempty := convexHull_nonempty_iff.1 ⟨x, hx⟩
  refine ⟨Function.extend e w 0, Function.extend e z fun _ => y, fun j => ?_, ?_,
    fun j => ?_, ?_⟩
  · by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [e.injective.extend_apply]
      exact (hw i).le
    · rw [Function.extend_apply' _ _ _ hj, Pi.zero_apply]
  · rw [← hw1]
    refine (Fintype.sum_of_injective e e.injective _ _ (fun j hj => ?_) fun i => ?_).symm
    · rw [Function.extend_apply' _ _ _ hj, Pi.zero_apply]
    · rw [e.injective.extend_apply]
  · by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [e.injective.extend_apply]
      exact hz ⟨i, rfl⟩
    · rwa [Function.extend_apply' _ _ _ hj]
  · rw [← hsum]
    refine (Fintype.sum_of_injective e e.injective _ _ (fun j hj => ?_) fun i => ?_).symm
    · rw [Function.extend_apply' _ _ _ hj, Pi.zero_apply, zero_smul]
    · rw [e.injective.extend_apply, e.injective.extend_apply]

/-- The weights of convex combinations of finitely many points form a compact set. -/
theorem isCompact_weights (N : ℕ) :
    IsCompact {w : Fin N → ℝ | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1} := by
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ))
    (b := 1)) ?_ fun w hw j _ => ⟨hw.1 j, ?_⟩
  · refine IsClosed.and ?_ (isClosed_eq (by fun_prop) continuous_const)
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
  · rw [← hw.2]
    exact Finset.single_le_sum (fun i _ => hw.1 i) (Finset.mem_univ j)

/-- In finite dimension the convex hull of a compact set is compact. -/
theorem isCompact_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  have h : convexHull ℝ s =
      (fun p : (Fin (finrank ℝ E + 1) → ℝ) × (Fin (finrank ℝ E + 1) → E) => ∑ j, p.1 j • p.2 j) ''
        ({w | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1} ×ˢ Set.univ.pi fun _ => s) := by
    ext x
    constructor
    · intro hx
      obtain ⟨w, z, hw, hw1, hz, hsum⟩ := exists_weights hx
      exact ⟨(w, z), ⟨⟨hw, hw1⟩, fun j _ => hz j⟩, hsum⟩
    · rintro ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun j _ => hw.1 j) hw.2
        fun j _ => subset_convexHull ℝ s (hz j trivial)
  rw [h]
  refine ((isCompact_weights _).prod (isCompact_univ_pi fun _ => hs)).image ?_
  fun_prop

end OpenQuantumProblem34.Caratheodory

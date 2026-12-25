/-
Copyright 2026 Brett Kuprel. Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import OQP34B.Main

/-!
# General measurements and mixed states

For two binary settings per party, general measurements on a density operator give the same tables
as projective measurements on a unit vector. A density operator is a sum of rank-one operators, so
its table is a convex combination of tables of unit vectors. A general measurement with two outcomes
is the compression of a projective one on two copies of the space (Halmos's dilation), with the
same embedding for both settings.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

noncomputable section

namespace OpenQuantumProblem34

namespace General

/-! ### Rank-one states -/

/-- The trace of `|ξ⟩⟨ξ| B` is `⟪ξ, B ξ⟫`. -/
theorem trace_rankOne_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] (ξ : H) (B : H →L[ℂ] H) :
    LinearMap.trace ℂ H ((InnerProductSpace.rankOne ℂ ξ ξ * B : H →L[ℂ] H) : H →ₗ[ℂ] H) =
      ⟪ξ, B ξ⟫_ℂ := by
  rw [ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp, InnerProductSpace.trace_rankOne,
    ContinuousLinearMap.adjoint_inner_left]

/-- Projective measurements on a unit vector are general measurements on a density operator. -/
theorem cq_subset_cqGeneral {n : ℕ} (X A : Fin n → Type*) [∀ i, Fintype (A i)] :
    Cq X A ⊆ CqGeneral X A := by
  rintro p ⟨d, hd, E, ξ, hE, hξ, rfl⟩
  refine ⟨d, hd, E, InnerProductSpace.rankOne ℂ ξ ξ,
    fun i => ⟨fun x a => .of_isStarProjection ((hE i).1 x a), (hE i).2.2⟩,
    InnerProductSpace.isPositive_rankOne_self ξ, ?_, ?_⟩
  · rw [InnerProductSpace.trace_rankOne, inner_self_eq_norm_sq_to_K, hξ]
    simp
  · funext x a
    rw [trace_rankOne_mul]
    rfl

/-! ### The dilation of a general measurement -/

/-- For `0 ≤ T ≤ 1` there is a self-adjoint square root of `T (1 - T)` that commutes with `T`. -/
theorem exists_sqrt {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {T : A}
    (h0 : 0 ≤ T) (h1 : T ≤ 1) :
    ∃ S : A, IsSelfAdjoint S ∧ S * S = T * (1 - T) ∧ S * T = T * S := by
  have hT : IsSelfAdjoint T := .of_nonneg h0
  have e : cfc (fun t : ℝ => t) T = T := cfc_id' ℝ T
  have e1 : cfc (fun t : ℝ => 1 - t) T = 1 - T := by
    rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun t => t) T, cfc_const_one ℝ T, e]
  refine ⟨cfc (fun t : ℝ => √(t * (1 - t))) T, cfc_predicate _ _, ?_, ?_⟩
  · calc _ = cfc (fun t : ℝ => t * (1 - t)) T := by
          rw [← cfc_mul (fun t : ℝ => √(t * (1 - t))) (fun t : ℝ => √(t * (1 - t))) T]
          exact cfc_congr fun t ht => Real.mul_self_sqrt (mul_nonneg
            (spectrum_nonneg_of_nonneg h0 ht)
            (sub_nonneg.2 ((CFC.le_one_iff (R := ℝ) T).1 h1 t ht)))
      _ = T * (1 - T) := by rw [cfc_mul (fun t : ℝ => t) (fun t => 1 - t) T, e, e1]
  · have h := (cfc_commute_cfc (fun t : ℝ => √(t * (1 - t))) (fun t => t) T).eq
    rwa [e] at h

/-- The embedding of `ℂ^k` as the first of two copies. -/
def incl (k : ℕ) : Matrix (Fin k ⊕ Fin k) (Fin k) ℂ := Matrix.fromRows 1 0

/-- The embedding is an isometry. -/
theorem incl_isometry (k : ℕ) : (incl k)ᴴ * incl k = 1 := by
  simp [incl, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromRows]

/-- **Halmos's dilation.** Two general measurements with two outcomes are compressions of two
projective measurements on two copies of the space, with one embedding for both settings. -/
theorem exists_dilation {k : ℕ} (M : Fin 2 → Fin 2 → Matrix (Fin k) (Fin k) ℂ)
    (hM : IsGeneralMeasurement fun x a => Matrix.toEuclideanCLM (𝕜 := ℂ) (M x a)) :
    ∃ N : Fin 2 → Fin 2 → Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ,
      IsPM N ∧ ∀ x a, (incl k)ᴴ * N x a * incl k = M x a := by
  let e := Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ)
  have hinj : Function.Injective e := e.injective
  have hsum : ∀ x, M x 0 + M x 1 = 1 := fun x => hinj <| by
    rw [map_add, map_one, ← hM.2 x, Fin.sum_univ_two]
  have hS : ∀ x, ∃ S : Matrix (Fin k) (Fin k) ℂ, S.IsHermitian ∧
      S * S = M x 0 * (1 - M x 0) ∧ S * M x 0 = M x 0 * S := fun x => by
    have h0 : 0 ≤ e (M x 0) := (hM.1 x 0).nonneg
    have h1 : e (M x 0) ≤ 1 := by
      rw [← sub_nonneg, ← map_one e, ← map_sub, ← hsum x, add_sub_cancel_left]
      exact (hM.1 x 1).nonneg
    obtain ⟨S, hS, hSS, hST⟩ := exists_sqrt h0 h1
    obtain ⟨S, rfl⟩ : ∃ R, e R = S := EquivLike.surjective e S
    refine ⟨S, hinj ?_, hinj ?_, hinj ?_⟩
    · rw [← Matrix.star_eq_conjTranspose, map_star]
      exact hS
    · rw [map_mul, map_mul, map_sub, map_one, hSS]
    · rw [map_mul, map_mul, hST]
  choose S hSh hSS hST using hS
  have hT : ∀ x, (M x 0).IsHermitian := fun x => hinj <| by
    rw [← Matrix.star_eq_conjTranspose, map_star]
    exact (hM.1 x 0).isSelfAdjoint
  let P : Fin 2 → Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ := fun x =>
    Matrix.fromBlocks (M x 0) (S x) (S x) (1 - M x 0)
  have hP : ∀ x, (incl k)ᴴ * P x * incl k = M x 0 := fun x => by
    simp [P, incl, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
  refine ⟨fun x => ![P x, 1 - P x], Jordan.isPM_of P (fun x => ?_) (fun x => ?_), fun x => ?_⟩
  · exact Matrix.IsHermitian.fromBlocks (hT x) (hSh x) (Matrix.isHermitian_one.sub (hT x))
  · simp only [P, Matrix.fromBlocks_multiply, hSS, hST, mul_sub, sub_mul, mul_one, one_mul]
    congr 1 <;> abel
  · refine Fin.forall_fin_two.2 ⟨hP x, ?_⟩
    change (incl k)ᴴ * (1 - P x) * incl k = M x 1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, incl_isometry, hP, ← hsum x,
      add_sub_cancel_left]

/-- If the operators `M i x a` are compressions of `N i x a` to a subspace, embedded by `V i`, then
the strategy `N` with the embedded vector has the same table as the strategy `M`. -/
theorem matTable_compression {n : ℕ} {I J : Fin n → Type} [∀ i, Fintype (I i)]
    [∀ i, Fintype (J i)] (M : ∀ i, Fin 2 → Fin 2 → Matrix (I i) (I i) ℂ)
    (N : ∀ i, Fin 2 → Fin 2 → Matrix (J i) (J i) ℂ) (V : ∀ i, Matrix (J i) (I i) ℂ)
    (h : ∀ i x a, (V i)ᴴ * N i x a * V i = M i x a) (ξ : (∀ i, I i) → ℂ) :
    matTable N (Transport.tens V *ᵥ ξ) = matTable M ξ := by
  funext x a
  rw [Transport.matTable_eq, Transport.matTable_eq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Transport.tens_conjTranspose, Transport.tens_mul,
    Transport.tens_mul]
  simp only [← h, Matrix.mul_assoc]

/-- General measurements on a unit vector give a table in `Cq`. -/
theorem matTable_mem_cq {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    (M : ∀ i, Fin 2 → Fin 2 → Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (hM : ∀ i, IsGeneralMeasurement fun x a => Matrix.toEuclideanCLM (𝕜 := ℂ) (M i x a))
    (ξ : (∀ i, Fin (d i)) → ℂ) (hξ : ∑ p, ‖ξ p‖ ^ 2 = 1) :
    matTable M ξ ∈ Cq (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2) := by
  choose N hN hNM using fun i => exists_dilation (M i) (hM i)
  have hnorm := (matTable_of_intertwine (fun i _ _ => (0 : Matrix (Fin (d i)) (Fin (d i)) ℂ))
    (fun i _ _ => 0) (fun i => incl (d i)) (fun i => incl_isometry (d i)) (by simp) ξ).2
  have hmem : matTable M ξ ∈ MatTables fun i => Fin (d i) ⊕ Fin (d i) :=
    ⟨N, Transport.tens (fun i => incl (d i)) *ᵥ ξ, hN, hnorm.trans hξ,
      (matTable_compression M N (fun i => incl (d i)) hNM ξ).symm⟩
  rw [cq_eq_iUnion_matTables]
  exact Set.mem_iUnion₂.2 ⟨fun i => d i + d i, fun i => (hd i).trans (Nat.le_add_right _ _),
    Convex.matTables_subset (fun _ => finSumFinEquiv.symm) hmem⟩

/-! ### Mixed states -/

/-- The table of any vector is its squared norm times a table in `Cq`. -/
theorem exists_mem_cq {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    (M : ∀ i, Fin 2 → Fin 2 → Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (hM : ∀ i, IsGeneralMeasurement fun x a => Matrix.toEuclideanCLM (𝕜 := ℂ) (M i x a))
    (ξ : JointSpace d) (h : ξ ≠ 0) :
    ∃ z ∈ Cq (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2),
      matTable M ξ.ofLp = ‖ξ‖ ^ 2 • z := by
  have h' : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 h
  refine ⟨matTable M fun p => ((‖ξ‖⁻¹ : ℝ) : ℂ) * ξ p, matTable_mem_cq hd M hM _ ?_, ?_⟩
  · simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, ← mul_pow, inv_mul_cancel₀ h', one_pow]
  · rw [Blocks.matTable_smul, smul_smul, ← mul_pow, mul_inv_cancel₀ h', one_pow, one_smul]

/-- General measurements on a density operator give a table in `Cq`. -/
theorem cqGeneral_subset_cq (n : ℕ) :
    CqGeneral (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2) ⊆
      Cq (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2) := by
  rintro p ⟨d, hd, E, ρ, hE, hρ, htr, rfl⟩
  obtain ⟨M, rfl⟩ : ∃ M : ∀ i, Fin 2 → Fin 2 → Matrix (Fin (d i)) (Fin (d i)) ℂ,
      E = fun i x a => Matrix.toEuclideanCLM (𝕜 := ℂ) (M i x a) :=
    ⟨fun i x a => (Matrix.toEuclideanCLM (n := Fin (d i)) (𝕜 := ℂ)).symm (E i x a), by simp⟩
  obtain ⟨m, u, rfl⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.1 hρ
  have hw : ∑ j, ‖u j‖ ^ 2 = 1 := by
    rw [ContinuousLinearMap.toLinearMap_sum, map_sum] at htr
    simp only [InnerProductSpace.trace_rankOne, inner_self_eq_norm_sq_to_K] at htr
    exact Complex.ofReal_injective (by push_cast; exact htr)
  have htab : (fun x a => (LinearMap.trace ℂ (JointSpace d)
      (((∑ j, InnerProductSpace.rankOne ℂ (u j) (u j)) * (List.ofFn fun i =>
        onParty i (Matrix.toEuclideanCLM (𝕜 := ℂ) (M i (x i) (a i)))).prod :
          JointSpace d →L[ℂ] JointSpace d) : JointSpace d →ₗ[ℂ] JointSpace d)).re : BTable n) =
      ∑ j, matTable M (u j).ofLp := by
    funext x a
    rw [Finset.sum_mul, ContinuousLinearMap.toLinearMap_sum, map_sum, Complex.re_sum,
      Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [trace_rankOne_mul, ← Born.bornTable_eq]
    rfl
  rw [htab]
  obtain ⟨j₀, -, h₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw.trans_ne one_ne_zero)
  obtain ⟨z₀, hz₀, -⟩ := exists_mem_cq hd M hE (u j₀) (by rintro h; simp [h] at h₀)
  have key : ∀ j, ∃ z ∈ Cq (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2),
      matTable M (u j).ofLp = ‖u j‖ ^ 2 • z := fun j => by
    by_cases h : u j = 0
    · refine ⟨z₀, hz₀, ?_⟩
      rw [h, norm_zero, zero_pow two_ne_zero, zero_smul]
      funext x a
      simp [matTable]
    · exact exists_mem_cq hd M hE (u j) h
  choose z hz hzt using key
  rw [Finset.sum_congr rfl fun j _ => hzt j]
  refine Convex.sum_mem ?_ (fun j _ => sq_nonneg _) hw fun j _ => hz j
  rw [cq_eq_convexHull]
  exact convex_convexHull ℝ _

end General

/-- For any number of parties with two binary settings each, general measurements on a density
operator give the same tables as projective measurements on a unit vector. -/
theorem cqGeneral_two_binary_settings_eq_cq (n : ℕ) :
    CqGeneral (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2) =
      Cq (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2) :=
  (General.cqGeneral_subset_cq n).antisymm (General.cq_subset_cqGeneral _ _)

end OpenQuantumProblem34

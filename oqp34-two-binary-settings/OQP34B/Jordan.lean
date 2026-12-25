/-
Copyright 2026 Brett Kuprel. Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import OQP34B.Defs

/-!
# Two projections decompose into qubit blocks (Jordan's lemma)
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace OpenQuantumProblem34.Jordan

section Space

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- In a nonzero invariant subspace there is a common eigenvector of `P` and `P * Q`. -/
lemma exists_vector (P Q : E →ₗ[ℂ] E) (hP : ∀ x, P (P x) = P x) (U : Submodule ℂ E)
    (hPU : ∀ x ∈ U, P x ∈ U) (hQU : ∀ x ∈ U, Q x ∈ U) (hU : U ≠ ⊥) :
    ∃ u ∈ U, u ≠ 0 ∧ ∃ a c : ℂ, P u = a • u ∧ P (Q u) = c • u := by
  by_cases h0 : ∀ x ∈ U, P x = 0
  · have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.2 hU
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Q.restrict hQU)
    obtain ⟨u, hu⟩ := hc.exists_hasEigenvector
    refine ⟨u, u.2, fun h => hu.2 (Subtype.ext h), 0, 0, ?_, ?_⟩
    · rw [h0 _ u.2, zero_smul]
    · rw [h0 _ (hQU _ u.2), zero_smul]
  · push Not at h0
    obtain ⟨x, hx, hx0⟩ := h0
    have hmem : ∀ y ∈ U.map P, y ∈ U := by
      rintro _ ⟨y, hy, rfl⟩
      exact hPU y hy
    have hinv : ∀ y ∈ U.map P, (P ∘ₗ Q) y ∈ U.map P := fun y hy =>
      Submodule.mem_map_of_mem (hQU y (hmem y hy))
    have : Nontrivial (U.map P) := Submodule.nontrivial_iff_ne_bot.2 fun h =>
      hx0 ((Submodule.mem_bot ℂ).1 (h ▸ Submodule.mem_map_of_mem hx))
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((P ∘ₗ Q).restrict hinv)
    obtain ⟨u, hu⟩ := hc.exists_hasEigenvector
    refine ⟨u, hmem _ u.2, fun h => hu.2 (Subtype.ext h), 1, c, ?_, ?_⟩
    · obtain ⟨y, -, hy⟩ := u.2
      rw [← hy, hP, one_smul]
    · exact congrArg Subtype.val hu.apply_eq_smul

/-- A nonzero invariant subspace contains a nonzero invariant subspace of dimension at most 2. -/
lemma exists_small (P Q : E →ₗ[ℂ] E) (hP : ∀ x, P (P x) = P x) (hQ : ∀ x, Q (Q x) = Q x)
    (U : Submodule ℂ E)
    (hPU : ∀ x ∈ U, P x ∈ U) (hQU : ∀ x ∈ U, Q x ∈ U) (hU : U ≠ ⊥) :
    ∃ W ≤ U, W ≠ ⊥ ∧ Module.finrank ℂ W ≤ 2 ∧ (∀ x ∈ W, P x ∈ W) ∧ ∀ x ∈ W, Q x ∈ W := by
  classical
  obtain ⟨u, huU, hu0, a, c, ha, hc⟩ := exists_vector P Q hP U hPU hQU hU
  have h1 : u ∈ Submodule.span ℂ {u, Q u} := Submodule.subset_span (by simp)
  have h2 : Q u ∈ Submodule.span ℂ {u, Q u} := Submodule.subset_span (by simp)
  refine ⟨Submodule.span ℂ {u, Q u}, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    exacts [huU, hQU _ huU]
  · intro h
    rw [h] at h1
    exact hu0 ((Submodule.mem_bot ℂ).1 h1)
  · have h := finrank_span_finset_le_card (R := ℂ) ({u, Q u} : Finset E)
    rw [Finset.coe_pair] at h
    exact h.trans Finset.card_le_two
  · intro x hx
    obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.1 hx
    rw [map_add, map_smul, map_smul, ha, hc]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ h1))
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ h1))
  · intro x hx
    obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.1 hx
    rw [map_add, map_smul, map_smul, hQ]
    exact add_mem (Submodule.smul_mem _ _ h2) (Submodule.smul_mem _ _ h2)

/-- A subspace of dimension at most 2 has an orthonormal basis, padded with zeros to 2 vectors. -/
lemma exists_pair (W : Submodule ℂ E) (hW : Module.finrank ℂ W ≤ 2) :
    ∃ g : Fin 2 → E, (∀ i, g i ∈ W) ∧ ∀ ξ ∈ W, ∑ i, ⟪g i, ξ⟫_ℂ • g i = ξ := by
  have key : ∀ r, Module.finrank ℂ W = r → ∃ b : Fin r → E, (∀ i, b i ∈ W) ∧
      ∀ ξ ∈ W, ∑ i, ⟪b i, ξ⟫_ℂ • b i = ξ := by
    rintro r rfl
    refine ⟨fun i => stdOrthonormalBasis ℂ W i, fun i => (stdOrthonormalBasis ℂ W i).2, ?_⟩
    intro ξ hξ
    simpa using congrArg Subtype.val ((stdOrthonormalBasis ℂ W).sum_repr' ⟨ξ, hξ⟩)
  obtain h | h | h : Module.finrank ℂ W = 0 ∨ Module.finrank ℂ W = 1 ∨
      Module.finrank ℂ W = 2 := by omega
  · obtain ⟨b, -, hb⟩ := key 0 h
    exact ⟨0, fun _ => W.zero_mem, fun ξ hξ => by simpa using hb ξ hξ⟩
  · obtain ⟨b, hbW, hb⟩ := key 1 h
    refine ⟨![b 0, 0], ?_, fun ξ hξ => by simpa using hb ξ hξ⟩
    rw [Fin.forall_fin_two]
    exact ⟨hbW 0, W.zero_mem⟩
  · exact key 2 h

/-- Every invariant subspace of two symmetric idempotents splits into blocks of dimension at
most 2. -/
lemma exists_blocks (T : Fin 2 → E →ₗ[ℂ] E) (hT : ∀ x ξ, T x (T x ξ) = T x ξ)
    (hS : ∀ x ξ η, ⟪T x ξ, η⟫_ℂ = ⟪ξ, T x η⟫_ℂ) (n : ℕ) :
    ∀ U : Submodule ℂ E, Module.finrank ℂ U ≤ n → (∀ x, ∀ ξ ∈ U, T x ξ ∈ U) →
      ∃ (m : ℕ) (f : Fin m → Fin 2 → E), (∀ k i, f k i ∈ U) ∧
        (∀ ξ ∈ U, ∑ k, ∑ i, ⟪f k i, ξ⟫_ℂ • f k i = ξ) ∧
        ∀ x k i, ∑ j, ⟪f k j, T x (f k i)⟫_ℂ • f k j = T x (f k i) := by
  induction n with
  | zero =>
    intro U hU _
    have hU : U = ⊥ := Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hU)
    subst hU
    exact ⟨0, fun k => k.elim0, fun k => k.elim0,
      fun ξ hξ => by simp [(Submodule.mem_bot ℂ).1 hξ], fun _ k => k.elim0⟩
  | succ n ih =>
    intro U hU hTU
    by_cases h0 : U = ⊥
    · exact ih U (by rw [h0, finrank_bot]; exact Nat.zero_le n) hTU
    obtain ⟨W, hWU, hW0, hW2, hPW, hQW⟩ :=
      exists_small (T 0) (T 1) (hT 0) (hT 1) U (hTU 0) (hTU 1) h0
    have hTW : ∀ x, ∀ ξ ∈ W, T x ξ ∈ W := Fin.forall_fin_two.2 ⟨hPW, hQW⟩
    obtain ⟨g, hgW, hg⟩ := exists_pair W hW2
    have hlt : U ⊓ Wᗮ < U := by
      refine lt_of_le_of_ne inf_le_left fun h => hW0 ?_
      rw [Submodule.eq_bot_iff]
      intro w hw
      have h1 : w ∈ Wᗮ := (inf_eq_left.1 h) (hWU hw)
      exact inner_self_eq_zero.1 ((Submodule.mem_orthogonal W w).1 h1 w hw)
    obtain ⟨m, f, hfU, hf, hfT⟩ := ih (U ⊓ Wᗮ)
      (Nat.lt_succ_iff.1 ((Submodule.finrank_lt_finrank_of_lt hlt).trans_le hU))
      (fun x ξ hξ => ⟨hTU x ξ hξ.1, (Submodule.mem_orthogonal W _).2 fun w hw => by
        rw [← hS]
        exact (Submodule.mem_orthogonal W ξ).1 hξ.2 _ (hTW x w hw)⟩)
    refine ⟨m + 1, Fin.cons g f, ?_, ?_, ?_⟩
    · exact Fin.cases (fun i => hWU (hgW i)) (fun k i => (hfU k i).1)
    · intro ξ hξ
      obtain ⟨w, hw, v, hv, rfl⟩ := W.exists_add_mem_mem_orthogonal ξ
      have hvU : v ∈ U := by simpa using sub_mem hξ (hWU hw)
      have e1 : ∀ i, ⟪g i, w + v⟫_ℂ = ⟪g i, w⟫_ℂ := fun i => by
        rw [inner_add_right, (Submodule.mem_orthogonal W v).1 hv _ (hgW i), add_zero]
      have e2 : ∀ k i, ⟪f k i, w + v⟫_ℂ = ⟪f k i, v⟫_ℂ := fun k i => by
        rw [inner_add_right, (Submodule.mem_orthogonal' W _).1 (hfU k i).2 w hw, zero_add]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, e1, e2]
      rw [hg w hw, hf v ⟨hvU, hv⟩]
    · intro x
      exact Fin.cases (fun i => hg _ (hTW x _ (hgW i))) (fun k i => hfT x k i)

end Space

/-- A Hermitian idempotent for each setting gives a pair of two-outcome measurements. -/
lemma isPM_of {I : Type*} [Fintype I] [DecidableEq I] (p : Fin 2 → Matrix I I ℂ)
    (hp : ∀ x, (p x).IsHermitian) (hpp : ∀ x, p x * p x = p x) :
    IsPM (fun x => ![p x, 1 - p x]) where
  isHermitian x := Fin.forall_fin_two.2 ⟨hp x, Matrix.isHermitian_one.sub (hp x)⟩
  mul_self x := Fin.forall_fin_two.2 ⟨hpp x, by simp [mul_sub, sub_mul, hpp x]⟩
  mul_of_ne x := by
    simp [Fin.forall_fin_two, mul_sub, sub_mul, hpp x]
  sum_eq x := by simp

end OpenQuantumProblem34.Jordan

namespace OpenQuantumProblem34

/-- **Jordan's lemma.** Two projective measurements with two outcomes on `ℂ^d` are, after an
isometry `V` into finitely many copies of `ℂ²`, block diagonal with a pair of qubit measurements in
each block. -/
theorem jordan {d : ℕ} (M : Fin 2 → Fin 2 → Matrix (Fin d) (Fin d) ℂ) (hM : IsPM M) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (V : Matrix (Fin 2 × K) (Fin d) ℂ)
      (Q : K → Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ k, IsPM (Q k)) ∧ Vᴴ * V = 1 ∧
      ∀ x a, V * M x a = Matrix.blockDiagonal (fun k => Q k x a) * V := by
  classical
  let T : Fin 2 → EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d) :=
    fun x => Matrix.toEuclideanLin (M x 0)
  have hT : ∀ x ξ, T x (T x ξ) = T x ξ := fun x ξ => by
    simp only [T, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hM.mul_self]
  have hS : ∀ x ξ η, ⟪T x ξ, η⟫_ℂ = ⟪ξ, T x η⟫_ℂ := fun x =>
    Matrix.isSymmetric_toEuclideanLin_iff.2 (hM.isHermitian x 0)
  obtain ⟨m, f, -, hf, hfT⟩ := Jordan.exists_blocks T hT hS _ ⊤ le_rfl
    (fun _ _ _ => Submodule.mem_top)
  let p : Fin m → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun k x => Matrix.of fun i j => ⟪f k i, T x (f k j)⟫_ℂ
  let V : Matrix (Fin 2 × Fin m) (Fin d) ℂ :=
    Matrix.of fun ik b => ⟪f ik.2 ik.1, EuclideanSpace.single b 1⟫_ℂ
  have hp : ∀ k x, (p k x).IsHermitian := fun k x => by
    ext i j
    simp only [p, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def,
      inner_conj_symm, hS]
  have hpp : ∀ k x, p k x * p k x = p k x := fun k x => by
    ext i j
    simp only [p, Matrix.mul_apply, Matrix.of_apply]
    conv_rhs => rw [← hT, ← hfT x k j]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hVM : ∀ x, V * M x 0 = Matrix.blockDiagonal (fun k => p k x) * V := fun x => by
    ext ⟨i, k⟩ b
    have h1 : (V * M x 0) (i, k) b = ⟪f k i, T x (EuclideanSpace.single b 1)⟫_ℂ := by
      simp [V, T, Matrix.mul_apply, PiLp.inner_apply, Matrix.toLpLin_apply, mul_comm]
    have h2 : (Matrix.blockDiagonal (fun k => p k x) * V) (i, k) b =
        ∑ j, ⟪f k i, T x (f k j)⟫_ℂ * ⟪f k j, EuclideanSpace.single b 1⟫_ℂ := by
      simp only [V, p, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply,
        Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [h1, h2, ← hS, ← hfT x k i, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_conj_symm, hS]
  have hV : Vᴴ * V = 1 := by
    ext a b
    have h := congrArg (fun ξ : EuclideanSpace ℂ (Fin d) => ξ a)
      (hf (EuclideanSpace.single b 1) Submodule.mem_top)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have e : ∀ k i, Vᴴ a (i, k) = f k i a := fun k i => by
      simp [V, EuclideanSpace.inner_single_right]
    simp only [e]
    simpa [V, Matrix.one_apply, Pi.single_apply, mul_comm] using h
  have hM1 : ∀ x, M x 1 = 1 - M x 0 := fun x => by
    have h := hM.sum_eq x
    rw [Fin.sum_univ_two] at h
    exact eq_sub_of_add_eq' h
  refine ⟨Fin m, inferInstance, inferInstance, V, fun k x => ![p k x, 1 - p k x],
    fun k => Jordan.isPM_of (p k) (hp k) (hpp k), hV, fun x => ?_⟩
  rw [Fin.forall_fin_two]
  refine ⟨hVM x, ?_⟩
  have h : Matrix.blockDiagonal (fun k => (![p k x, 1 - p k x] : Fin 2 → Matrix _ _ ℂ) 1) =
      1 - Matrix.blockDiagonal (fun k => p k x) := by
    rw [← Matrix.blockDiagonal_one, ← Matrix.blockDiagonal_sub]
    rfl
  rw [h, hM1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hVM]

end OpenQuantumProblem34

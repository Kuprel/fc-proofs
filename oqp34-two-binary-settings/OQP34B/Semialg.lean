/-
Copyright 2026 Brett Kuprel. Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import OQP34B.Defs
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
public import TauCeti.Geometry.RealAlgebraic.CAD.Existence

/-!
# The convex hull of the qubit tables is semialgebraic

The qubit tables are the image of a real algebraic set under a polynomial map, and by
Carathéodory's theorem their convex hull is the image of a semialgebraic set under a polynomial
map. The Tarski–Seidenberg theorem (Tau Ceti) finishes the proof.

The first part is a small toolkit: `IsPoly` and `IsCPoly` say that a real or complex function of
real parameters is a polynomial, and `IsSA` says that a condition on real parameters cuts out a
semialgebraic set.
-/

@[expose] public section

open scoped Matrix

namespace OpenQuantumProblem34

namespace Semialg

/-! ### Polynomial functions of real parameters -/

section Toolkit

variable {σ τ ι : Type*}

/-- A real function of real parameters that is given by a polynomial. -/
def IsPoly (g : (σ → ℝ) → ℝ) : Prop :=
  ∃ p : MvPolynomial σ ℝ, ∀ v, MvPolynomial.eval v p = g v

/-- A complex function of real parameters whose real and imaginary parts are polynomials. -/
def IsCPoly (g : (σ → ℝ) → ℂ) : Prop :=
  IsPoly (fun v => (g v).re) ∧ IsPoly (fun v => (g v).im)

theorem IsPoly.const (c : ℝ) : IsPoly (fun _ : σ → ℝ => c) :=
  ⟨MvPolynomial.C c, fun v => by simp⟩

theorem IsPoly.coord (i : σ) : IsPoly (fun v : σ → ℝ => v i) :=
  ⟨MvPolynomial.X i, fun v => by simp⟩

theorem IsPoly.add {f g : (σ → ℝ) → ℝ} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun v => f v + g v) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun v => by rw [map_add, hp, hq]⟩

theorem IsPoly.mul {f g : (σ → ℝ) → ℝ} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun v => f v * g v) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun v => by rw [map_mul, hp, hq]⟩

theorem IsPoly.neg {f : (σ → ℝ) → ℝ} (hf : IsPoly f) : IsPoly (fun v => -f v) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨-p, fun v => by rw [map_neg, hp]⟩

theorem IsPoly.sub {f g : (σ → ℝ) → ℝ} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun v => f v - g v) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p - q, fun v => by rw [map_sub, hp, hq]⟩

theorem IsPoly.pow {f : (σ → ℝ) → ℝ} (hf : IsPoly f) (k : ℕ) : IsPoly (fun v => f v ^ k) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p ^ k, fun v => by rw [map_pow, hp]⟩

theorem IsPoly.sum (s : Finset ι) {f : ι → (σ → ℝ) → ℝ} (hf : ∀ i, IsPoly (f i)) :
    IsPoly (fun v => ∑ i ∈ s, f i v) := by
  choose p hp using hf
  exact ⟨∑ i ∈ s, p i, fun v => by simp only [map_sum, hp]⟩

theorem IsPoly.prod (s : Finset ι) {f : ι → (σ → ℝ) → ℝ} (hf : ∀ i, IsPoly (f i)) :
    IsPoly (fun v => ∏ i ∈ s, f i v) := by
  choose p hp using hf
  exact ⟨∏ i ∈ s, p i, fun v => by simp only [map_prod, hp]⟩

theorem IsCPoly.const (c : ℂ) : IsCPoly (fun _ : σ → ℝ => c) :=
  ⟨.const _, .const _⟩

theorem IsCPoly.mk {f g : (σ → ℝ) → ℝ} (hf : IsPoly f) (hg : IsPoly g) :
    IsCPoly (fun v => (⟨f v, g v⟩ : ℂ)) :=
  ⟨hf, hg⟩

theorem IsCPoly.add {f g : (σ → ℝ) → ℂ} (hf : IsCPoly f) (hg : IsCPoly g) :
    IsCPoly (fun v => f v + g v) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem IsCPoly.neg {f : (σ → ℝ) → ℂ} (hf : IsCPoly f) : IsCPoly (fun v => -f v) :=
  ⟨hf.1.neg, hf.2.neg⟩

theorem IsCPoly.sub {f g : (σ → ℝ) → ℂ} (hf : IsCPoly f) (hg : IsCPoly g) :
    IsCPoly (fun v => f v - g v) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

theorem IsCPoly.mul {f g : (σ → ℝ) → ℂ} (hf : IsCPoly f) (hg : IsCPoly g) :
    IsCPoly (fun v => f v * g v) := by
  constructor
  · simpa only [Complex.mul_re] using (hf.1.mul hg.1).sub (hf.2.mul hg.2)
  · simpa only [Complex.mul_im] using (hf.1.mul hg.2).add (hf.2.mul hg.1)

theorem IsCPoly.star {f : (σ → ℝ) → ℂ} (hf : IsCPoly f) : IsCPoly (fun v => star (f v)) :=
  ⟨hf.1, hf.2.neg⟩

theorem IsCPoly.sum (s : Finset ι) {f : ι → (σ → ℝ) → ℂ} (hf : ∀ i, IsCPoly (f i)) :
    IsCPoly (fun v => ∑ i ∈ s, f i v) := by
  constructor
  · simpa only [Complex.re_sum] using IsPoly.sum s fun i => (hf i).1
  · simpa only [Complex.im_sum] using IsPoly.sum s fun i => (hf i).2

theorem IsCPoly.prod (s : Finset ι) {f : ι → (σ → ℝ) → ℂ} (hf : ∀ i, IsCPoly (f i)) :
    IsCPoly (fun v => ∏ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using IsCPoly.const 1
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (hf i).mul ih

theorem IsCPoly.norm_sq {f : (σ → ℝ) → ℂ} (hf : IsCPoly f) : IsPoly (fun v => ‖f v‖ ^ 2) := by
  simpa only [Complex.sq_norm, Complex.normSq_apply] using
    (hf.1.mul hf.1).add (hf.2.mul hf.2)

/-! ### Semialgebraic conditions on real parameters -/

/-- A condition on real parameters that cuts out a semialgebraic set. -/
def IsSA (P : (σ → ℝ) → Prop) : Prop := TauCeti.IsSemialgebraic {v | P v}

theorem IsSA.and {P Q : (σ → ℝ) → Prop} (hP : IsSA P) (hQ : IsSA Q) :
    IsSA (fun v => P v ∧ Q v) :=
  TauCeti.IsSemialgebraic.inter hP hQ

theorem IsSA.all [Finite ι] {P : ι → (σ → ℝ) → Prop} (hP : ∀ i, IsSA (P i)) :
    IsSA (fun v => ∀ i, P i v) := by
  have h := TauCeti.IsSemialgebraic.iInter hP
  rwa [← Set.ofPred_forall] at h

theorem IsPoly.eq {f g : (σ → ℝ) → ℝ} (hf : IsPoly f) (hg : IsPoly g) :
    IsSA (fun v => f v = g v) := by
  obtain ⟨p, hp⟩ := hf.sub hg
  have h := TauCeti.isSemialgebraic_eval_eq_zero p
  simp only [hp, sub_eq_zero] at h
  exact h

theorem IsPoly.nonneg {f : (σ → ℝ) → ℝ} (hf : IsPoly f) : IsSA (fun v => 0 ≤ f v) := by
  obtain ⟨p, hp⟩ := hf
  have h := TauCeti.isSemialgebraic_eval_nonneg p
  simp only [hp] at h
  exact h

theorem IsCPoly.eq {f g : (σ → ℝ) → ℂ} (hf : IsCPoly f) (hg : IsCPoly g) :
    IsSA (fun v => f v = g v) := by
  simpa only [Complex.ext_iff] using (hf.1.eq hg.1).and (hf.2.eq hg.2)

/-- An equation between matrices with polynomial entries is a semialgebraic condition. -/
theorem isSA_matrix_eq [Finite ι] [Finite τ] {A B : (σ → ℝ) → Matrix ι τ ℂ}
    (hA : ∀ p q, IsCPoly fun v => A v p q) (hB : ∀ p q, IsCPoly fun v => B v p q) :
    IsSA (fun v => A v = B v) := by
  simpa only [← Matrix.ext_iff] using
    IsSA.all fun p => IsSA.all fun q => (hA p q).eq (hB p q)

theorem isCPoly_matrix_mul [Fintype ι] {A B : (σ → ℝ) → Matrix ι ι ℂ}
    (hA : ∀ p q, IsCPoly fun v => A v p q) (hB : ∀ p q, IsCPoly fun v => B v p q) (p q : ι) :
    IsCPoly fun v => (A v * B v) p q := by
  simpa only [Matrix.mul_apply] using IsCPoly.sum _ fun r => (hA p r).mul (hB r q)

/-- The image of a semialgebraic set under a polynomial map is semialgebraic. -/
theorem IsSA.isSemialgebraic_image [Finite σ] [Finite τ] {P : (σ → ℝ) → Prop} (hP : IsSA P)
    {F : (σ → ℝ) → τ → ℝ} (hF : ∀ i, IsPoly fun v => F v i) :
    IsSemialgebraic (F '' {v | P v}) := by
  choose p hp using hF
  have h := TauCeti.IsSemialgebraic.image_eval hP p
  simp only [hp] at h
  exact TauCeti.isSemialgebraic_def.1 h

end Toolkit

/-! ### Carathéodory's theorem with a fixed number of points -/

/-- Every point of a convex hull is a convex combination of `finrank + 1` points of the set. -/
theorem exists_fin_of_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} {x : E} (hx : x ∈ convexHull ℝ s) :
    ∃ (w : Fin (Module.finrank ℝ E + 1) → ℝ) (y : Fin (Module.finrank ℝ E + 1) → E),
      (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, y j ∈ s) ∧ ∑ j, w j • y j = x := by
  obtain ⟨ι, _, z, w, hz, hind, hw, hw1, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hcard : Fintype.card ι ≤ Fintype.card (Fin (Module.finrank ℝ E + 1)) := by
    rw [Fintype.card_fin]
    exact hind.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hw1
  obtain ⟨i₀⟩ := hne
  have hout : ∀ j ∉ Set.range e, Function.extend e w 0 j = 0 := fun j hj =>
    Function.extend_apply' _ _ _ hj
  refine ⟨Function.extend e w 0, Function.extend e z fun _ => z i₀, fun j => ?_, ?_,
    fun j => ?_, ?_⟩
  · by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      rw [e.injective.extend_apply]
      exact (hw i).le
    · rw [hout j hj]
  · rw [← hw1]
    exact (Fintype.sum_of_injective e e.injective _ _ hout fun i =>
      (e.injective.extend_apply _ _ i).symm).symm
  · by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      rw [e.injective.extend_apply]
      exact hz ⟨i, rfl⟩
    · rw [Function.extend_apply' _ _ _ hj]
      exact hz ⟨i₀, rfl⟩
  · rw [← hx]
    refine (Fintype.sum_of_injective e e.injective _ _ (fun j hj => ?_) fun i => ?_).symm
    · rw [hout j hj, zero_smul]
    · rw [e.injective.extend_apply, e.injective.extend_apply]

/-! ### Real parameters of convex combinations of qubit strategies -/

section Parameters

variable {n : ℕ} {J : Type}

/-- The real parameters of a family of weighted qubit strategies indexed by `J`: the weights, and
the real and imaginary parts of the entries of the measurements and of the shared vectors. -/
abbrev Param (n : ℕ) (J : Type) : Type :=
  J ⊕ (J × (Fin n × Fin 2 × Fin 2 × Fin 2 × Fin 2) × Bool) ⊕ (J × (Fin n → Fin 2) × Bool)

/-- The measurements of strategy `j` with parameters `v`. -/
def parM (v : Param n J → ℝ) (j : J) (i : Fin n) (x a : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun p q => ⟨v (.inr (.inl (j, (i, x, a, p, q), false))),
    v (.inr (.inl (j, (i, x, a, p, q), true)))⟩

/-- The shared vector of strategy `j` with parameters `v`. -/
def parξ (v : Param n J → ℝ) (j : J) (p : Fin n → Fin 2) : ℂ :=
  ⟨v (.inr (.inr (j, p, false))), v (.inr (.inr (j, p, true)))⟩

/-- The parameters of given weights, measurements and shared vectors. -/
def encode (w : J → ℝ) (M : J → Fin n → Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (ξ : J → (Fin n → Fin 2) → ℂ) : Param n J → ℝ
  | .inl j => w j
  | .inr (.inl (j, (i, x, a, p, q), false)) => (M j i x a p q).re
  | .inr (.inl (j, (i, x, a, p, q), true)) => (M j i x a p q).im
  | .inr (.inr (j, p, false)) => (ξ j p).re
  | .inr (.inr (j, p, true)) => (ξ j p).im

theorem isCPoly_parM (j : J) (i : Fin n) (x a p q : Fin 2) :
    IsCPoly fun v : Param n J → ℝ => parM v j i x a p q :=
  .mk (.coord _) (.coord _)

theorem isCPoly_parξ (j : J) (p : Fin n → Fin 2) :
    IsCPoly fun v : Param n J → ℝ => parξ v j p :=
  .mk (.coord _) (.coord _)

theorem isPM_iff {I : Type*} [Fintype I] [DecidableEq I] (M : Fin 2 → Fin 2 → Matrix I I ℂ) :
    IsPM M ↔ (∀ x a, (M x a)ᴴ = M x a) ∧ (∀ x a, M x a * M x a = M x a) ∧
      (∀ x a, ∀ b : {b // a ≠ b}, M x a * M x b = 0) ∧ ∀ x, ∑ a, M x a = 1 :=
  ⟨fun h => ⟨h.1, h.2, fun x a b => h.3 x a b b.2, h.4⟩,
    fun h => ⟨h.1, h.2.1, fun x a b hb => h.2.2.1 x a ⟨b, hb⟩, h.2.2.2⟩⟩

/-- Being a projective measurement is a semialgebraic condition on polynomial matrices. -/
theorem isSA_isPM {σ I : Type*} [Fintype I] [DecidableEq I]
    {M : (σ → ℝ) → Fin 2 → Fin 2 → Matrix I I ℂ}
    (hM : ∀ x a p q, IsCPoly fun v => M v x a p q) : IsSA fun v => IsPM (M v) := by
  simp only [isPM_iff]
  refine .and (.all fun x => .all fun a => isSA_matrix_eq (fun p q => ?_) (hM x a)) <|
    .and (.all fun x => .all fun a =>
      isSA_matrix_eq (isCPoly_matrix_mul (hM x a) (hM x a)) (hM x a)) <|
    .and (.all fun x => .all fun a => .all fun b =>
      isSA_matrix_eq (isCPoly_matrix_mul (hM x a) (hM x b)) fun _ _ => .const _) <|
    .all fun x => isSA_matrix_eq (fun p q => ?_) fun _ _ => .const _
  · simpa only [Matrix.conjTranspose_apply] using (hM x a q p).star
  · simpa only [Matrix.sum_apply] using IsCPoly.sum _ fun a => hM x a p q

/-- The entries of the table of a strategy with polynomial entries are polynomials. -/
theorem isPoly_matTable {σ : Type*} {I : Fin n → Type*} [∀ i, Fintype (I i)]
    {M : (σ → ℝ) → ∀ i, Fin 2 → Fin 2 → Matrix (I i) (I i) ℂ} {ξ : (σ → ℝ) → (∀ i, I i) → ℂ}
    (hM : ∀ i x a p q, IsCPoly fun v => M v i x a p q) (hξ : ∀ p, IsCPoly fun v => ξ v p)
    (x a : Fin n → Fin 2) : IsPoly fun v => matTable (M v) (ξ v) x a := by
  have hprod : ∀ p q : ∀ i, I i, IsCPoly fun v => ∏ i, M v i (x i) (a i) (p i) (q i) :=
    fun p q => IsCPoly.prod _ fun i => hM i (x i) (a i) (p i) (q i)
  have h : IsCPoly fun v => ∑ p, ∑ q,
      star (ξ v p) * (∏ i, M v i (x i) (a i) (p i) (q i)) * ξ v q :=
    IsCPoly.sum _ fun p => IsCPoly.sum _ fun q => ((hξ p).star.mul (hprod p q)).mul (hξ q)
  exact h.1

variable [Fintype J]

/-- The parameters describe convex weights and qubit strategies. -/
def Valid (v : Param n J → ℝ) : Prop :=
  (∀ j, 0 ≤ v (.inl j)) ∧ ∑ j, v (.inl j) = 1 ∧
    ∀ j, (∀ i, IsPM (parM v j i)) ∧ ∑ p, ‖parξ v j p‖ ^ 2 = 1

/-- The convex combination of the tables of the strategies with parameters `v`. -/
def mixTable (v : Param n J → ℝ) (q : (Fin n → Fin 2) × (Fin n → Fin 2)) : ℝ :=
  ∑ j, v (.inl j) * matTable (parM v j) (parξ v j) q.1 q.2

theorem isSA_valid : IsSA (Valid (n := n) (J := J)) :=
  .and (.all fun _ => (IsPoly.coord _).nonneg) <|
    .and ((IsPoly.sum _ fun _ => .coord _).eq (.const 1)) <|
    .all fun j => .and (.all fun i => isSA_isPM (isCPoly_parM j i))
      ((IsPoly.sum _ fun p => (isCPoly_parξ j p).norm_sq).eq (.const 1))

theorem isPoly_mixTable (q : (Fin n → Fin 2) × (Fin n → Fin 2)) :
    IsPoly fun v : Param n J → ℝ => mixTable v q :=
  .sum _ fun j => (IsPoly.coord _).mul
    (isPoly_matTable (isCPoly_parM j) (isCPoly_parξ j) q.1 q.2)

end Parameters

/-- The convex hull of the qubit tables is the set of tables of all valid parameters. -/
theorem image_convexHull_qubitTables (n : ℕ) :
    (fun (p : BTable n) (q : (Fin n → Fin 2) × (Fin n → Fin 2)) => p q.1 q.2) ''
        convexHull ℝ (QubitTables n) =
      mixTable '' {v : Param n (Fin (Module.finrank ℝ (BTable n) + 1)) → ℝ | Valid v} := by
  ext t
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨w, y, hw, hw1, hy, rfl⟩ := exists_fin_of_mem_convexHull hp
    choose M ξ hM hξ hy using hy
    refine ⟨encode w M ξ, ⟨hw, hw1, fun j => ⟨hM j, hξ j⟩⟩, ?_⟩
    funext q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [hy j]; rfl
  · rintro ⟨v, ⟨hw, hw1, hv⟩, rfl⟩
    refine ⟨∑ j, v (.inl j) • matTable (parM v j) (parξ v j), ?_, ?_⟩
    · exact (convex_convexHull ℝ _).sum_mem (fun j _ => hw j) hw1 fun j _ =>
        subset_convexHull ℝ _ ⟨parM v j, parξ v j, (hv j).1, (hv j).2, rfl⟩
    · funext q
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rfl

end Semialg

/-- The convex hull of the set of qubit tables is semialgebraic. -/
theorem isSemialgebraicTables_convexHull_qubitTables (n : ℕ) :
    IsSemialgebraicTables (convexHull ℝ (QubitTables n)) := by
  have h := Semialg.isSA_valid.isSemialgebraic_image
    (Semialg.isPoly_mixTable (n := n) (J := Fin (Module.finrank ℝ (BTable n) + 1)))
  rw [← Semialg.image_convexHull_qubitTables] at h
  exact h

end OpenQuantumProblem34

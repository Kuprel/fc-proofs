module

public import Birch.Diagonal
public import Birch.Forms

/-!
# Birch's theorem on forms of odd degree

A homogeneous polynomial of degree `e` over the rational numbers is the diagonal of an `e`-linear
map. So the results on diagonal forms and on systems of multilinear maps give the theorem for
systems of polynomials, and clearing denominators gives it for one polynomial over the integers.

*Reference:* [Bi57] B. J. Birch, *Homogeneous forms of odd degree in a large number of variables*,
Mathematika 4 (1957), 102–105.
-/

@[expose] public section

open Module

namespace Green98

/--
`HasNontrivialZero d n` says that every homogeneous polynomial $F \in \mathbb{Z}[x_1, \dots, x_n]$
of degree `d` has a zero $x \in \mathbb{Z}^n \setminus \{0\}$. The zero polynomial counts as
homogeneous of every degree; it has nonzero zeros as soon as $n \ge 1$. For $n = 0$ there is no
nonzero $x$, so `HasNontrivialZero d 0` is false.
-/
def HasNontrivialZero (d n : ℕ) : Prop :=
  ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous d →
    ∃ x : Fin n → ℤ, x ≠ 0 ∧ MvPolynomial.eval x F = 0

/-- A monomial of degree `e` in rational variables is the diagonal of an `e`-linear map. -/
private theorem exists_multilinear_monomial {n e : ℕ} (α : Fin n →₀ ℕ) (hα : α.degree = e) :
    ∃ T : (Fin e → (Fin n → ℚ)) →ₘₗ[ℚ] ℚ, ∀ x : Fin n → ℚ,
      T (fun _ => x) = α.prod fun i j => x i ^ j := by
  have hl : (Finsupp.toMultiset α).toList.length = e := by
    rw [Multiset.length_toList, Finsupp.card_toMultiset, ← hα]
    rfl
  refine ⟨(MultilinearMap.mkPiAlgebra ℚ (Fin e) ℚ).compLinearMap fun j =>
    LinearMap.proj ((Finsupp.toMultiset α).toList.get (j.cast hl.symm)), fun x => ?_⟩
  subst hl
  simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    LinearMap.proj_apply, Fin.cast_eq_self, List.get_eq_getElem]
  rw [Fin.prod_univ_fun_getElem _ x, ← Multiset.prod_coe, ← Multiset.map_coe,
    Multiset.coe_toList, Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (by simp) (by simp [pow_add])]

/-- A homogeneous polynomial of degree `e` over the rational numbers is the diagonal of an
`e`-linear map. -/
private theorem exists_multilinear {n e : ℕ} (F : MvPolynomial (Fin n) ℚ)
    (hF : F.IsHomogeneous e) :
    ∃ T : (Fin e → (Fin n → ℚ)) →ₘₗ[ℚ] ℚ, ∀ x : Fin n → ℚ,
      T (fun _ => x) = MvPolynomial.eval x F := by
  choose T hT using fun α : F.support =>
    exists_multilinear_monomial (e := e) (α : Fin n →₀ ℕ)
      (by
        by_contra h
        exact MvPolynomial.mem_support_iff.mp α.2 (hF.coeff_eq_zero h))
  refine ⟨∑ α : F.support, F.coeff (α : Fin n →₀ ℕ) • T α, fun x => ?_⟩
  rw [MvPolynomial.eval_eq, sum_apply,
    ← Finset.sum_coe_sort F.support fun α => F.coeff α * ∏ i ∈ α.support, x i ^ α i]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [smul_apply, hT, smul_eq_mul]
  rfl

/-- **Birch's theorem** for systems over the rational numbers: `r` forms of odd degrees at most `d`
in sufficiently many variables vanish on a common rational subspace of dimension `m`. The number of
variables that suffices depends only on `d`, `r` and `m`. -/
theorem exists_common_zero_subspace (d r m : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (k : Fin r → ℕ) (F : Fin r → MvPolynomial (Fin n) ℚ),
      (∀ i, Odd (k i) ∧ k i ≤ d ∧ (F i).IsHomogeneous (k i)) →
        ∃ W : Submodule ℚ (Fin n → ℚ), finrank ℚ W = m ∧
          ∀ i, ∀ w ∈ W, MvPolynomial.eval w (F i) = 0 := by
  obtain ⟨N, hN⟩ := Birch.exists_common_subspace_of_diagonal Birch.exists_diagonal_zero d r m
  refine ⟨N, fun n hn k F hF => ?_⟩
  choose T hT using fun i => exists_multilinear (F i) (hF i).2.2
  obtain ⟨W, hW, h⟩ := hN (Fin n → ℚ) (by simpa using hn) k T fun i => ⟨(hF i).1, (hF i).2.1⟩
  exact ⟨W, hW, fun i w hw => by rw [← hT, h i w hw]⟩

/-- For every odd `d` there is `s` such that every diagonal form of degree `d` with integer
coefficients in `s` variables has a nontrivial integer zero. -/
theorem exists_diagonal_zero (d : ℕ) (hd : Odd d) :
    ∃ s : ℕ, ∀ a : Fin s → ℤ, ∃ t : Fin s → ℤ, t ≠ 0 ∧ ∑ i, a i * t i ^ d = 0 :=
  Birch.exists_diagonal_zero d hd

/--
**Birch's theorem** [Bi57] for one form over the integers. For every odd $d$ there is $\nu$ such
that every homogeneous integral form of degree $d$ in more than $\nu$ variables has a nontrivial
integer zero.
-/
theorem green_98.variants.birch :
    ∀ d : ℕ, Odd d → ∃ ν : ℕ, ∀ n : ℕ, ν < n → HasNontrivialZero d n := by
  intro d hd
  obtain ⟨N, hN⟩ := exists_common_zero_subspace d 1 1
  refine ⟨N, fun n hn F hF => ?_⟩
  obtain ⟨W, hW, h⟩ := hN n hn.le (fun _ => d)
    (fun _ => MvPolynomial.map (Int.castRingHom ℚ) F) fun _ => ⟨hd, le_rfl, hF.map _⟩
  have hbot : W ≠ ⊥ := by
    rintro rfl
    simp at hW
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨b, hb⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) (S := ℚ) w
  choose x hx using hb
  have hb0 : ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
  have hxw : (fun i => ((x i : ℤ) : ℚ)) = ((b : ℤ) : ℚ) • w := by
    funext i
    simpa using hx i
  refine ⟨x, ?_, ?_⟩
  · rintro rfl
    refine hw0 ((smul_eq_zero.mp (hxw.symm.trans ?_)).resolve_left hb0)
    funext i
    simp
  · have h0 := h 0 _ (W.smul_mem ((b : ℤ) : ℚ) hw)
    rw [← hxw, MvPolynomial.eval_map] at h0
    have h1 := MvPolynomial.eval₂_comp_left (Int.castRingHom ℚ) (RingHom.id ℤ) x F
    have h2 : ((MvPolynomial.eval x F : ℤ) : ℚ) = 0 := h1.trans h0
    exact_mod_cast h2

end Green98

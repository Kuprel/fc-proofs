module

public import Birch.Splitting

/-!
# Birch's induction

Forms of degree `d` on a rational vector space `V` are represented by `d`-linear maps, evaluated on
the diagonal. If diagonal forms of odd degree in many variables have nontrivial zeros, then every
system of forms of odd degrees on a space of large dimension vanishes on a subspace of given
dimension.
-/

@[expose] public section

open Module

namespace Birch

/-- Diagonal forms with rational coefficients have nontrivial integer zeros as soon as those with
integer coefficients do. -/
theorem exists_rat_diagonal_zero {s d : ℕ}
    (hs : ∀ a : Fin s → ℤ, ∃ t : Fin s → ℤ, t ≠ 0 ∧ ∑ i, a i * t i ^ d = 0) (a : Fin s → ℚ) :
    ∃ t : Fin s → ℤ, t ≠ 0 ∧ ∑ i, a i * (t i : ℚ) ^ d = 0 := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) a
  choose c hc using hb
  obtain ⟨t, ht, h⟩ := hs c
  refine ⟨t, ht, ?_⟩
  have hb0 : ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
  refine (mul_eq_zero.1 (?_ : ((b : ℤ) : ℚ) * _ = 0)).resolve_left hb0
  have hc' : ∀ i, (c i : ℚ) = (b : ℤ) * a i := fun i => by simpa using hc i
  have h' : ((∑ i, c i * t i ^ d : ℤ) : ℚ) = 0 := by exact_mod_cast h
  push_cast at h'
  rw [← h', Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hc']; ring

/-- If diagonal forms of odd degree in many variables have nontrivial zeros, then every form of
odd degree `d` on a space of large dimension vanishes on a subspace of given dimension. -/
theorem smallForms_of_diagonal
    (hdiag : ∀ d : ℕ, Odd d → ∃ s : ℕ, ∀ a : Fin s → ℤ, ∃ t : Fin s → ℤ, t ≠ 0 ∧
      ∑ i, a i * t i ^ d = 0) (d : ℕ) (hd : Odd d) : SmallForms d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro m
  obtain ⟨s, hs⟩ := hdiag d hd
  obtain ⟨N, hN⟩ := exists_diagonal hd ih (m * s)
  refine ⟨N, fun V _ _ _ hV T => ?_⟩
  obtain ⟨x, hx, hT⟩ := hN V hV T
  choose t ht h0 using fun b : Fin m =>
    exists_rat_diagonal_zero hs fun i => T fun _ => x (finProdFinEquiv (b, i))
  let c : (Fin m → ℚ) → Fin (m * s) → ℚ := fun u j =>
    u (finProdFinEquiv.symm j).1 * t (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  let f : (Fin m → ℚ) →ₗ[ℚ] V :=
    { toFun := fun u => ∑ j, c u j • x j
      map_add' := fun u v => by simp [c, add_mul, add_smul, Finset.sum_add_distrib]
      map_smul' := fun q u => by simp [c, mul_assoc, mul_smul, Finset.smul_sum] }
  refine ⟨f, (injective_iff_map_eq_zero f).2 fun u hu => ?_, fun u => ?_⟩
  · have hc := hx _ hu
    ext b
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (ht b)
    have h1 : u b * t b i = 0 := by
      have h2 := congrFun hc (finProdFinEquiv (b, i))
      simpa only [c, Equiv.symm_apply_apply, Pi.zero_apply] using h2
    exact (mul_eq_zero.1 h1).resolve_right (by exact_mod_cast hi)
  · refine (hT (c u)).trans ?_
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun b _ => ?_
    have h1 : u b ^ d * ∑ i, T (fun _ => x (finProdFinEquiv (b, i))) * (t b i : ℚ) ^ d = 0 := by
      rw [h0 b, mul_zero]
    rw [← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c, Equiv.symm_apply_apply]
    ring

/-- For all `d`, `r` and `m` there is `N` such that any `r` forms of odd degrees at most `d` on a
rational vector space of dimension at least `N` vanish on a common subspace of dimension `m`. The
hypothesis says that diagonal forms of odd degree in many variables have nontrivial zeros. -/
theorem exists_common_subspace_of_diagonal
    (hdiag : ∀ d : ℕ, Odd d → ∃ s : ℕ, ∀ a : Fin s → ℤ, ∃ t : Fin s → ℤ, t ≠ 0 ∧
      ∑ i, a i * t i ^ d = 0)
    (d r m : ℕ) :
    ∃ N : ℕ, ∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
      N ≤ finrank ℚ V → ∀ (k : Fin r → ℕ) (T : (i : Fin r) → (Fin (k i) → V) →ₘₗ[ℚ] ℚ),
        (∀ i, Odd (k i) ∧ k i ≤ d) →
          ∃ W : Submodule ℚ V, finrank ℚ W = m ∧ ∀ i, ∀ w ∈ W, T i (fun _ => w) = 0 := by
  classical
  obtain ⟨N, hN⟩ := exists_common_of_finite
    (fun p : Fin r × {j : Fin (d + 1) // Odd (j : ℕ)} => (p.2.1 : ℕ))
    (fun p => smallForms_of_diagonal hdiag _ p.2.2) (fun _ => ℚ) m
  refine ⟨N, fun V _ _ _ hV k T hk => ?_⟩
  obtain ⟨f, hf, h0⟩ := hN V hV fun p =>
    if h : k p.1 = p.2.1 then (T p.1).domDomCongr (finCongr h) else 0
  refine ⟨LinearMap.range f, by simp [LinearMap.finrank_range_of_inj hf], ?_⟩
  rintro i _ ⟨w, rfl⟩
  have h1 := h0 (i, ⟨⟨k i, Nat.lt_succ_of_le (hk i).2⟩, (hk i).1⟩) w
  simpa using h1

end Birch

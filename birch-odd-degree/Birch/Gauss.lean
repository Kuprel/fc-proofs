module

public import Birch.Defs

/-!
# Zeros of diagonal forms modulo a prime

For a prime `p` that divides no coefficient, the number of zeros of `∑ i, a i * t i ^ d` modulo `p`
differs from `p ^ (s-1)` by at most `(d √p) ^ s`. The proof uses the exponential sums
`∑ x, ψ (b x ^ d)` over the field with `p` elements.
-/

@[expose] public section

open Finset

namespace Birch

variable {p : ℕ} [Fact p.Prime]

/-- The exponential sum `∑ x, ψ (b x ^ d)` over `ZMod p`, for the standard additive character. -/
noncomputable def gauss (d : ℕ) (b : ZMod p) : ℂ := ∑ x : ZMod p, ZMod.stdAddChar (b * x ^ d)

/-- An element has at most `d` roots of order `d`. -/
theorem card_pow_eq_le {d : ℕ} (hd : 1 ≤ d) (c : ZMod p) : #{x : ZMod p | x ^ d = c} ≤ d := by
  classical
  have h : ({x : ZMod p | x ^ d = c} : Finset (ZMod p)) = Polynomial.nthRootsFinset d c := by
    ext x
    simp [Polynomial.mem_nthRootsFinset (show 0 < d from hd)]
  rw [h, Polynomial.nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots d c)

/-- The mean square of the sums `gauss d b` counts the solutions of `x ^ d = y ^ d`. -/
theorem sum_normSq_gauss (d : ℕ) :
    ∑ b : ZMod p, ‖gauss d b‖ ^ 2 =
      (p : ℝ) * ∑ y : ZMod p, (#{x : ZMod p | x ^ d = y ^ d} : ℝ) := by
  have key : ((∑ b : ZMod p, ‖gauss d b‖ ^ 2 : ℝ) : ℂ) =
      (((p : ℝ) * ∑ y : ZMod p, (#{x : ZMod p | x ^ d = y ^ d} : ℝ) : ℝ) : ℂ) := by
    push_cast
    have h1 : ∀ b : ZMod p, ((‖gauss d b‖ : ℂ)) ^ 2 =
        ∑ y : ZMod p, ∑ x : ZMod p, ZMod.stdAddChar (b * (x ^ d - y ^ d)) := by
      intro b
      rw [← Complex.mul_conj', gauss, map_sum, Finset.sum_mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card, sub_eq_zero]
    simp_rw [Nat.cast_ite, Nat.cast_zero]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact_mod_cast key

theorem gauss_zero (d : ℕ) : gauss d (0 : ZMod p) = p := by
  simp [gauss, ZMod.card]

/-- Multiplying `b` by the `d`-th power of a unit does not change the sum. -/
theorem gauss_mul_pow (d : ℕ) (b : ZMod p) {u : ZMod p} (hu : u ≠ 0) :
    gauss d (b * u ^ d) = gauss d b := by
  unfold gauss
  refine Fintype.sum_equiv (Equiv.mulLeft₀ u hu) _ _ fun x => ?_
  change ZMod.stdAddChar (b * u ^ d * x ^ d) = ZMod.stdAddChar (b * (u * x) ^ d)
  congr 1
  ring

/-- For `b ≠ 0` and `d ≤ p` the sum is at most `d √p` in absolute value. -/
theorem normSq_gauss_le {d : ℕ} (hd : 1 ≤ d) (hdp : d ≤ p) {b : ZMod p} (hb : b ≠ 0) :
    ‖gauss d b‖ ^ 2 ≤ (d : ℝ) ^ 2 * p := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hdp' : (d : ℝ) ≤ p := by exact_mod_cast hdp
  have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  -- the mean square
  have hsum : ∑ y : ZMod p, (#{x : ZMod p | x ^ d = y ^ d} : ℝ) ≤ p * d := by
    calc ∑ y : ZMod p, (#{x : ZMod p | x ^ d = y ^ d} : ℝ) ≤ ∑ _y : ZMod p, (d : ℝ) :=
          Finset.sum_le_sum fun y _ => by exact_mod_cast card_pow_eq_le hd _
      _ = p * d := by simp [ZMod.card]
  have h2 : ∑ c ∈ univ.erase (0 : ZMod p), ‖gauss d c‖ ^ 2 ≤ (p : ℝ) ^ 2 * (d - 1) := by
    have h3 := Finset.add_sum_erase univ (fun c : ZMod p => ‖gauss d c‖ ^ 2) (mem_univ 0)
    have h4 := sum_normSq_gauss (p := p) d
    simp only [gauss_zero, Complex.norm_natCast] at h3
    have := mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ p)
    nlinarith
  -- the average over the classes `b u ^ d`
  have h5 : ((p : ℝ) - 1) * ‖gauss d b‖ ^ 2 ≤
      d * ∑ c ∈ univ.erase (0 : ZMod p), ‖gauss d c‖ ^ 2 := by
    have h6 : ((p : ℝ) - 1) * ‖gauss d b‖ ^ 2 =
        ∑ u ∈ univ.erase (0 : ZMod p), ‖gauss d (b * u ^ d)‖ ^ 2 := by
      rw [Finset.sum_congr rfl fun u hu => by rw [gauss_mul_pow d b (Finset.ne_of_mem_erase hu)],
        Finset.sum_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card,
        nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    rw [h6, ← Finset.sum_fiberwise_of_maps_to (s := univ.erase (0 : ZMod p))
      (t := univ.erase (0 : ZMod p)) (g := fun u => b * u ^ d), Finset.mul_sum]
    · refine Finset.sum_le_sum fun c _ => ?_
      rw [Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.1 hu).2], Finset.sum_const,
        nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : #{u ∈ univ.erase (0 : ZMod p) | b * u ^ d = c} ≤ #{x : ZMod p | x ^ d = b⁻¹ * c} := by
        refine Finset.card_le_card fun u hu => ?_
        have h7 := (Finset.mem_filter.1 hu).2
        simp only [mem_filter, mem_univ, true_and]
        rw [← h7, inv_mul_cancel_left₀ hb]
      exact_mod_cast this.trans (card_pow_eq_le hd _)
    · intro u hu
      simp only [mem_erase, mem_univ, and_true] at hu ⊢
      exact mul_ne_zero hb (pow_ne_zero _ hu)
  have h8 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ d)
  have h9 : ((p : ℝ) - 1) * ‖gauss d b‖ ^ 2 ≤ (p - 1) * (d ^ 2 * p) := by
    refine (h5.trans h8).trans ?_
    have : 0 ≤ (d : ℝ) * p * (p - d) := by
      have : (0 : ℝ) ≤ p - d := by linarith
      positivity
    nlinarith
  exact le_of_mul_le_mul_left h9 (by linarith)

/-- An additive character turns a sum into a product. -/
theorem addChar_sum {G ι : Type*} [AddCommMonoid G] (ψ : AddChar G ℂ) (F : Finset ι) (f : ι → G) :
    ψ (∑ i ∈ F, f i) = ∏ i ∈ F, ψ (f i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert i F hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]

/-- The number of zeros modulo `p` as a sum of products of exponential sums. -/
theorem mul_localCount_eq {s : ℕ} (a : Fin s → ℤ) (d : ℕ) :
    (p : ℂ) * localCount a d p = ∑ c : ZMod p, ∏ i, gauss d (c * (a i : ZMod p)) := by
  classical
  have h1 : ∀ c : ZMod p, ∏ i, gauss d (c * (a i : ZMod p)) =
      ∑ r : Fin s → ZMod p, ZMod.stdAddChar (c * ∑ i, (a i : ZMod p) * r i ^ d) := by
    intro c
    simp only [gauss]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, addChar_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [mul_assoc]
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  rw [localCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [Nat.cast_ite, Nat.cast_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The number of zeros modulo `p` is at least `p ^ (s-1) - (p-1)/p * (d √p) ^ s`. -/
theorem le_mul_localCount {s d : ℕ} (hd : 1 ≤ d) (hdp : d ≤ p) (a : Fin s → ℤ)
    (hpa : ∀ i, ¬ (p : ℤ) ∣ a i) :
    (p : ℝ) ^ s - (p - 1) * (d * √p) ^ s ≤ p * localCount a d p := by
  classical
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have h1 := mul_localCount_eq (p := p) a d
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))] at h1
  simp only [zero_mul, gauss_zero, prod_const, card_univ, Fintype.card_fin] at h1
  have h2 : ‖∑ c ∈ univ.erase (0 : ZMod p), ∏ i, gauss d (c * (a i : ZMod p))‖ ≤
      (p - 1) * (d * √p) ^ s := by
    calc _ ≤ ∑ c ∈ univ.erase (0 : ZMod p), (d * √p) ^ s := by
          refine norm_sum_le_of_le _ fun c hc => ?_
          rw [norm_prod]
          calc _ ≤ ∏ _i : Fin s, (d * √p) := by
                refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
                refine le_of_sq_le_sq ?_ (by positivity)
                rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
                refine normSq_gauss_le hd hdp (mul_ne_zero (Finset.ne_of_mem_erase hc) ?_)
                rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
                exact hpa i
            _ = _ := by simp
      _ = _ := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card,
            nsmul_eq_mul, Nat.cast_sub hp1, Nat.cast_one]
  have h3 : (∑ c ∈ univ.erase (0 : ZMod p), ∏ i, gauss d (c * (a i : ZMod p))) =
      (((p : ℝ) * localCount a d p - (p : ℝ) ^ s : ℝ) : ℂ) := by
    push_cast
    rw [h1]
    ring
  rw [h3, Complex.norm_real, Real.norm_eq_abs] at h2
  linarith [(abs_le.1 h2).1]

/-- For `s ≥ 8` and `p > d ^ s` there are at least `(1 - 1/p²) p ^ (s-1)` nonzero zeros modulo
`p`. -/
theorem le_mul_localCount_sub_one {s d : ℕ} (hd : 1 ≤ d) (hs : 8 ≤ s) (hp : d ^ s + 1 ≤ p)
    (a : Fin s → ℤ) (hpa : ∀ i, ¬ (p : ℤ) ∣ a i) :
    (1 - 1 / (p : ℝ) ^ 2) * (p : ℝ) ^ s ≤ p * (localCount a d p - 1) := by
  have hdp : d ≤ p := (Nat.le_self_pow (n := s) (by omega) d).trans (by omega)
  have h1 := le_mul_localCount hd hdp a hpa
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hp' : (d : ℝ) ^ s ≤ p - 1 := by
    have : (d : ℝ) ^ s + 1 ≤ p := by exact_mod_cast hp
    linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  set q : ℝ := √p with hq
  have hq2 : (p : ℝ) = q ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg p)).symm
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 hp1
  have h2 : ((p : ℝ) - 1) * (d * q) ^ (8 + k) ≤ (p - 1) ^ 2 * q ^ (8 + k) := by
    rw [mul_pow, pow_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp' (by positivity)) (by linarith)
  have h3 : ((p : ℝ) - 1) ^ 2 * q ^ (8 + k) + p ≤ q ^ (12 + k) := by
    rw [hq2]
    have h4 : (1 : ℝ) ≤ q ^ (8 + k) := one_le_pow₀ hq1
    have h5 : (1 : ℝ) ≤ q ^ 2 := one_le_pow₀ hq1
    have h6 : q ^ (12 + k) = (q ^ 2) ^ 2 * q ^ (8 + k) := by ring
    rw [h6]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ q ^ 2) (by linarith : 0 ≤ q ^ (8 + k) - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ q ^ 2 - 1) (by linarith : 0 ≤ q ^ (8 + k))]
  have h7 : q ^ (12 + k) ≤ (p : ℝ) ^ (6 + k) := by
    rw [hq2, ← pow_mul]
    exact pow_le_pow_right₀ hq1 (by omega)
  have h8 : (1 - 1 / (p : ℝ) ^ 2) * (p : ℝ) ^ (8 + k) = (p : ℝ) ^ (8 + k) - (p : ℝ) ^ (6 + k) := by
    have : (p : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  rw [h8]
  linarith

end Birch

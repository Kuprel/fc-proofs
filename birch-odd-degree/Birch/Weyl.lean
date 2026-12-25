module

public import Birch.Defs
public import Birch.Recur

/-!
# A quantitative form of Weyl's inequality

If an exponential sum over a polynomial of degree at most `d` is large, then a bounded multiple of
the coefficient of degree `d` is very close to an integer.
-/

@[expose] public section

open Finset

namespace Birch

/-! ### Values of `e` and the geometric sum -/

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  rw [e, e, e, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma e_eq (x : ℝ) : e x = Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I) := by
  rw [e]; push_cast; rfl

private lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e_eq, Complex.norm_exp_ofReal_mul_I]

private lemma e_int (m : ℤ) : e m = 1 := by
  rw [e, ← Complex.exp_int_mul_two_pi_mul_I m]; congr 1; push_cast; ring

private lemma e_mul_conj (x y : ℝ) : e x * (starRingEnd ℂ) (e y) = e (x - y) := by
  have h : (starRingEnd ℂ) (e y) = e (-y) := by
    rw [e_eq, e_eq, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1; push_cast; ring
  rw [h, ← e_add, sub_eq_add_neg]

private lemma e_mul_nat (x : ℝ) (t : ℕ) : e (x * t) = e x ^ t := by
  rw [e, e, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring

/-- `|e(x) - 1| ≥ 4 |x - m|` where `m` is the integer nearest to `x`. -/
private lemma four_mul_le_norm_e_sub_one (x : ℝ) : 4 * |x - round x| ≤ ‖e x - 1‖ := by
  set y := x - round x with hy
  have h1 : e x = e y := by
    have h := e_add y (round x)
    rwa [e_int, mul_one, hy, sub_add_cancel] at h
  have h2 : |y| ≤ 1 / 2 := abs_sub_round x
  have hpi := Real.pi_pos
  have h3 : |Real.pi * y| = Real.pi * |y| := by rw [abs_mul, abs_of_pos hpi]
  have h4 := Real.mul_abs_le_abs_sin (x := Real.pi * y) (by rw [h3]; nlinarith)
  rw [h1, e_eq, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * y / 2 = Real.pi * y by ring, Real.norm_eq_abs, abs_mul, abs_two]
  rw [h3] at h4
  have h5 : 2 / Real.pi * (Real.pi * |y|) = 2 * |y| := by field_simp
  linarith

/-- The geometric sum `∑_{t < L} e(a t + b)` times the distance of `a` to the integers is at
most `1 / 2`. -/
private lemma norm_geom_le (a b : ℝ) (L : ℕ) :
    ‖∑ t ∈ range L, e (a * t + b)‖ * |a - round a| ≤ 1 / 2 := by
  have h1 : (e a - 1) * ∑ t ∈ range L, e (a * t + b) = (e a ^ L - 1) * e b := by
    rw [← mul_geom_sum, mul_assoc, sum_mul]
    congr 1
    exact sum_congr rfl fun t _ => by rw [e_add, e_mul_nat]
  have h2 : ‖e a - 1‖ * ‖∑ t ∈ range L, e (a * t + b)‖ ≤ 2 := by
    rw [← norm_mul, h1, norm_mul, norm_e, mul_one]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_e, one_pow, norm_one]; norm_num
  have h3 := mul_le_mul_of_nonneg_right (four_mul_le_norm_e_sub_one a)
    (norm_nonneg (∑ t ∈ range L, e (a * t + b)))
  linarith

/-! ### Differencing -/

/-- The square of the absolute value of a sum, ordered by the differences of the indices. -/
private lemma norm_sum_sq (z : ℕ → ℂ) (L : ℕ) :
    ‖∑ t ∈ range L, z t‖ ^ 2 = ∑ t ∈ range L, ‖z t‖ ^ 2 +
      2 * (∑ h ∈ range L, ∑ t ∈ range (L - (h + 1)),
        z (t + (h + 1)) * (starRingEnd ℂ) (z t)).re := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h1 : ∑ h ∈ range (L + 1), ∑ t ∈ range (L + 1 - (h + 1)),
          z (t + (h + 1)) * (starRingEnd ℂ) (z t) =
        ∑ h ∈ range L, ∑ t ∈ range (L - (h + 1)), z (t + (h + 1)) * (starRingEnd ℂ) (z t) +
          z L * (starRingEnd ℂ) (∑ t ∈ range L, z t) := by
      rw [sum_range_succ, Nat.sub_self, range_zero, sum_empty, add_zero,
        ← sum_range_reflect z L, map_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun h hh => ?_
      have hh' := mem_range.1 hh
      rw [show L + 1 - (h + 1) = (L - (h + 1)) + 1 by omega, sum_range_succ,
        show L - (h + 1) + (h + 1) = L by omega, show L - 1 - h = L - (h + 1) by omega]
    rw [h1, sum_range_succ_comm, sum_range_succ, Complex.add_re, Complex.sq_norm,
      Complex.normSq_add, ← Complex.sq_norm, ← Complex.sq_norm, ih]
    ring

/-- The exponential sum over the difference polynomial `g(X + h) - g(X)`. -/
private noncomputable def T (g : Polynomial ℝ) (L h : ℕ) : ℝ :=
  ‖∑ t ∈ range (L - h), e ((Polynomial.taylor (h : ℝ) g - g).eval (t : ℝ))‖

private lemma T_nonneg (g : Polynomial ℝ) (L h : ℕ) : 0 ≤ T g L h := norm_nonneg _

private lemma T_le (g : Polynomial ℝ) {N L : ℕ} (hL : L ≤ N) (h : ℕ) : T g L h ≤ N := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_e, sum_const, card_range, nsmul_eq_mul, mul_one]
  exact_mod_cast (Nat.sub_le L h).trans hL

/-- Weyl differencing. -/
private lemma norm_sq_le (g : Polynomial ℝ) {N L : ℕ} (hL : L ≤ N) :
    ‖∑ t ∈ range L, e (g.eval (t : ℝ))‖ ^ 2 ≤ N + 2 * ∑ h ∈ Icc 1 N, T g L h := by
  rw [norm_sum_sq]
  have h1 : ∑ t ∈ range L, ‖e (g.eval (t : ℝ))‖ ^ 2 ≤ (N : ℝ) := by
    simp only [norm_e, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    exact_mod_cast hL
  have h2 : ∑ h ∈ range L, T g L (h + 1) ≤ ∑ h ∈ Icc 1 N, T g L h := by
    refine (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hL)
      fun _ _ _ => T_nonneg _ _ _).trans (le_of_eq ?_)
    rw [range_eq_Ico, sum_Ico_add' (fun h => T g L h) 0 N 1]
    rfl
  have h3 : (∑ h ∈ range L, ∑ t ∈ range (L - (h + 1)), e (g.eval ((t + (h + 1) : ℕ) : ℝ)) *
      (starRingEnd ℂ) (e (g.eval (t : ℝ)))).re ≤ ∑ h ∈ range L, T g L (h + 1) := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_))
    refine le_of_eq ?_
    rw [T]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [e_mul_conj, Polynomial.eval_sub, Polynomial.taylor_eval]
    push_cast
    rfl
  linarith

/-- If the exponential sum is large, then many of the sums over difference polynomials are
large. -/
private lemma many_large (g : Polynomial ℝ) {N L : ℕ} (hN : 1 ≤ N) (hL : L ≤ N) {δ : ℝ}
    (hδ : 0 < δ) (h4 : 4 ≤ δ ^ 2 * N) (hS : δ * N ≤ ‖∑ t ∈ range L, e (g.eval (t : ℝ))‖) :
    δ ^ 2 / 4 * N ≤ #{h ∈ Icc 1 N | δ ^ 2 / 8 * N ≤ T g L h} := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (δ * N) ^ 2 ≤ N + 2 * ∑ h ∈ Icc 1 N, T g L h :=
    (pow_le_pow_left₀ (by positivity) hS 2).trans (norm_sq_le g hL)
  have h2 : ∑ h ∈ Icc 1 N, T g L h ≤
      #{h ∈ Icc 1 N | δ ^ 2 / 8 * N ≤ T g L h} * N + N * (δ ^ 2 / 8 * N) := by
    rw [← sum_filter_add_sum_filter_not (Icc 1 N) (fun h => δ ^ 2 / 8 * (N : ℝ) ≤ T g L h)]
    refine add_le_add ?_ ?_
    · refine (sum_le_card_nsmul _ _ (N : ℝ) fun h _ => T_le g hL h).trans ?_
      rw [nsmul_eq_mul]
    · refine (sum_le_card_nsmul _ _ (δ ^ 2 / 8 * N : ℝ) fun h hh =>
        (not_le.1 (mem_filter.1 hh).2).le).trans ?_
      rw [nsmul_eq_mul]
      gcongr
      refine (card_filter_le _ _).trans ?_
      simp
  have h3 : 4 * (N : ℝ) ≤ δ ^ 2 * N * N := by gcongr
  refine le_of_mul_le_mul_right ?_ hN'
  nlinarith

/-- The coefficient of degree `n` of `g(X + c) - g(X)` for `g` of degree at most `n + 1`. -/
private lemma coeff_diff (g : Polynomial ℝ) {n : ℕ} (hg : g.natDegree ≤ n + 1) (c : ℝ) :
    (Polynomial.taylor c g - g).coeff n = (n + 1) * c * g.coeff (n + 1) := by
  have h1 : (Polynomial.hasseDeriv n g).natDegree < 2 := by
    have := Polynomial.natDegree_hasseDeriv_le g n
    omega
  rw [Polynomial.coeff_sub, Polynomial.taylor_coeff, Polynomial.eval_eq_sum_range' h1,
    sum_range_succ, sum_range_one, Polynomial.hasseDeriv_coeff, Polynomial.hasseDeriv_coeff,
    zero_add, Nat.choose_self, add_comm 1 n, Nat.choose_succ_self_right]
  push_cast
  ring

private lemma natDegree_diff (g : Polynomial ℝ) {n : ℕ} (hg : g.natDegree ≤ n + 1) (c : ℝ) :
    (Polynomial.taylor c g - g).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rcases (Nat.succ_le_of_lt hm).eq_or_lt with h | h
  · subst h
    have h1 : (Polynomial.hasseDeriv (n + 1) g).natDegree < 1 := by
      have := Polynomial.natDegree_hasseDeriv_le g (n + 1)
      omega
    rw [Nat.succ_eq_add_one, Polynomial.coeff_sub, Polynomial.taylor_coeff,
      Polynomial.eval_eq_sum_range' h1, sum_range_one, Polynomial.hasseDeriv_coeff, zero_add,
      Nat.choose_self]
    simp
  · rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt (hg.trans_lt h),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_taylor]; omega),
      sub_zero]

/-! ### The induction step -/

/-- The step from degree `n` to degree `n + 1`. The case of degree `n` is used only for the
difference polynomials; `B` is the bound that it gives, and `D = 1 / δ`. -/
private lemma step {n : ℕ} (hn : 1 ≤ n) (g : Polynomial ℝ) (hg : g.natDegree ≤ n + 1) {N L : ℕ}
    (hN : 1 ≤ N) (hL : L ≤ N) {D B M : ℝ} (hD : 1 ≤ D) (hB : 1 ≤ B)
    (hS : 1 / D * N ≤ ‖∑ t ∈ range L, e (g.eval (t : ℝ))‖)
    (ih : ∀ f : Polynomial ℝ, f.natDegree ≤ n → ∀ K : ℕ, K ≤ N →
      (1 / D) ^ 2 / 8 * N ≤ ‖∑ t ∈ range K, e (f.eval (t : ℝ))‖ →
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ B ∧ |q * f.coeff n - round (q * f.coeff n)| ≤ B / N ^ n)
    (hM1 : 12 * (n + 1) * (B ^ 2 * D ^ 2) ≤ M) (hM2 : 48 * (B ^ 3 * D ^ 4) ≤ M)
    (hM3 : (160 * (B ^ 2 * D ^ 2)) ^ (n + 1) ≤ M) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ M ∧
      |q * g.coeff (n + 1) - round (q * g.coeff (n + 1))| ≤ M / N ^ (n + 1) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hB0 : 0 < B := by linarith
  have hD0 : 0 < D := by linarith
  have hBD : 1 ≤ B ^ 2 * D ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_pow₀ hD)
  rcases le_or_gt (N : ℝ) (160 * (B ^ 2 * D ^ 2)) with hsmall | hbig
  · -- `N` is bounded, and `q = 1` works
    have h1 : (N : ℝ) ^ (n + 1) ≤ M := (pow_le_pow_left₀ (by linarith) hsmall _).trans hM3
    refine ⟨1, le_rfl, ?_, ?_⟩
    · rw [Nat.cast_one]
      exact (one_le_pow₀ hN').trans h1
    · refine (abs_sub_round _).trans ?_
      rw [le_div_iff₀ (by positivity)]
      linarith [pow_pos (show (0 : ℝ) < N by linarith) (n + 1)]
  set η : ℝ := 1 / (4 * B * D ^ 2) with hη
  set ε : ℝ := B / N ^ n with hε
  have hη0 : 0 < η := by positivity
  have hB2 : B ≤ B ^ 2 := by nlinarith
  have hND : 160 * (B * D ^ 2) ≤ N := by
    refine le_trans ?_ hbig.le
    gcongr
  have hND' : 160 * D ^ 2 ≤ N := by
    refine le_trans ?_ hND
    nlinarith [sq_nonneg D]
  have hηB : η * B = (1 / D) ^ 2 / 4 := by rw [hη]; field_simp
  have h40 : 40 * ε ≤ η := by
    have h1 : ε ≤ B / N := by
      rw [hε]
      gcongr
      exact le_self_pow₀ hN' (by omega)
    have h2 : B / N ≤ η / 40 := by
      rw [hη, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have h6 : 6 ≤ η * N := by
    rw [hη, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_pos hB0 (pow_pos hD0 2)]
  have h4 : 4 ≤ (1 / D) ^ 2 * N := by
    rw [one_div_pow, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg D]
  -- the good `h` and their denominators
  have hmany := many_large g hN hL (by positivity) h4 hS
  set G : Finset ℕ := {h ∈ Icc 1 N | (1 / D) ^ 2 / 8 * N ≤ T g L h} with hG
  have hex : ∀ h : ℕ, ∃ q : ℕ, h ∈ G → 1 ≤ q ∧ (q : ℝ) ≤ B ∧
      |q * ((n + 1) * h * g.coeff (n + 1)) - round (q * ((n + 1) * h * g.coeff (n + 1)))| ≤ ε := by
    intro h
    by_cases hh : h ∈ G
    · obtain ⟨q, hq⟩ := ih _ (natDegree_diff g hg h) (L - h) ((Nat.sub_le _ _).trans hL)
        (mem_filter.1 hh).2
      rw [coeff_diff g hg] at hq
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h' => absurd h' hh⟩
  choose f hf using hex
  have hfl : 1 ≤ ⌊B⌋₊ := Nat.le_floor (by exact_mod_cast hB)
  obtain ⟨q, hq, hcard⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := G)
    (t := Icc 1 ⌊B⌋₊) (f := f) (b := η * N)
    (fun h hh => mem_Icc.2 ⟨(hf h hh).1, Nat.le_floor (hf h hh).2.1⟩) ⟨1, mem_Icc.2 ⟨le_rfl, hfl⟩⟩
    (by
      rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      calc (⌊B⌋₊ : ℝ) * (η * N) ≤ B * (η * N) := by
            gcongr; exact Nat.floor_le hB0.le
        _ = (1 / D) ^ 2 / 4 * N := by rw [← hηB]; ring
        _ ≤ _ := hmany)
  obtain ⟨hq1, hq2⟩ := mem_Icc.1 hq
  have hqB : (q : ℝ) ≤ B := (Nat.le_floor_iff hB0.le).1 hq2
  obtain ⟨r, hr1, hr2, hr3⟩ := recur (q * ((n + 1) * g.coeff (n + 1))) hN hη0
    (by positivity) h40 h6 {h ∈ G | f h = q}
    ((filter_subset _ _).trans (filter_subset _ _)) hcard (by
      intro h hh
      obtain ⟨hh1, rfl⟩ := mem_filter.1 hh
      have := (hf h hh1).2.2
      rwa [show (h : ℝ) * (f h * ((n + 1) * g.coeff (n + 1))) =
        f h * ((n + 1) * h * g.coeff (n + 1)) by ring])
  refine ⟨r * q * (n + 1), Nat.mul_pos (Nat.mul_pos hr1 hq1) n.succ_pos, ?_, ?_⟩
  · refine le_trans ?_ hM1
    push_cast
    calc (r : ℝ) * q * (n + 1) ≤ 3 / η * B * (n + 1) := by gcongr
      _ = 12 * (n + 1) * (B ^ 2 * D ^ 2) := by rw [hη]; field_simp; ring
  · rw [show ((r * q * (n + 1) : ℕ) : ℝ) * g.coeff (n + 1) =
      r * (q * ((n + 1) * g.coeff (n + 1))) by push_cast; ring]
    refine hr3.trans ?_
    calc 3 * ε / (η ^ 2 * N) = 48 * (B ^ 3 * D ^ 4) / N ^ (n + 1) := by
          rw [hε, hη]; field_simp; ring
      _ ≤ _ := by gcongr

/-- A bound `a D ^ k` is at most `A D ^ A` if `a, k ≤ A` and `D ≥ 1`. -/
private lemma mul_pow_le {D : ℝ} (hD : 1 ≤ D) {a k A : ℕ} (ha : a ≤ A) (hk : k ≤ A) :
    (a : ℝ) * D ^ k ≤ A * D ^ A := by
  gcongr

/-- The case of degree one. -/
private lemma weyl_one (g : Polynomial ℝ) (hg : g.natDegree ≤ 1) {N L : ℕ} (hN : 1 ≤ N) {δ : ℝ}
    (hδ : 0 < δ) (hS : δ * N ≤ ‖∑ t ∈ range L, e (g.eval (t : ℝ))‖) :
    |g.coeff 1 - round (g.coeff 1)| ≤ 1 / δ / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∀ t : ℝ, g.eval t = g.coeff 1 * t + g.coeff 0 := fun t => by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hg]
    simp
  simp only [h1] at hS
  have h2 := (mul_le_mul_of_nonneg_right hS (abs_nonneg (g.coeff 1 - round (g.coeff 1)))).trans
    (norm_geom_le (g.coeff 1) (g.coeff 0) L)
  rw [div_div, le_div_iff₀ (by positivity)]
  linarith

/-- **Weyl's inequality, inverse form.** If `|∑_{t < L} e(g t)| ≥ δ N` with `L ≤ N` and `g` a real
polynomial of degree at most `d`, then `q α` is within `C δ^(-C) / N^d` of an integer for some
`1 ≤ q ≤ C δ^(-C)`, where `α` is the coefficient of degree `d` and `C` depends only on `d`. -/
theorem weyl (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ g : Polynomial ℝ, g.natDegree ≤ d → ∀ N L : ℕ, 1 ≤ N → L ≤ N →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ * N ≤ ‖∑ t ∈ range L, e (g.eval (t : ℝ))‖ →
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C * (1 / δ) ^ C ∧
          |q * g.coeff d - round (q * g.coeff d)| ≤ C * (1 / δ) ^ C / N ^ d := by
  induction d, hd using Nat.le_induction with
  | base =>
    refine ⟨1, le_rfl, fun g hg N L hN _ δ hδ hδ1 hS => ⟨1, le_rfl, ?_, ?_⟩⟩
    · simpa using (one_le_inv₀ hδ).2 hδ1
    · simpa using weyl_one g hg hN hδ hS
  | succ n hn ih =>
    obtain ⟨C, hC, ih⟩ := ih
    obtain ⟨E, hE⟩ : ∃ E : ℕ, E = C * 8 ^ C := ⟨_, rfl⟩
    have hE1 : 1 ≤ E := hE ▸ Nat.mul_pos hC (by positivity)
    obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 12 * (n + 1) * E ^ 2 + 48 * E ^ 3 + (160 * E ^ 2) ^ (n + 1) +
      (4 * C + 2) * (n + 1) + (6 * C + 4) := ⟨_, rfl⟩
    refine ⟨A, by omega, fun g hg N L hN hL δ hδ hδ1 hS => ?_⟩
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 1 / δ := ⟨_, rfl⟩
    have hD1 : 1 ≤ D := by rw [hD]; exact one_le_one_div hδ hδ1
    have hδD : δ = 1 / D := by rw [hD, one_div_one_div]
    have hE1' : (1 : ℝ) ≤ E := by exact_mod_cast hE1
    have hBE : (C : ℝ) * (1 / ((1 / D) ^ 2 / 8)) ^ C = E * D ^ (2 * C) := by
      rw [show 1 / ((1 / D) ^ 2 / 8) = 8 * D ^ 2 by field_simp, mul_pow, ← pow_mul, hE]
      push_cast; ring
    have hexp : 4 * C + 2 ≤ (4 * C + 2) * (n + 1) := Nat.le_mul_of_pos_right _ n.succ_pos
    rw [← hD]
    refine step hn g hg hN hL (D := D) (B := E * D ^ (2 * C)) hD1
      (one_le_mul_of_one_le_of_one_le hE1' (one_le_pow₀ hD1)) (by rwa [← hδD]) ?_ ?_ ?_ ?_
    · intro f hf K hK hSf
      have hD2 : (1 / D) ^ 2 / 8 ≤ 1 := by
        rw [← hδD]; nlinarith
      have := ih f hf N K hN hK ((1 / D) ^ 2 / 8) (by positivity) hD2 hSf
      rwa [hBE] at this
    · have := mul_pow_le hD1 (a := 12 * (n + 1) * E ^ 2) (k := 4 * C + 2) (A := A)
        (by omega) (by omega)
      refine le_trans (le_of_eq ?_) this
      push_cast; ring
    · have := mul_pow_le hD1 (a := 48 * E ^ 3) (k := 6 * C + 4) (A := A) (by omega) (by omega)
      refine le_trans (le_of_eq ?_) this
      push_cast; ring
    · have := mul_pow_le hD1 (a := (160 * E ^ 2) ^ (n + 1)) (k := (4 * C + 2) * (n + 1)) (A := A)
        (by omega) (by omega)
      refine le_trans (le_of_eq ?_) this
      rw [pow_mul D (4 * C + 2) (n + 1)]
      push_cast
      rw [← mul_pow (160 * (E : ℝ) ^ 2)]
      congr 1; ring

end Birch

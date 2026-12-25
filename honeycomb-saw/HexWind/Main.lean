module

public import HexWind.HWLink
public import HexWind.Strip
public import HexWind.Count

/-!
# The connective constant of the hexagonal lattice

Let `c_n = numSAWFrom hexagonalLattice (0, 0) n`. It is submultiplicative, so `c_n ^ (1/n)`
converges to some `μ` (Fekete; `Submultiplicative.tendsto_lim`).
* For `0 < x < x_c` the partial sums of `∑ c_n x^n` are bounded (`saw_sum_le`, `half_sum_le` and
  `bridgeSet_sum_le`), so `μ ≤ 1/x`; hence `μ ≤ 1/x_c`.
* At `x_c` they are unbounded (`walks_unbounded` and `walk_sum_le`), so `μ ≥ 1/x_c`.

So `μ = 1/x_c = √(2 + √2)` (Duminil-Copin and Smirnov, 2012).
-/

@[expose] public section

open Complex Real Filter HexWind

open scoped Topology

namespace SelfAvoidingWalk

private lemma sum_div_three (q : ℝ) (K : ℕ) :
    ∑ A ∈ Finset.range (3 * K), q ^ (A / 3) = 3 * ∑ k ∈ Finset.range K, q ^ k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 3 * (K + 1) = 3 * K + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have h0 : 3 * K / 3 = K := by omega
    have h1 : (3 * K + 1) / 3 = K := by omega
    have h2 : (3 * K + 1 + 1) / 3 = K := by omega
    rw [h0, h1, h2]
    ring

/-- `∑_{A=1}^{M} q^{⌊(A+1)/3⌋} ≤ 3 / (1 - q)` for `0 ≤ q < 1`. -/
private lemma sum_pow_div_three_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (M : ℕ) :
    ∑ A ∈ Finset.Icc 1 M, q ^ ((A + 1) / 3) ≤ 3 * (1 - q)⁻¹ := by
  calc ∑ A ∈ Finset.Icc 1 M, q ^ ((A + 1) / 3) ≤ ∑ A ∈ Finset.Icc 1 M, q ^ (A / 3) :=
        Finset.sum_le_sum fun A _ => pow_le_pow_of_le_one hq0 hq1.le (by omega)
    _ ≤ ∑ A ∈ Finset.range (3 * (M + 1)), q ^ (A / 3) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun A hA => ?_)
          fun _ _ _ => pow_nonneg hq0 _
        rw [Finset.mem_Icc] at hA
        rw [Finset.mem_range]
        omega
    _ = 3 * ∑ k ∈ Finset.range (M + 1), q ^ k := sum_div_three q (M + 1)
    _ ≤ 3 * (1 - q)⁻¹ := by
        rw [← tsum_geometric_of_lt_one hq0 hq1]
        exact mul_le_mul_of_nonneg_left
          ((summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ fun _ _ => pow_nonneg hq0 _)
          (by norm_num)

/-- For `0 < x < x_c` the partial sums of `∑ c_n x^n` are bounded. -/
private lemma partial_sums_bounded {x : ℝ} (hx0 : 0 < x) (hx : x < xc) :
    ∃ B : ℝ, ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), ((saws (0, 0) n).card : ℝ) * x ^ n ≤ B := by
  set q := x / xc with hq
  have hq0 : 0 ≤ q := div_nonneg hx0.le xc_pos.le
  have hq1 : q < 1 := (div_lt_one xc_pos).2 hx
  set β : ℕ → ℝ := fun A => 3 / x * q ^ ((A + 1) / 3) with hβ
  have hβ0 : ∀ A, 0 ≤ β A := fun A => mul_nonneg (by positivity) (pow_nonneg hq0 _)
  set E := 2 * Real.exp (3 / x * (3 * (1 - q)⁻¹)) with hE
  refine ⟨E ^ 2 / x ^ 2, fun N => ?_⟩
  have hhalf := half_sum_le x hx0.le β (fun A N => bridgeSet_sum_le x hx0 hx.le A N)
    (2 * N + 2) (N + 1)
  have hprod : ∏ A ∈ Finset.Icc 1 (2 * N + 2), (1 + β A) ≤
      Real.exp (3 / x * (3 * (1 - q)⁻¹)) := by
    calc ∏ A ∈ Finset.Icc 1 (2 * N + 2), (1 + β A)
        ≤ ∏ A ∈ Finset.Icc 1 (2 * N + 2), Real.exp (β A) :=
          Finset.prod_le_prod₀ (fun A _ => by linarith [hβ0 A])
            fun A _ => by linarith [Real.add_one_le_exp (β A)]
      _ = Real.exp (∑ A ∈ Finset.Icc 1 (2 * N + 2), β A) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (3 / x * (3 * (1 - q)⁻¹)) := by
          apply Real.exp_le_exp.2
          simp only [hβ]
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_pow_div_three_le hq0 hq1 _) (by positivity)
  have hH0 : 0 ≤ ∑ l ∈ halfSet (2 * N + 2) (N + 1), x ^ (l.length - 1) :=
    Finset.sum_nonneg fun _ _ => pow_nonneg hx0.le _
  have hHE : ∑ l ∈ halfSet (2 * N + 2) (N + 1), x ^ (l.length - 1) ≤ E := by
    rw [hE]; linarith
  calc ∑ n ∈ Finset.range (N + 1), ((saws (0, 0) n).card : ℝ) * x ^ n
      ≤ (∑ l ∈ halfSet (2 * N + 2) (N + 1), x ^ (l.length - 1)) ^ 2 / x ^ 2 :=
        saw_sum_le x hx0 N
    _ ≤ E ^ 2 / x ^ 2 := by
        gcongr

/-- If `c_n^{1/n} → μ`, then `μ ≤ 1/x` for every `0 < x < x_c`. -/
private lemma le_one_div {μ : ℝ}
    (hT : Tendsto (fun n : ℕ => ((saws (0, 0) n).card : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 μ))
    {x : ℝ} (hx0 : 0 < x) (hx : x < xc) : μ ≤ 1 / x := by
  by_contra hlt
  push Not at hlt
  obtain ⟨B, hB⟩ := partial_sums_bounded hx0 hx
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((hT.eventually (lt_mem_nhds hlt)).and (eventually_ge_atTop 1))
  have hge : ∀ n, n₀ ≤ n → 1 ≤ ((saws (0, 0) n).card : ℝ) * x ^ n := by
    intro n hn
    obtain ⟨h1, h2⟩ := hn₀ n hn
    have hc0 : (0 : ℝ) ≤ (saws (0, 0) n).card := Nat.cast_nonneg _
    have hn0 : n ≠ 0 := by omega
    have h3 : (1 / x) ^ n < (((saws (0, 0) n).card : ℝ) ^ (n : ℝ)⁻¹) ^ n :=
      pow_lt_pow_left₀ h1 (by positivity) hn0
    rw [Real.rpow_inv_natCast_pow hc0 hn0, div_pow, one_pow, div_lt_iff₀ (by positivity)] at h3
    exact h3.le
  set N := n₀ + ⌈B⌉₊ with hN
  have hsum := hB N
  have hsub : Finset.Ico n₀ (N + 1) ⊆ Finset.range (N + 1) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    rw [Finset.mem_range]
    omega
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun n => ((saws (0, 0) n).card : ℝ) * x ^ n)
    fun n _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0.le _)
  have h2 := Finset.card_nsmul_le_sum (Finset.Ico n₀ (N + 1))
    (fun n => ((saws (0, 0) n).card : ℝ) * x ^ n) 1
    fun n hn => hge n (Finset.mem_Ico.1 hn).1
  rw [Nat.card_Ico, nsmul_eq_mul, mul_one,
    show N + 1 - n₀ = ⌈B⌉₊ + 1 by omega] at h2
  push_cast at h2
  have h3 := Nat.le_ceil B
  linarith

/-- If `c_n^{1/n} → μ`, then `1/x_c ≤ μ`. -/
private lemma one_div_xc_le {μ : ℝ}
    (hT : Tendsto (fun n : ℕ => ((saws (0, 0) n).card : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 μ)) :
    1 / xc ≤ μ := by
  by_contra hlt
  push Not at hlt
  have hμ0 : 0 ≤ μ :=
    ge_of_tendsto' hT fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _
  set r := (μ + 1 / xc) / 2 with hr
  have hμr : μ < r := by rw [hr]; linarith
  have hr0 : 0 < r := by linarith
  have hrx : r * xc < 1 := by
    have : r < 1 / xc := by rw [hr]; linarith
    rwa [lt_div_iff₀ xc_pos] at this
  set ρ := r * xc with hρ
  have hρ0 : 0 ≤ ρ := (mul_pos hr0 xc_pos).le
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((hT.eventually (gt_mem_nhds hμr)).and (eventually_ge_atTop 1))
  have hle : ∀ n, n₀ ≤ n → ((saws (0, 0) n).card : ℝ) * xc ^ n ≤ ρ ^ n := by
    intro n hn
    obtain ⟨h1, h2⟩ := hn₀ n hn
    have hc0 : (0 : ℝ) ≤ (saws (0, 0) n).card := Nat.cast_nonneg _
    have hn0 : n ≠ 0 := by omega
    have h3 : (((saws (0, 0) n).card : ℝ) ^ (n : ℝ)⁻¹) ^ n < r ^ n :=
      pow_lt_pow_left₀ h1 (Real.rpow_nonneg hc0 _) hn0
    rw [Real.rpow_inv_natCast_pow hc0 hn0] at h3
    rw [hρ, mul_pow]
    exact mul_le_mul_of_nonneg_right h3.le (pow_nonneg xc_pos.le _)
  set P := ∑ n ∈ Finset.range n₀, ((saws (0, 0) n).card : ℝ) * xc ^ n + (1 - ρ)⁻¹ with hP
  have hbound : ∀ N : ℕ,
      ∑ n ∈ Finset.range (N + 1), ((saws (0, 0) n).card : ℝ) * xc ^ (n + 1) ≤ xc * P := by
    intro N
    have e : ∑ n ∈ Finset.range (N + 1), ((saws (0, 0) n).card : ℝ) * xc ^ (n + 1) =
        xc * ∑ n ∈ Finset.range (N + 1), ((saws (0, 0) n).card : ℝ) * xc ^ n := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ xc_pos.le
    have hterm : ∀ n ∈ Finset.range (N + 1), ((saws (0, 0) n).card : ℝ) * xc ^ n ≤
        (if n < n₀ then ((saws (0, 0) n).card : ℝ) * xc ^ n else 0) + ρ ^ n := by
      intro n _
      split_ifs with h
      · linarith [pow_nonneg hρ0 n]
      · rw [zero_add]; exact hle n (by omega)
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, hP]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
        fun n _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg xc_pos.le _)
      rw [Finset.mem_filter] at hn
      exact Finset.mem_range.2 hn.2
    · rw [← tsum_geometric_of_lt_one hρ0 hrx]
      exact (summable_geometric_of_lt_one hρ0 hrx).sum_le_tsum _ fun _ _ => pow_nonneg hρ0 _
  obtain ⟨S, hS, hK⟩ := walks_unbounded (2 + 2 * (xc * P))
  have hN : ∀ w ∈ S, nv w ≤ S.sup nv + 1 := fun w hw => (Finset.le_sup hw).trans (by omega)
  have h := walk_sum_le S hS (S.sup nv) hN
  have := hbound (S.sup nv)
  linarith

/--
**Connective constant of the hexagonal lattice (Duminil-Copin and Smirnov, 2012).**  The
connective constant of the hexagonal (honeycomb) lattice equals $\sqrt{2 + \sqrt 2}$, confirming a
prediction of Nienhuis (1982).
-/
theorem connectiveConstant_hexagonalLattice :
    connectiveConstant hexagonalLattice (0, 0) = Real.sqrt (2 + Real.sqrt 2) := by
  set c : ℕ → ℝ := fun n => ((saws (0, 0) n).card : ℝ) with hc
  have hsub : Submultiplicative c := fun m n => by
    simp only [hc]
    exact_mod_cast card_saws_add_le m n
  have hT := hsub.tendsto_lim fun n => Nat.cast_nonneg _
  have hfun : (fun n : ℕ => (numSAWFrom hexagonalLattice (0, 0) n : ℝ) ^ (1 / (n : ℝ))) =
      fun n => c n ^ (n : ℝ)⁻¹ := by
    funext n
    rw [numSAWFrom_eq_card, one_div]
  unfold connectiveConstant
  rw [hfun, hT.limUnder_eq, ← one_div_xc]
  refine le_antisymm ?_ (one_div_xc_le hT)
  by_contra hlt
  push Not at hlt
  set x := 2 / (hsub.lim + 1 / xc) with hx
  have hsum : 0 < hsub.lim + 1 / xc := by linarith [one_div_pos.2 xc_pos]
  have hx0 : 0 < x := div_pos two_pos hsum
  have hxc : x < xc := by
    rw [hx, div_lt_iff₀ hsum]
    have := mul_lt_mul_of_pos_left hlt xc_pos
    rw [mul_one_div_cancel xc_pos.ne'] at this
    rw [mul_add, mul_one_div_cancel xc_pos.ne']
    linarith
  have h := le_one_div hT hx0 hxc
  rw [hx, one_div_div] at h
  linarith

end SelfAvoidingWalk

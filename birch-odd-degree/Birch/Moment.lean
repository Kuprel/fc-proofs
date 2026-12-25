module

public import Birch.Weyl

/-!
# Large values and moments of the exponential sums `S d P`
-/

@[expose] public section

open Finset

namespace Birch

/-- The sum `S d P α` as a sum over `0 ≤ t < 2P + 1`. -/
private lemma S_eq_range (d P : ℕ) (α : ℝ) :
    S d P α = ∑ t ∈ range (2 * P + 1), e (α * ((t : ℝ) - P) ^ d) := by
  unfold S
  symm
  refine Finset.sum_bij (fun t _ => (t : ℤ) - P) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_range, Finset.mem_Icc] at ht ⊢
    omega
  · intro a _ b _ h
    omega
  · intro b hb
    simp only [Finset.mem_Icc] at hb
    refine ⟨(b + P).toNat, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · omega
  · intro t _
    push_cast
    rfl

private lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have h : (2 * Real.pi * x * Complex.I : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- The trivial bound for `S d P α`. -/
private lemma norm_S_le (d P : ℕ) (α : ℝ) : ‖S d P α‖ ≤ 2 * P + 1 := by
  rw [S_eq_range]
  refine (norm_sum_le _ _).trans ?_
  simp [norm_e]

/-- Weyl's inequality for `S d P α`, with explicit dependence on the size `δ`. -/
private lemma major_aux (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ P : ℕ, 1 ≤ P → ∀ α δ : ℝ, 0 < δ → δ ≤ 1 → δ * (2 * P + 1) ≤ ‖S d P α‖ →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C * (1 / δ) ^ C ∧
        |q * α - round (q * α)| ≤ C * (1 / δ) ^ C / P ^ d := by
  obtain ⟨C, hC, h⟩ := weyl d hd
  refine ⟨C, hC, fun P hP α δ hδ hδ1 hS => ?_⟩
  have hdeg : (Polynomial.C α * (Polynomial.X - Polynomial.C (P : ℝ)) ^ d).natDegree ≤ d := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine Polynomial.natDegree_pow_le.trans ?_
    rw [Polynomial.natDegree_X_sub_C, mul_one]
  have hco : (Polynomial.C α * (Polynomial.X - Polynomial.C (P : ℝ)) ^ d).coeff d = α := by
    have h1 : ((Polynomial.X - Polynomial.C (P : ℝ)) ^ d).coeff d = 1 := by
      have h2 := (Polynomial.monic_X_sub_C (P : ℝ)).pow d
      have h3 : ((Polynomial.X - Polynomial.C (P : ℝ)) ^ d).natDegree = d := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      rw [Polynomial.Monic, Polynomial.leadingCoeff, h3] at h2
      exact h2
    rw [Polynomial.coeff_C_mul, h1, mul_one]
  have key := h _ hdeg (2 * P + 1) (2 * P + 1) (by omega) le_rfl δ hδ hδ1 (by
    rw [S_eq_range] at hS
    simpa using hS)
  rw [hco] at key
  obtain ⟨q, hq, hqC, hr⟩ := key
  refine ⟨q, hq, hqC, hr.trans ?_⟩
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have : (P : ℝ) ≤ ((2 * P + 1 : ℕ) : ℝ) := by push_cast; linarith
  gcongr

/-- A real interval of length `2R` contains at most `2R + 1` natural numbers. -/
private lemma card_near_le (J : Finset ℕ) (c R : ℝ) (hR : 0 ≤ R)
    (h : ∀ j ∈ J, |(j : ℝ) - c| ≤ R) : (#J : ℝ) ≤ 2 * R + 1 := by
  have h1 : #J ≤ #(Finset.Icc ⌈c - R⌉ ⌊c + R⌋) := by
    refine Finset.card_le_card_of_injOn (fun j => (j : ℤ)) ?_ ?_
    · intro j hj
      have := abs_le.1 (h j hj)
      simp only [Finset.coe_Icc, Set.mem_Icc, Int.ceil_le, Int.le_floor, Int.cast_natCast]
      constructor <;> linarith
    · intro a _ b _ hab
      exact Int.ofNat_inj.1 hab
  rw [Int.card_Icc] at h1
  have h2 : (#J : ℝ) ≤ ((⌊c + R⌋ + 1 - ⌈c - R⌉).toNat : ℝ) := by exact_mod_cast h1
  have h3 : ((⌊c + R⌋ + 1 - ⌈c - R⌉).toNat : ℝ) = ((max (⌊c + R⌋ + 1 - ⌈c - R⌉) 0 : ℤ) : ℝ) := by
    rw [← Int.toNat_eq_max]
    rfl
  rw [h3] at h2
  refine h2.trans ?_
  push_cast
  have h4 := Int.floor_le (c + R)
  have h5 := Int.le_ceil (c - R)
  exact max_le (by linarith) (by linarith)

/-- At most `6 K ^ 3 Q / P ^ d` of the fractions `j / Q` are close to a fraction with denominator at
most `K`. -/
private lemma card_major_le (J : Finset ℕ) (Q : ℕ) (hQ : 1 ≤ Q) (hJ : ∀ j ∈ J, j < Q)
    (K D : ℝ) (hK : 1 ≤ K) (hD : 0 < D) (hDQ : D ≤ Q)
    (h : ∀ j ∈ J, ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ K ∧
      |q * ((j : ℝ) / Q) - round (q * ((j : ℝ) / Q))| ≤ K / D) :
    (#J : ℝ) ≤ 6 * K ^ 3 * (Q / D) := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hK0 : 0 ≤ K := by linarith
  set n := ⌊K⌋₊ with hn
  have hnK : (n : ℝ) ≤ K := Nat.floor_le hK0
  have hQD : 1 ≤ Q / D := (one_le_div hD).2 hDQ
  let F : ℕ × ℕ → Finset ℕ := fun p => J.filter fun j => |(j : ℝ) - p.2 * Q / p.1| ≤ K * (Q / D)
  have hsub : J ⊆ (Finset.Icc 1 n ×ˢ range (n + 1)).biUnion F := by
    intro j hj
    obtain ⟨q, hq, hqK, hr⟩ := h j hj
    have hjQ : (j : ℝ) < Q := by exact_mod_cast hJ j hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hx0 : 0 ≤ (j : ℝ) / Q := by positivity
    have hx1 : (j : ℝ) / Q ≤ 1 := (div_le_one hQ0).2 hjQ.le
    set y := (q : ℝ) * ((j : ℝ) / Q) with hy
    have hy0 : 0 ≤ y := by positivity
    have hyq : y ≤ q := by nlinarith
    have hr0 : 0 ≤ round y := by
      rw [round_eq]
      exact Int.floor_nonneg.2 (by linarith)
    have hrq : round y ≤ q := by
      rw [round_eq, ← Int.lt_add_one_iff, Int.floor_lt]
      push_cast
      linarith
    have hqn : q ≤ n := Nat.le_floor hqK
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hr0
    rw [ha] at hrq hr
    simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    refine ⟨(q, a), ⟨⟨hq, hqn⟩, by dsimp only; omega⟩, ?_⟩
    simp only [F, Finset.mem_filter]
    refine ⟨hj, ?_⟩
    rw [Int.cast_natCast] at hr
    have e1 : (j : ℝ) - a * Q / q = (y - a) * (Q / q) := by
      rw [hy]
      field_simp
    rw [e1, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Q / q)]
    calc |y - a| * (Q / q) ≤ K / D * (Q / 1) := by gcongr
      _ = K * (Q / D) := by ring
  have hF : ∀ p ∈ Finset.Icc 1 n ×ˢ range (n + 1), (#(F p) : ℝ) ≤ 3 * K * (Q / D) := by
    intro p _
    have h1 := card_near_le (F p) (p.2 * Q / p.1) (K * (Q / D)) (by positivity)
      (fun j hj => (Finset.mem_filter.1 hj).2)
    have h2 : 1 ≤ K * (Q / D) := one_le_mul_of_one_le_of_one_le hK hQD
    linarith
  calc (#J : ℝ) ≤ ∑ p ∈ Finset.Icc 1 n ×ˢ range (n + 1), (#(F p) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ p ∈ Finset.Icc 1 n ×ˢ range (n + 1), 3 * K * (Q / D) := Finset.sum_le_sum hF
    _ = (n * (n + 1) : ℝ) * (3 * K * (Q / D)) := by
        rw [Finset.sum_const, Finset.card_product, Nat.card_Icc, Finset.card_range, nsmul_eq_mul]
        push_cast
        simp
    _ ≤ (K * (K + K)) * (3 * K * (Q / D)) := by gcongr
    _ = 6 * K ^ 3 * (Q / D) := by ring

/-- Number of large values: `|S d P (j / Q)| ≥ δ (2P + 1)` for at most `O(δ^(-C) Q / P ^ d)` of the
`j < Q`. -/
private lemma level_sets (d : ℕ) (hd : 1 ≤ d) :
    ∃ (B : ℝ) (C : ℕ), 0 < B ∧ ∀ P Q : ℕ, 1 ≤ P → P ^ d ≤ Q → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (#((range Q).filter fun j : ℕ => δ ≤ ‖S d P ((j : ℝ) / Q)‖ / (2 * P + 1)) : ℝ) ≤
        B * (Q / P ^ d) * (1 / δ) ^ C := by
  obtain ⟨C, hC, h⟩ := major_aux d hd
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  refine ⟨6 * C ^ 3, C * 3, by positivity, fun P Q hP hPQ δ hδ hδ1 => ?_⟩
  have hPd : 1 ≤ P ^ d := Nat.one_le_pow _ _ hP
  have hK : 1 ≤ (C : ℝ) * (1 / δ) ^ C :=
    one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ ((one_le_div hδ).2 hδ1))
  refine (card_major_le _ Q (hPd.trans hPQ) (fun j hj => ?_) _ ((P : ℝ) ^ d) hK
    (by exact_mod_cast hPd) (by exact_mod_cast hPQ) (fun j hj => ?_)).trans (le_of_eq ?_)
  · exact Finset.mem_range.1 (Finset.mem_filter.1 hj).1
  · refine h P hP _ δ hδ hδ1 ?_
    exact (le_div_iff₀ (by positivity)).1 (Finset.mem_filter.1 hj).2
  · rw [mul_pow, ← pow_mul]
    ring

/-- Dyadic decomposition of a power of a number in `[0, 1]`. -/
private lemma pow_le_dyadic (m n : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ m ≤ ∑ i ∈ range n, ((1 / 2 : ℝ) ^ i) ^ m * (if (1 / 2 : ℝ) ^ (i + 1) ≤ x then 1 else 0) +
      ((1 / 2 : ℝ) ^ n) ^ m := by
  induction n with
  | zero => simpa using pow_le_one₀ hx0 hx1
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases hx : (1 / 2 : ℝ) ^ (n + 1) ≤ x
    · simp only [hx, ite_true, mul_one]
      have : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ (n + 1)) ^ m := by positivity
      linarith
    · have h1 : x ^ m ≤ ((1 / 2 : ℝ) ^ (n + 1)) ^ m := pow_le_pow_left₀ hx0 (not_le.1 hx).le m
      have h2 : 0 ≤ ∑ i ∈ range n, ((1 / 2 : ℝ) ^ i) ^ m *
          (if (1 / 2 : ℝ) ^ (i + 1) ≤ x then 1 else 0) :=
        Finset.sum_nonneg fun i _ => by positivity
      have h3 : 0 ≤ ((1 / 2 : ℝ) ^ n) ^ m * (if (1 / 2 : ℝ) ^ (n + 1) ≤ x then 1 else 0) := by
        positivity
      linarith

/-- A polynomial bound for the numbers of large values gives a bound for high moments. -/
private lemma sum_pow_le {ι : Type*} (J : Finset ι) (x : ι → ℝ) (A : ℝ) (hA : 0 < A) (C : ℕ)
    (hx0 : ∀ j ∈ J, 0 ≤ x j) (hx1 : ∀ j ∈ J, x j ≤ 1)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → (#(J.filter fun j => δ ≤ x j) : ℝ) ≤ A * (1 / δ) ^ C)
    (s : ℕ) (hs : C + 1 ≤ s) : ∑ j ∈ J, x j ^ s ≤ (2 ^ (C + 1) + 1) * A := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < A / (#J + 1) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hn' : (#J : ℝ) * (1 / 2 : ℝ) ^ n ≤ A := by
    have h1 := (lt_div_iff₀ (by positivity)).1 hn
    have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    linarith
  have hterm : ∀ i ∈ range n, ∑ j ∈ J, ((1 / 2 : ℝ) ^ i) ^ (C + 1) *
      (if (1 / 2 : ℝ) ^ (i + 1) ≤ x j then 1 else 0) ≤ A * 2 ^ C * (1 / 2) ^ i := by
    intro i _
    rw [← Finset.mul_sum, Finset.sum_boole]
    have h1 := h ((1 / 2 : ℝ) ^ (i + 1)) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    have h2 : (1 / (1 / 2 : ℝ) ^ (i + 1)) = 2 * 2 ^ i := by
      rw [one_div, one_div, inv_pow, inv_inv, pow_succ]
      ring
    have h3 : (1 / 2 : ℝ) ^ i * 2 ^ i = 1 := by
      rw [← mul_pow]
      norm_num
    rw [h2]
    calc ((1 / 2 : ℝ) ^ i) ^ (C + 1) * (A * (2 * 2 ^ i) ^ C)
        = A * 2 ^ C * (1 / 2) ^ i * ((1 / 2 : ℝ) ^ i * 2 ^ i) ^ C := by ring
      _ = A * 2 ^ C * (1 / 2) ^ i := by rw [h3, one_pow, mul_one]
  have hgeom : ∑ i ∈ range n, (1 / 2 : ℝ) ^ i ≤ 2 := sum_geometric_two_le n
  have hlast : ((1 / 2 : ℝ) ^ n) ^ (C + 1) ≤ (1 / 2 : ℝ) ^ n :=
    pow_le_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (by omega)
  calc ∑ j ∈ J, x j ^ s
      ≤ ∑ j ∈ J, (∑ i ∈ range n, ((1 / 2 : ℝ) ^ i) ^ (C + 1) *
          (if (1 / 2 : ℝ) ^ (i + 1) ≤ x j then 1 else 0) + ((1 / 2 : ℝ) ^ n) ^ (C + 1)) :=
        Finset.sum_le_sum fun j hj =>
          (pow_le_pow_of_le_one (hx0 j hj) (hx1 j hj) hs).trans
            (pow_le_dyadic (C + 1) n (x j) (hx0 j hj) (hx1 j hj))
    _ = ∑ i ∈ range n, ∑ j ∈ J, ((1 / 2 : ℝ) ^ i) ^ (C + 1) *
          (if (1 / 2 : ℝ) ^ (i + 1) ≤ x j then 1 else 0) +
            #J * ((1 / 2 : ℝ) ^ n) ^ (C + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ range n, A * 2 ^ C * (1 / 2) ^ i + #J * (1 / 2 : ℝ) ^ n :=
        add_le_add (Finset.sum_le_sum hterm)
          (mul_le_mul_of_nonneg_left hlast (Nat.cast_nonneg _))
    _ ≤ A * 2 ^ C * 2 + A := by
        rw [← Finset.mul_sum]
        gcongr
    _ = (2 ^ (C + 1) + 1) * A := by ring

/-- If `S d P α` is at least `ε P`, then `α` is close to a fraction with bounded denominator. -/
theorem exists_major (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ P : ℕ, 1 ≤ P → ∀ α : ℝ, ε * P ≤ ‖S d P α‖ →
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ K ∧ |q * α - round (q * α)| ≤ K / P ^ d := by
  obtain ⟨C, hC, h⟩ := major_aux d hd
  set δ := min (ε / 3) 1 with hδdef
  have hδ : 0 < δ := lt_min (by linarith) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hK : 1 ≤ (C : ℝ) * (1 / δ) ^ C :=
    one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ ((one_le_div hδ).2 hδ1))
  have hc := Nat.le_ceil ((C : ℝ) * (1 / δ) ^ C)
  refine ⟨⌈(C : ℝ) * (1 / δ) ^ C⌉₊, by exact_mod_cast hK.trans hc, fun P hP α hS => ?_⟩
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  obtain ⟨q, hq, hqC, hr⟩ := h P hP α δ hδ hδ1 (by
    refine le_trans ?_ hS
    calc δ * (2 * P + 1) ≤ ε / 3 * (3 * P) :=
          mul_le_mul (min_le_left _ _) (by linarith) (by positivity) (by positivity)
      _ = ε * P := by ring)
  refine ⟨q, hq, by exact_mod_cast hqC.trans hc, hr.trans ?_⟩
  gcongr

/-- High moments of `S d P` over the fractions `j / Q` have the order `P ^ (s - d)`. -/
theorem moment (d : ℕ) (hd : 1 ≤ d) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, ∃ C : ℝ, 0 < C ∧ ∀ P Q : ℕ, 1 ≤ P → P ^ d ≤ Q →
      ∑ j ∈ range Q, ‖S d P ((j : ℝ) / Q)‖ ^ s ≤ C * Q * P ^ s / P ^ d := by
  obtain ⟨B, C, hB, h⟩ := level_sets d hd
  refine ⟨C + 1, fun s hs => ⟨3 ^ s * ((2 ^ (C + 1) + 1) * B), by positivity,
    fun P Q hP hPQ => ?_⟩⟩
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (Nat.one_le_pow d P hP).trans hPQ
  have hm := sum_pow_le (range Q) (fun j => ‖S d P ((j : ℝ) / Q)‖ / (2 * P + 1)) (B * (Q / P ^ d))
    (by positivity) C (fun j _ => by positivity)
    (fun j _ => (div_le_one (by positivity)).2 (norm_S_le d P _)) (h P Q hP hPQ) s hs
  have hP3 : (2 * P + 1 : ℝ) ^ s ≤ 3 ^ s * P ^ s := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) s
  calc ∑ j ∈ range Q, ‖S d P ((j : ℝ) / Q)‖ ^ s
      = (2 * P + 1 : ℝ) ^ s * ∑ j ∈ range Q, (‖S d P ((j : ℝ) / Q)‖ / (2 * P + 1)) ^ s := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_pow, mul_div_cancel₀ _ (by positivity)]
    _ ≤ (3 ^ s * P ^ s) * ((2 ^ (C + 1) + 1) * (B * (Q / P ^ d))) := by gcongr
    _ = 3 ^ s * ((2 ^ (C + 1) + 1) * B) * Q * P ^ s / P ^ d := by ring

end Birch

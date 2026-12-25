module

public import Birch.Moment

/-!
# Zeros compared with near zeros

The number of zeros of a diagonal form in many variables is at least the average number of times
that the form takes a value `n` with `M ∣ n` and `|n| ≤ H`, up to a small error, as soon as `M` is
divisible by all small numbers and `H` is small compared with `P ^ d`.
-/

@[expose] public section

open Finset

namespace Birch

namespace CompareAux

private lemma e_zero : e 0 = 1 := by simp [e]

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma e_int (m : ℤ) : e m = 1 := by
  rw [e, Complex.exp_eq_one_iff]
  exact ⟨m, by push_cast; ring⟩

private lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  have h : (2 * Real.pi * x * Complex.I : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_e_sub_one (x : ℝ) : ‖e x - 1‖ ≤ 2 * Real.pi * |x| := by
  have h : (2 * Real.pi * x * Complex.I : ℂ) = Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, h]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]

private lemma e_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [e_zero]
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, e_add, ih]

private lemma e_nat_mul (j : ℕ) (x : ℝ) : e (j * x) = e x ^ j := by
  simp only [e, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- Orthogonality of the additive characters modulo `Q`. -/
private lemma orth (Q : ℕ) (n : ℤ) (hn : |n| < Q) :
    ∑ j ∈ range Q, e ((j : ℝ) / Q * n) = if n = 0 then (Q : ℂ) else 0 := by
  have hQ : (Q : ℝ) ≠ 0 := by
    have : (0 : ℤ) < Q := (abs_nonneg n).trans_lt hn
    exact_mod_cast this.ne'
  split_ifs with h0
  · simp [h0, e_zero]
  · have h1 : ∀ j ∈ range Q, e ((j : ℝ) / Q * n) = e ((n : ℝ) / Q) ^ j := fun j _ => by
      rw [← e_nat_mul]; congr 1; ring
    rw [sum_congr rfl h1]
    have hz : e ((n : ℝ) / Q) ≠ 1 := by
      intro h
      rw [e, Complex.exp_eq_one_iff] at h
      obtain ⟨m, hm⟩ := h
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
      have h2 : (((n : ℝ) / Q : ℝ) : ℂ) = ((m : ℝ) : ℂ) := by
        apply mul_right_cancel₀ hpi
        linear_combination hm
      have h3 : (n : ℝ) / Q = m := by exact_mod_cast h2
      rw [div_eq_iff hQ] at h3
      have h4 : n = m * Q := by exact_mod_cast h3
      exact h0 (Int.eq_zero_of_abs_lt_dvd ⟨m, by rw [h4]; ring⟩ hn)
    rw [geom_sum_eq hz, ← e_nat_mul, mul_div_cancel₀ _ hQ, e_int]
    simp

private lemma S_add_int (d P : ℕ) (x : ℝ) (m : ℤ) : S d P (x + m) = S d P x := by
  refine sum_congr rfl fun t _ => ?_
  have h : (x + m) * (t : ℝ) ^ d = x * (t : ℝ) ^ d + ((m * t ^ d : ℤ) : ℝ) := by
    push_cast; ring
  rw [h, e_add, e_int, mul_one]

/-- Multiplication by a unit modulo the prime `Q` does not change the moments. -/
private lemma moment_mul (d P Q k : ℕ) (hQ : Q.Prime) (a : ℤ) (ha : ¬ (Q : ℤ) ∣ a) :
    ∑ j ∈ range Q, ‖S d P (a * ((j : ℝ) / Q))‖ ^ k =
      ∑ j ∈ range Q, ‖S d P ((j : ℝ) / Q)‖ ^ k := by
  have : Fact Q.Prime := ⟨hQ⟩
  have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne_zero
  let G : ZMod Q → ℝ := fun z => ‖S d P ((z.val : ℝ) / Q)‖ ^ k
  have hG : ∀ n : ℤ, ‖S d P ((n : ℝ) / Q)‖ ^ k = G (n : ZMod Q) := by
    intro n
    have h1 : (((n : ZMod Q).val : ℤ) : ℝ) = ((n % Q : ℤ) : ℝ) := by rw [ZMod.val_intCast]
    have h2 : (n : ℝ) = ((n % Q : ℤ) : ℝ) + Q * ((n / Q : ℤ) : ℝ) := by
      exact_mod_cast (Int.emod_add_mul_ediv n Q).symm
    have h3 : (n : ℝ) / Q = ((n : ZMod Q).val : ℝ) / Q + ((n / Q : ℤ) : ℝ) := by
      rw [Int.cast_natCast] at h1
      rw [h1]
      conv_lhs => rw [h2]
      field_simp
    simp only [G]
    rw [h3, S_add_int]
  have hsum : ∀ F : ZMod Q → ℝ, ∑ j ∈ range Q, F (j : ZMod Q) = ∑ z, F z := by
    intro F
    refine sum_nbij' (fun j => (j : ZMod Q)) (fun z => z.val) ?_ ?_ ?_ ?_ ?_
    · simp
    · intro z _; exact mem_range.2 (ZMod.val_lt z)
    · intro j hj; exact ZMod.val_cast_of_lt (mem_range.1 hj)
    · intro z _; exact ZMod.natCast_rightInverse z
    · simp
  have ha' : (a : ZMod Q) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hl : ∀ j ∈ range Q, ‖S d P (a * ((j : ℝ) / Q))‖ ^ k = G ((a : ZMod Q) * (j : ZMod Q)) := by
    intro j _
    have := hG (a * j)
    push_cast at this
    rw [← this, mul_div_assoc]
  have hr : ∀ j ∈ range Q, ‖S d P ((j : ℝ) / Q)‖ ^ k = G (j : ZMod Q) := by
    intro j _
    have := hG j
    push_cast at this
    exact this
  rw [sum_congr rfl hl, sum_congr rfl hr, hsum G, hsum fun z => G ((a : ZMod Q) * z)]
  exact Equiv.sum_comp (Equiv.mulLeft₀ (a : ZMod Q) ha') G

/-- The product of the exponential sums is the generating sum of the diagonal form. -/
private lemma prod_S {s : ℕ} (a : Fin s → ℤ) (d P : ℕ) (α : ℝ) :
    ∏ i, S d P (a i * α) = ∑ t ∈ box s P, e (α * diag a d t) := by
  simp only [S, box]
  rw [prod_univ_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← e_sum]
  congr 1
  simp only [diag]
  push_cast
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

private lemma abs_diag_le {s : ℕ} (a : Fin s → ℤ) (d P : ℕ) (t : Fin s → ℤ) (ht : t ∈ box s P) :
    |diag a d t| ≤ ((∑ i, (a i).natAbs) * P ^ d : ℕ) := by
  simp only [box, Fintype.mem_piFinset, mem_Icc] at ht
  push_cast
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 (ht i)) d)
    (abs_nonneg _)

/-- The number of representations of `n` as an average of exponential sums. -/
private lemma count_eq {s : ℕ} (a : Fin s → ℤ) (d P Q : ℕ) (n : ℤ)
    (hQ : ∀ t ∈ box s P, |diag a d t - n| < Q) :
    (Q : ℂ) * #{t ∈ box s P | diag a d t = n} =
      ∑ j ∈ range Q, e (-((j : ℝ) / Q * n)) * ∏ i, S d P (a i * ((j : ℝ) / Q)) := by
  have h1 : ∀ j ∈ range Q, e (-((j : ℝ) / Q * n)) * ∏ i, S d P (a i * ((j : ℝ) / Q)) =
      ∑ t ∈ box s P, e ((j : ℝ) / Q * ((diag a d t - n : ℤ) : ℝ)) := by
    intro j _
    rw [prod_S, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [← e_add]
    congr 1
    push_cast
    ring
  rw [sum_congr rfl h1, sum_comm, sum_congr rfl fun t ht => orth Q _ (hQ t ht)]
  simp only [sub_eq_zero]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- The bound for one frequency `α`: either `α` is close to a fraction with small denominator, and
then `e (-α n)` is close to `1`, or all the exponential sums are small. -/
private lemma term_le {s d P K₁ K H : ℕ} (hs : 1 ≤ s) {a : Fin s → ℤ} (ha : ∀ i, a i ≠ 0)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hP : 1 ≤ P)
    (hK₁ : ∀ α : ℝ, δ * P ≤ ‖S d P α‖ →
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ K₁ ∧ |q * α - round (q * α)| ≤ K₁ / P ^ d)
    (hK : ∀ i, K₁ * (a i).natAbs ≤ K) (hH : (H : ℝ) ≤ η * P ^ d) (n : ℤ) (hn : |n| ≤ H)
    (hdvd : ∀ q : ℕ, 1 ≤ q → q ≤ K → (q : ℤ) ∣ n) (α : ℝ) :
    ‖(e (-(α * n)) - 1) * ∏ i, S d P (a i * α)‖ ≤
      2 * Real.pi * K * η * ∑ i, ‖S d P (a i * α)‖ ^ s +
        2 * δ * P * ∑ i, ‖S d P (a i * α)‖ ^ (s - 1) := by
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hPd : (0 : ℝ) < (P : ℝ) ^ d := pow_pos hP0 d
  obtain ⟨i₀, -, hi₀⟩ := exists_max_image univ (fun i => ‖S d P (a i * α)‖) univ_nonempty
  have hprod : ‖∏ i, S d P (a i * α)‖ ≤ ‖S d P (a i₀ * α)‖ ^ s := by
    rw [norm_prod]
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) hi₀).trans ?_
    simp
  have hsum : ∀ k : ℕ, ‖S d P (a i₀ * α)‖ ^ k ≤ ∑ i, ‖S d P (a i * α)‖ ^ k := fun k =>
    single_le_sum (f := fun i => ‖S d P (a i * α)‖ ^ k) (fun _ _ => by positivity) (mem_univ i₀)
  have hpos : ∀ k : ℕ, 0 ≤ ∑ i, ‖S d P (a i * α)‖ ^ k := fun k =>
    sum_nonneg fun _ _ => by positivity
  rw [norm_mul]
  by_cases hm : δ * P ≤ ‖S d P (a i₀ * α)‖
  · obtain ⟨q₁, hq₁, hq₁K, hr⟩ := hK₁ _ hm
    have hA : 1 ≤ (a i₀).natAbs := Int.natAbs_pos.2 (ha i₀)
    obtain ⟨l, hl⟩ := hdvd (q₁ * (a i₀).natAbs) (Nat.mul_pos hq₁ hA)
      ((Nat.mul_le_mul_right _ hq₁K).trans (hK i₀))
    have hK₁K : (K₁ : ℝ) ≤ K := by
      exact_mod_cast (Nat.le_mul_of_pos_right K₁ hA).trans (hK i₀)
    have hq0 : (1 : ℤ) ≤ q₁ * (a i₀).natAbs := by exact_mod_cast Nat.mul_pos hq₁ hA
    have hlH : |(l : ℝ)| ≤ H := by
      have h1 : |l| ≤ |n| := by
        rw [hl, abs_mul, Nat.cast_mul,
          abs_of_pos (a := (q₁ : ℤ) * (a i₀).natAbs) (by linarith)]
        exact le_mul_of_one_le_left (abs_nonneg l) hq0
      exact_mod_cast h1.trans hn
    -- the denominator with the sign of the coefficient
    obtain ⟨l', hl', hnl'⟩ : ∃ l' : ℤ, |(l' : ℝ)| ≤ H ∧ n = q₁ * a i₀ * l' := by
      rcases Int.natAbs_eq (a i₀) with h | h
      · exact ⟨l, hlH, by rw [hl, h]; push_cast; simp⟩
      · refine ⟨-l, by simpa using hlH, ?_⟩
        rw [hl]
        conv_rhs => rw [h]
        push_cast; ring
    set θ : ℝ := q₁ * (a i₀ * α) - round ((q₁ : ℝ) * (a i₀ * α)) with hθ
    have he : e (-(α * n)) = e (-(l' * θ)) := by
      have h1 : -(α * n) = -(l' * θ) + ((-(l' * round ((q₁ : ℝ) * (a i₀ * α))) : ℤ) : ℝ) := by
        rw [hnl', hθ]; push_cast; ring
      rw [h1, e_add, e_int, mul_one]
    have hb : ‖e (-(α * n)) - 1‖ ≤ 2 * Real.pi * K * η := by
      rw [he]
      refine (norm_e_sub_one _).trans ?_
      rw [abs_neg, abs_mul, mul_assoc (2 * Real.pi)]
      refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
      calc |(l' : ℝ)| * |θ| ≤ (η * P ^ d) * (K / P ^ d) :=
            mul_le_mul (hl'.trans hH) (hr.trans (by gcongr)) (abs_nonneg _) (by positivity)
        _ = K * η := by field_simp
    have h2 := mul_le_mul hb (hprod.trans (hsum s)) (norm_nonneg _) (by positivity)
    have h3 : 0 ≤ 2 * δ * P * ∑ i, ‖S d P (a i * α)‖ ^ (s - 1) :=
      mul_nonneg (by positivity) (hpos _)
    linarith
  · have hb : ‖e (-(α * n)) - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_e, norm_one]; norm_num
    have h1 : ‖S d P (a i₀ * α)‖ ^ s ≤ δ * P * ∑ i, ‖S d P (a i * α)‖ ^ (s - 1) := by
      rw [← mul_pow_sub_one (by omega : s ≠ 0)]
      exact mul_le_mul (not_le.1 hm).le (hsum _) (by positivity) (by positivity)
    have h2 := mul_le_mul hb (hprod.trans h1) (norm_nonneg _) (by norm_num)
    have h3 : 0 ≤ 2 * Real.pi * K * η * ∑ i, ‖S d P (a i * α)‖ ^ s :=
      mul_nonneg (by have := Real.pi_pos; positivity) (hpos _)
    linarith

/-- The number of multiples of `M` of absolute value at most `H`. -/
private lemma nearZeros_le {s : ℕ} (a : Fin s → ℤ) (d M H P : ℕ) (hM : 1 ≤ M) (B : ℝ)
    (hB : ∀ n : ℤ, (M : ℤ) ∣ n → |n| ≤ H → (#{t ∈ box s P | diag a d t = n} : ℝ) ≤ B) :
    (nearZeros a d M H P : ℝ) ≤ (2 * (H / M : ℕ) + 1) * B := by
  classical
  have hM0 : (0 : ℤ) < M := by exact_mod_cast hM
  let W : Finset ℤ := (Icc (-((H / M : ℕ) : ℤ)) ((H / M : ℕ) : ℤ)).image fun k => (M : ℤ) * k
  have hW : #W ≤ 2 * (H / M) + 1 := by
    refine card_image_le.trans ?_
    rw [Int.card_Icc]
    omega
  have hWn : ∀ n ∈ W, (M : ℤ) ∣ n ∧ |n| ≤ H := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hn
    refine ⟨dvd_mul_right _ _, ?_⟩
    rw [abs_mul, abs_of_pos hM0]
    calc (M : ℤ) * |k| ≤ M * ((H / M : ℕ) : ℤ) :=
          mul_le_mul_of_nonneg_left (abs_le.2 (mem_Icc.1 hk)) hM0.le
      _ ≤ H := by exact_mod_cast Nat.mul_div_le H M
  have hmaps : ∀ t ∈ ({t ∈ box s P | (M : ℤ) ∣ diag a d t ∧ |diag a d t| ≤ H} : Finset _),
      diag a d t ∈ W := by
    intro t ht
    obtain ⟨-, ⟨k, hk⟩, h2⟩ := mem_filter.1 ht
    refine mem_image.2 ⟨k, ?_, hk.symm⟩
    rw [hk, abs_mul, abs_of_pos hM0, mul_comm] at h2
    rw [mem_Icc, ← abs_le]
    push_cast
    exact (Int.le_ediv_iff_mul_le hM0).2 h2
  have h0 : 0 ≤ B := (Nat.cast_nonneg _).trans (hB 0 (dvd_zero _) (by simp))
  have h1 : (nearZeros a d M H P : ℝ) ≤ ∑ n ∈ W, (#{t ∈ box s P | diag a d t = n} : ℝ) := by
    rw [nearZeros, card_eq_sum_card_fiberwise hmaps]
    push_cast
    refine sum_le_sum fun n _ => ?_
    exact_mod_cast card_le_card fun t ht => by
      simp only [mem_filter] at ht ⊢
      exact ⟨ht.1.1, ht.2⟩
  refine h1.trans ((sum_le_card_nsmul _ _ B fun n hn => hB n (hWn n hn).1 (hWn n hn).2).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hW) h0

end CompareAux

open CompareAux in
/-- Comparison of the number of zeros with the average number of representations of the multiples
of `M` up to `H`. -/
theorem compare (d : ℕ) (hd : 1 ≤ d) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, ∀ a : Fin s → ℤ, (∀ i, a i ≠ 0) → ∀ ε : ℝ, 0 < ε →
      ∃ K : ℕ, 1 ≤ K ∧ ∃ η : ℝ, 0 < η ∧ ∀ M : ℕ, 1 ≤ M → (∀ q, 1 ≤ q → q ≤ K → q ∣ M) →
        ∀ P H : ℕ, 1 ≤ P → (H : ℝ) ≤ η * P ^ d →
          (nearZeros a d M H P : ℝ) / (2 * (H / M : ℕ) + 1) ≤
            zeros a d P + ε * P ^ s / P ^ d := by
  obtain ⟨s₁, hs₁⟩ := moment d hd
  refine ⟨s₁ + 1, fun s hs a ha ε hε => ?_⟩
  have hs1 : 1 ≤ s := by omega
  have : Nonempty (Fin s) := ⟨⟨0, hs1⟩⟩
  obtain ⟨C₁, hC₁, hm₁⟩ := hs₁ s (by omega)
  obtain ⟨C₂, hC₂, hm₂⟩ := hs₁ (s - 1) (by omega)
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs1
  have hpi := Real.pi_pos
  have hδ : 0 < ε / (4 * s * C₂) := by positivity
  obtain ⟨K₁, hK₁, hmaj⟩ := exists_major d hd _ hδ
  set δ : ℝ := ε / (4 * s * C₂) with hδdef
  set A : ℕ := ∑ i, (a i).natAbs with hA
  have hAi : ∀ i, (a i).natAbs ≤ A := fun i =>
    single_le_sum (f := fun i => (a i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hA1 : 1 ≤ A := (Int.natAbs_pos.2 (ha ⟨0, hs1⟩)).trans_le (hAi _)
  have hK1 : 1 ≤ K₁ * A := Nat.mul_pos hK₁ hA1
  have hKR : (0 : ℝ) < (K₁ * A : ℕ) := by exact_mod_cast hK1
  have hη : 0 < ε / (4 * Real.pi * (K₁ * A : ℕ) * s * C₁) := by positivity
  refine ⟨K₁ * A, hK1, _, hη, fun M hM hKM P H hP hH => ?_⟩
  set η : ℝ := ε / (4 * Real.pi * (K₁ * A : ℕ) * s * C₁) with hηdef
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hw : (0 : ℝ) < 2 * (H / M : ℕ) + 1 := by positivity
  rw [div_le_iff₀ hw, mul_comm]
  refine nearZeros_le a d M H P hM _ fun n hMn hnH => ?_
  obtain ⟨Q, hQN, hQ⟩ := Nat.exists_infinite_primes (A * P ^ d + H + P ^ d + A + 1)
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ.pos
  have hQd : P ^ d ≤ Q := by
    have := Nat.zero_le (A * P ^ d)
    omega
  have hbig : ∀ k : ℤ, |k| ≤ H → ∀ t ∈ box s P, |diag a d t - k| < Q := by
    intro k hk t ht
    have h1 := abs_diag_le a d P t ht
    rw [← hA] at h1
    have h2 : ((A * P ^ d + H + P ^ d + A + 1 : ℕ) : ℤ) ≤ Q := by exact_mod_cast hQN
    have h3 := abs_sub (diag a d t) k
    push_cast at h1 h2
    have h4 : (0 : ℤ) ≤ (P : ℤ) ^ d := by positivity
    linarith [Int.natCast_nonneg A]
  have hndvd : ∀ i, ¬ (Q : ℤ) ∣ a i := by
    intro i h
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 (ha i)) (Int.natCast_dvd.1 h)
    have := hAi i
    omega
  have e1 := count_eq a d P Q n (hbig n hnH)
  have e0 := count_eq a d P Q 0 (hbig 0 (by simp))
  have hdiff : (Q : ℂ) * ((#{t ∈ box s P | diag a d t = n} : ℂ) - zeros a d P) =
      ∑ j ∈ range Q, (e (-((j : ℝ) / Q * n)) - 1) * ∏ i, S d P (a i * ((j : ℝ) / Q)) := by
    rw [mul_sub, e1, zeros, e0, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp [e_zero, sub_mul]
  have hswap : ∀ k : ℕ, ∑ j ∈ range Q, ∑ i, ‖S d P (a i * ((j : ℝ) / Q))‖ ^ k =
      s * ∑ j ∈ range Q, ‖S d P ((j : ℝ) / Q)‖ ^ k := by
    intro k
    rw [sum_comm, sum_congr rfl fun i _ => moment_mul d P Q k hQ (a i) (hndvd i)]
    simp
  have hnorm : (Q : ℝ) * |(#{t ∈ box s P | diag a d t = n} : ℝ) - zeros a d P| ≤
      Q * (ε * P ^ s / P ^ d) := by
    have h1 : ‖(Q : ℂ) * ((#{t ∈ box s P | diag a d t = n} : ℂ) - zeros a d P)‖ =
        (Q : ℝ) * |(#{t ∈ box s P | diag a d t = n} : ℝ) - zeros a d P| := by
      rw [norm_mul, Complex.norm_natCast, ← Real.norm_eq_abs, ← Complex.norm_real]
      push_cast
      rfl
    rw [← h1, hdiff]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun (j : ℕ) _ => term_le hs1 ha hδ hη hP (hmaj P hP)
      (fun i => Nat.mul_le_mul_left K₁ (hAi i)) hH n hnH
      (fun q hq hqK => (Int.natCast_dvd_natCast.2 (hKM q hq hqK)).trans hMn)
      ((j : ℝ) / Q)).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hswap, hswap]
    have b1 := hm₁ P Q hP hQd
    have b2 := hm₂ P Q hP hQd
    have hPs : (P : ℝ) ^ s = P * P ^ (s - 1) := (mul_pow_sub_one (by omega) _).symm
    calc _ ≤ 2 * Real.pi * (K₁ * A : ℕ) * η * (s * (C₁ * Q * P ^ s / P ^ d)) +
          2 * δ * P * (s * (C₂ * Q * P ^ (s - 1) / P ^ d)) := by gcongr
      _ = Q * (ε * P ^ s / P ^ d) := by
        rw [hPs, hηdef, hδdef]
        field_simp
        ring
  have h2 := le_of_mul_le_mul_left hnorm hQ0
  linarith [le_abs_self ((#{t ∈ box s P | diag a d t = n} : ℝ) - zeros a d P)]

end Birch

module

public import Birch.PAdic
public import Birch.Gauss

/-!
# Zeros of diagonal forms modulo `M`, with a constant independent of `M`
-/

@[expose] public section

open Finset

namespace Birch

/-- Every zero modulo `p` that is not `0` lifts to `p ^ (k (s-1))` zeros modulo `p ^ (k+1)`, if `p`
does not divide `d` and the coefficients. -/
theorem localCount_pow_lower {s d : ℕ} (hd : 1 ≤ d) (a : Fin s → ℤ) (p : ℕ) [Fact p.Prime]
    (hdp : d < p) (hpa : ∀ i, ¬ (p : ℤ) ∣ a i) (k : ℕ) :
    (localCount a d p - 1) * p ^ (k * (s - 1)) ≤ localCount a d (p ^ (k + 1)) := by
  classical
  have hpp : p.Prime := Fact.out
  have hpI : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hpp
  let Z := {r : Fin s → ZMod p // ∑ i, (a i : ZMod p) * r i ^ d = 0}
  let R := {r : Z // r ≠ ⟨0, by simp [zero_pow (show d ≠ 0 by omega)]⟩}
  let A : R → Type := fun r => {t : Fin s → ZMod (p ^ (k + 1)) //
    ∑ i, (a i : ZMod (p ^ (k + 1))) * t i ^ d = 0 ∧
      ∀ i, ∃ u : ℤ, (u : ZMod (p ^ (k + 1))) = t i ∧ (p : ℤ) ∣ u - ((r.1.1 i).val : ℤ)}
  have hR : Nat.card R = localCount a d p - 1 := by
    rw [localCount, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Nat.card_eq_fintype_card]
  have hA : ∀ r : R, p ^ (k * (s - 1)) ≤ Nat.card (A r) := by
    intro r
    have hr0 : r.1.1 ≠ 0 := fun h => r.2 (Subtype.ext h)
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hr0
    have hc : ∀ i, (((r.1.1 i).val : ℤ) : ZMod p) = r.1.1 i := fun i => by simp
    have h := hensel_count p hd a (fun i => ((r.1.1 i).val : ℤ)) i₀ 0 (k + 1) (by omega)
      (by
        rw [mul_zero, zero_add, pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simpa using r.1.2)
      (by
        rw [zero_add, pow_one]
        intro hdiv
        rcases hpI.dvd_or_dvd hdiv with h | h
        · rcases hpI.dvd_or_dvd h with h | h
          · exact absurd (Nat.le_of_dvd hd (Int.natCast_dvd_natCast.1 h)) (by omega)
          · exact hpa _ h
        · have h' := hpI.dvd_of_dvd_pow h
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hc] at h'
          exact hi₀ h')
    rwa [mul_zero, zero_add, Nat.add_sub_cancel] at h
  let f : (Σ r : R, A r) → {t : Fin s → ZMod (p ^ (k + 1)) //
      ∑ i, (a i : ZMod (p ^ (k + 1))) * t i ^ d = 0} := fun x => ⟨x.2.1, x.2.2.1⟩
  have hred : ∀ x : (Σ r : R, A r), ∀ i,
      ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p) (x.2.1 i) = x.1.1.1 i := by
    intro x i
    obtain ⟨u, hu, hd⟩ := x.2.2.2 i
    rw [← hu, map_intCast, ← sub_eq_zero]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
    simpa using hd
  have hf : Function.Injective f := by
    intro x y hxy
    have h1 : x.2.1 = y.2.1 := congrArg Subtype.val hxy
    have h2 : x.1 = y.1 := by
      refine Subtype.ext (Subtype.ext (funext fun i => ?_))
      rw [← hred x i, ← hred y i, h1]
    obtain ⟨r, t⟩ := x
    obtain ⟨r', t'⟩ := y
    obtain rfl : r = r' := h2
    exact congrArg (Sigma.mk r) (Subtype.ext h1)
  calc (localCount a d p - 1) * p ^ (k * (s - 1)) = ∑ _r : R, p ^ (k * (s - 1)) := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hR, smul_eq_mul]
    _ ≤ ∑ r : R, Nat.card (A r) := Finset.sum_le_sum fun r _ => hA r
    _ = Nat.card (Σ r : R, A r) := Nat.card_sigma.symm
    _ ≤ localCount a d (p ^ (k + 1)) := Nat.card_le_card_of_injective f hf

/-- There is at least one zero modulo `M`, the zero vector. -/
theorem one_le_localCount {s d : ℕ} (hd : 1 ≤ d) (a : Fin s → ℤ) (M : ℕ) [NeZero M] :
    1 ≤ localCount a d M := by
  have : Nonempty {r : Fin s → ZMod M // ∑ i, (a i : ZMod M) * r i ^ d = 0} :=
    ⟨⟨0, by simp [zero_pow (show d ≠ 0 by omega)]⟩⟩
  exact Nat.card_pos

/-- For a large prime `p` that divides no coefficient, the number of zeros modulo `p ^ m` is at
least `(1 - 1/p²) p ^ (m (s-1))`. -/
theorem local_lower_good (d : ℕ) (hd : 1 ≤ d) (s : ℕ) (hs : 8 ≤ s) (a : Fin s → ℤ) (p : ℕ)
    [Fact p.Prime] (hp : d ^ s + 1 ≤ p) (hpa : ∀ i, ¬ (p : ℤ) ∣ a i) (m : ℕ) :
    (1 - 1 / (p : ℝ) ^ 2) * ((p : ℝ) ^ m) ^ s ≤ (p : ℝ) ^ m * localCount a d (p ^ m) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rcases m with _ | k
  · have h1 : (1 : ℝ) ≤ localCount a d (p ^ 0) := by
      exact_mod_cast one_le_localCount hd a (p ^ 0)
    have h2 : 0 ≤ 1 / (p : ℝ) ^ 2 := by positivity
    simp only [pow_zero, one_pow, mul_one, one_mul] at h1 ⊢
    linarith
  · have hdp : d < p := lt_of_le_of_lt (Nat.le_self_pow (n := s) (by omega) d) (by omega)
    have h1 := localCount_pow_lower hd a p hdp hpa k
    have h2 := le_mul_localCount_sub_one hd hs hp a hpa
    have h3 : ((localCount a d p : ℝ) - 1) * (p : ℝ) ^ (k * (s - 1)) ≤
        localCount a d (p ^ (k + 1)) := by
      have h4 := one_le_localCount hd a p
      rw [← Nat.cast_one, ← Nat.cast_sub h4]
      exact_mod_cast h1
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h3
    calc (1 - 1 / (p : ℝ) ^ 2) * ((p : ℝ) ^ (k + 1)) ^ (t + 1)
        = ((1 - 1 / (p : ℝ) ^ 2) * (p : ℝ) ^ (t + 1)) * ((p : ℝ) ^ k * (p : ℝ) ^ (k * t)) := by
          ring
      _ ≤ (p * ((localCount a d p : ℝ) - 1)) * ((p : ℝ) ^ k * (p : ℝ) ^ (k * t)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (p : ℝ) ^ (k + 1) * (((localCount a d p : ℝ) - 1) * (p : ℝ) ^ (k * t)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- Zeros modulo coprime `M` and `N` combine to zeros modulo `M N`. -/
theorem localCount_mul_le {s : ℕ} (a : Fin s → ℤ) (d : ℕ) {M N : ℕ} [NeZero M] [NeZero N]
    (h : M.Coprime N) : localCount a d M * localCount a d N ≤ localCount a d (M * N) := by
  let e := ZMod.chineseRemainder h
  rw [localCount, localCount, ← Nat.card_prod]
  have : NeZero (M * N) := ⟨mul_ne_zero (NeZero.ne M) (NeZero.ne N)⟩
  let f : {r : Fin s → ZMod M // ∑ i, (a i : ZMod M) * r i ^ d = 0} ×
      {r : Fin s → ZMod N // ∑ i, (a i : ZMod N) * r i ^ d = 0} →
      {r : Fin s → ZMod (M * N) // ∑ i, (a i : ZMod (M * N)) * r i ^ d = 0} := fun x =>
    ⟨fun i => e.symm (x.1.1 i, x.2.1 i), by
      apply e.injective
      rw [map_zero, map_sum]
      simp only [map_mul, map_pow, map_intCast, RingEquiv.apply_symm_apply]
      refine Prod.ext ?_ ?_
      · simpa [Prod.fst_sum] using x.1.2
      · simpa [Prod.snd_sum] using x.2.2⟩
  refine Nat.card_le_card_of_injective f fun x y hxy => ?_
  have h1 : ∀ i, (x.1.1 i, x.2.1 i) = (y.1.1 i, y.2.1 i) := fun i =>
    e.symm.injective (congrFun (congrArg Subtype.val hxy) i)
  exact Prod.ext (Subtype.ext (funext fun i => congrArg Prod.fst (h1 i)))
    (Subtype.ext (funext fun i => congrArg Prod.snd (h1 i)))

/-- Lower bounds at the prime powers multiply to a lower bound for every modulus. -/
theorem localCount_lower_of_primePow {s : ℕ} (a : Fin s → ℤ) {d : ℕ} (hd : 1 ≤ d) (w : ℕ → ℝ)
    (hw : ∀ p, 0 < w p) (h : ∀ p : ℕ, p.Prime → ∀ m : ℕ,
      w p * ((p : ℝ) ^ m) ^ s ≤ (p : ℝ) ^ m * localCount a d (p ^ m)) (M : ℕ) :
    1 ≤ M → (∏ p ∈ M.primeFactors, w p) * (M : ℝ) ^ s ≤ M * localCount a d M := by
  induction M using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro _
    rw [Nat.primeFactors_prime_pow hn.ne' hp, Finset.prod_singleton]
    exact_mod_cast h p hp n
  | zero => intro h0; omega
  | one =>
    intro _
    have : (1 : ℝ) ≤ localCount a d 1 := by exact_mod_cast one_le_localCount hd a 1
    simpa using this
  | coprime M N hM hN hMN ihM ihN =>
    intro _
    have : NeZero M := ⟨by omega⟩
    have : NeZero N := ⟨by omega⟩
    have h1 : (localCount a d M : ℝ) * localCount a d N ≤ localCount a d (M * N) := by
      exact_mod_cast localCount_mul_le a d hMN
    rw [hMN.primeFactors_mul, Finset.prod_union hMN.disjoint_primeFactors, Nat.cast_mul]
    calc _ = ((∏ p ∈ M.primeFactors, w p) * (M : ℝ) ^ s) *
          ((∏ p ∈ N.primeFactors, w p) * (N : ℝ) ^ s) := by ring
      _ ≤ (M * localCount a d M) * (N * localCount a d N) := by
          refine mul_le_mul (ihM (by omega)) (ihN (by omega)) ?_ (by positivity)
          exact mul_nonneg (Finset.prod_nonneg fun p _ => (hw p).le) (by positivity)
      _ = (M * N : ℝ) * (localCount a d M * localCount a d N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The products `∏ (1 - 1/n²)` over finite sets of integers `n ≥ 2` are at least `1/2`. -/
theorem half_le_prod (F : Finset ℕ) (hF : ∀ n ∈ F, 2 ≤ n) :
    (1 / 2 : ℝ) ≤ ∏ n ∈ F, (1 - 1 / (n : ℝ) ^ 2) := by
  have h1 : ∀ N : ℕ, ∏ n ∈ Finset.Ico 2 (N + 2), (1 - 1 / (n : ℝ) ^ 2) =
      ((N : ℝ) + 2) / (2 * (N + 1)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show N + 1 + 2 = (N + 2) + 1 by ring, Finset.prod_Ico_succ_top (by omega), ih]
      push_cast
      have h2 : (N : ℝ) + 1 ≠ 0 := by positivity
      have h3 : (N : ℝ) + 2 ≠ 0 := by positivity
      have h4 : (N : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp
      ring
  have h2 : F ⊆ Finset.Ico 2 (F.sup id + 2) := fun n hn => by
    have := Finset.le_sup (f := id) hn
    simp only [id] at this
    exact Finset.mem_Ico.2 ⟨hF n hn, by omega⟩
  have h3 : ∀ n ∈ Finset.Ico 2 (F.sup id + 2), 0 ≤ 1 - 1 / (n : ℝ) ^ 2 := fun n hn => by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := Finset.mem_Ico.1 hn; omega)
    rw [sub_nonneg]
    exact div_le_one_of_le₀ (one_le_pow₀ this) (by positivity)
  refine le_trans ?_ (Finset.prod_le_prod_of_subset_of_le_one₀ h2 h3 fun n _ _ => ?_)
  · rw [h1, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  · have : 0 ≤ 1 / (n : ℝ) ^ 2 := by positivity
    linarith

/-- A diagonal form in sufficiently many variables has at least `c M ^ (s-1)` zeros modulo `M`,
with `c > 0` independent of `M`. -/
theorem exists_local_lower (d : ℕ) (hd : 1 ≤ d) :
    ∃ s₁ : ℕ, ∀ s ≥ s₁, ∀ a : Fin s → ℤ, (∀ i, a i ≠ 0) →
      ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 1 ≤ M → c * (M : ℝ) ^ s ≤ M * localCount a d M := by
  classical
  refine ⟨max 8 (d * (2 * d ^ 3 + d + 1)), fun s hs a ha => ?_⟩
  have hs8 : 8 ≤ s := (le_max_left _ _).trans hs
  have hsd : d * (2 * d ^ 3 + d + 1) ≤ s := (le_max_right _ _).trans hs
  -- the primes below `L` are treated one by one
  obtain ⟨L, hL⟩ : ∃ L, L = d ^ s + 1 + ∑ i, (a i).natAbs := ⟨_, rfl⟩
  have hbad : ∀ p : ℕ, ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ (p.Prime → ∀ m : ℕ,
      c * ((p : ℝ) ^ m) ^ s ≤ (p : ℝ) ^ m * localCount a d (p ^ m)) := by
    intro p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      obtain ⟨c, hc, h⟩ := local_lower_prime d hd p s hsd a ha
      exact ⟨min c 1, lt_min hc one_pos, min_le_right _ _, fun _ m =>
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (h m)⟩
    · exact ⟨1, one_pos, le_rfl, fun h => absurd h hp⟩
  choose v hv0 hv1 hv using hbad
  let w : ℕ → ℝ := fun p => if p < L then v p else 1 - 1 / (p : ℝ) ^ 2
  have hL2 : 2 ≤ L := by
    have := Nat.one_le_pow s d hd
    omega
  have hw0 : ∀ p, 0 < w p := by
    intro p
    by_cases hp : p < L
    · simpa [w, hp] using hv0 p
    · have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hL2.trans (not_lt.1 hp)
      simp only [w, hp, ite_false]
      rw [sub_pos, div_lt_one (by positivity)]
      nlinarith
  have hw : ∀ p : ℕ, p.Prime → ∀ m : ℕ,
      w p * ((p : ℝ) ^ m) ^ s ≤ (p : ℝ) ^ m * localCount a d (p ^ m) := by
    intro p hp m
    by_cases hpL : p < L
    · simpa only [w, hpL, ite_true] using hv p hp m
    · have : Fact p.Prime := ⟨hp⟩
      simp only [w, hpL, ite_false]
      refine local_lower_good d hd s hs8 a p (by omega) (fun i hi => ?_) m
      have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 (ha i)) (Int.natCast_dvd.1 hi)
      have h2 : (a i).natAbs ≤ ∑ j, (a j).natAbs := Finset.single_le_sum
        (f := fun i => (a i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
  refine ⟨(∏ p ∈ range L, v p) * (1 / 2), mul_pos (Finset.prod_pos fun p _ => hv0 p) (by norm_num),
    fun M hM => ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (localCount_lower_of_primePow a hd w hw0 hw M hM)
  rw [← Finset.prod_filter_mul_prod_filter_not M.primeFactors (· < L)]
  refine mul_le_mul ?_ ?_ (by norm_num) (Finset.prod_nonneg fun p _ => (hw0 p).le)
  · rw [Finset.prod_congr rfl fun p hp => show w p = v p by
      exact ite_eq_left (Finset.mem_filter.1 hp).2]
    exact Finset.prod_le_prod_of_subset_of_le_one₀
      (fun p hp => Finset.mem_range.2 (Finset.mem_filter.1 hp).2) (fun p _ => (hv0 p).le)
      fun p _ _ => hv1 p
  · rw [Finset.prod_congr rfl fun p hp => show w p = 1 - 1 / (p : ℝ) ^ 2 by
      exact ite_eq_right (Finset.mem_filter.1 hp).2]
    exact half_le_prod _ fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).two_le

end Birch

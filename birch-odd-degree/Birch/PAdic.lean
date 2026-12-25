module

public import Birch.Defs

/-!
# Zeros of diagonal forms modulo prime powers

Every diagonal form in sufficiently many variables has a nontrivial `p`-adic zero, and near such a
zero there are many zeros modulo every power of `p`.
-/

@[expose] public section

open Finset

namespace Birch

/-- An integer that approximates a `p`-adic integer modulo `p ^ n`. -/
private theorem exists_int_approx (p : ℕ) [Fact p.Prime] (n : ℕ) (z : ℤ_[p]) :
    ∃ r : ℤ, (r : ZMod (p ^ n)) = PadicInt.toZModPow n z ∧ (p : ℤ_[p]) ^ n ∣ z - r := by
  obtain ⟨r, hr⟩ := ZMod.intCast_surjective (PadicInt.toZModPow n z)
  refine ⟨r, hr, ?_⟩
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    map_intCast, hr, sub_self]

private theorem norm_lt_one_of_dvd {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) {x : ℤ_[p]}
    (h : (p : ℤ_[p]) ^ n ∣ x) : ‖x‖ < 1 := by
  obtain ⟨y, rfl⟩ := (dvd_pow_self (p : ℤ_[p]) hn).trans h
  rw [mul_comm]
  exact PadicInt.norm_lt_one_mul (PadicInt.mem_nonunits.1 PadicInt.p_nonunit)

/-- Hensel's lemma in one coordinate: a zero modulo `p ^ (2γ+1)` whose derivative in the coordinate
`i₀` is not divisible by `p ^ (γ+1)` becomes an exact zero after a change of that coordinate by a
multiple of `p`. -/
private theorem lift_coord {ι : Type*} [DecidableEq ι] (p : ℕ) [Fact p.Prime] {d : ℕ}
    (I : Finset ι) (a t : ι → ℤ) {i₀ : ι} (hi : i₀ ∈ I) (γ : ℕ)
    (h0 : (p : ℤ) ^ (2 * γ + 1) ∣ ∑ i ∈ I, a i * t i ^ d)
    (h1 : ¬ (p : ℤ) ^ (γ + 1) ∣ d * a i₀ * t i₀ ^ (d - 1)) :
    ∃ z : ℤ_[p], ‖z - t i₀‖ < 1 ∧
      (a i₀ : ℤ_[p]) * z ^ d + ∑ i ∈ I.erase i₀, (a i : ℤ_[p]) * (t i : ℤ_[p]) ^ d = 0 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hsum := Finset.add_sum_erase I (fun i => a i * t i ^ d) hi
  let F : Polynomial ℤ_[p] := Polynomial.C (a i₀ : ℤ_[p]) * Polynomial.X ^ d +
    Polynomial.C (∑ i ∈ I.erase i₀, (a i : ℤ_[p]) * (t i : ℤ_[p]) ^ d)
  have hF (z : ℤ_[p]) : F.aeval z =
      (a i₀ : ℤ_[p]) * z ^ d + ∑ i ∈ I.erase i₀, (a i : ℤ_[p]) * (t i : ℤ_[p]) ^ d := by
    simp only [F, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply]
  have hF' (z : ℤ_[p]) : F.derivative.aeval z = d * (a i₀ : ℤ_[p]) * z ^ (d - 1) := by
    simp only [F, Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_C_mul,
      Polynomial.derivative_X_pow, add_zero, map_mul, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  have e0 : F.aeval (t i₀ : ℤ_[p]) = ((∑ i ∈ I, a i * t i ^ d : ℤ) : ℤ_[p]) := by
    rw [hF, ← hsum]; push_cast; rfl
  have e1 : F.derivative.aeval (t i₀ : ℤ_[p]) =
      ((d * a i₀ * t i₀ ^ (d - 1) : ℤ) : ℤ_[p]) := by
    rw [hF']; push_cast; rfl
  have n0 : ‖F.aeval (t i₀ : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(2 * γ + 1 : ℕ) : ℤ) := by
    rw [e0]; exact PadicInt.norm_int_le_pow_iff_dvd.2 h0
  have n1 : (p : ℝ) ^ (-γ : ℤ) ≤ ‖F.derivative.aeval (t i₀ : ℤ_[p])‖ := by
    rw [e1]
    by_contra hlt
    refine h1 (PadicInt.norm_int_le_pow_iff_dvd.1 ?_)
    rw [PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]
    have : (-((γ + 1 : ℕ) : ℤ) + 1) = -γ := by push_cast; ring
    rw [this]
    exact not_le.1 hlt
  have key : ‖F.aeval (t i₀ : ℤ_[p])‖ < ‖F.derivative.aeval (t i₀ : ℤ_[p])‖ ^ 2 := by
    calc _ ≤ _ := n0
      _ < (p : ℝ) ^ (-γ + -γ : ℤ) := zpow_lt_zpow_right₀ hp1 (by push_cast; linarith)
      _ = ((p : ℝ) ^ (-γ : ℤ)) ^ 2 := by rw [zpow_add₀ (by positivity), sq]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) n1 2
  obtain ⟨z, hz, hz1, -⟩ := hensels_lemma key
  exact ⟨z, hz1.trans_le (PadicInt.norm_le_one _), by rw [← hF, hz]⟩

/-- A diagonal form in `2d³ + d + 1` variables has a zero modulo `p ^ (2v+1)`, where `v` is the
exponent of `p` in `d`, with a coordinate that is not divisible by `p`. -/
private theorem exists_unit_zero_mod {ι : Type*} [DecidableEq ι] (p : ℕ) [hp : Fact p.Prime]
    {d : ℕ} (hd : 1 ≤ d) (I : Finset ι) (u : ι → ℤ) (hI : 2 * d ^ 3 + d + 1 ≤ #I) :
    ∃ y : ι → ℤ, ∃ i₀ ∈ I, ¬ (p : ℤ) ∣ y i₀ ∧
      (p : ℤ) ^ (2 * multiplicity p d + 1) ∣ ∑ i ∈ I, u i * y i ^ d := by
  by_cases hpd : p ∣ d
  · have h1 : p ^ multiplicity p d ≤ d := Nat.le_of_dvd hd (pow_multiplicity_dvd _ _)
    have h2 : p ≤ d := Nat.le_of_dvd hd hpd
    have h3 : p ^ (2 * multiplicity p d + 1) ≤ d ^ 3 := by
      calc p ^ (2 * multiplicity p d + 1)
          = p ^ multiplicity p d * p ^ multiplicity p d * p := by ring
        _ ≤ d * d * d := by gcongr
        _ = d ^ 3 := by ring
    obtain ⟨J, hJI, hJ, hdvd⟩ := Int.erdos_ginzburg_ziv (n := p ^ (2 * multiplicity p d + 1))
      (s := I) u (by omega)
    have hJ0 : 0 < #J := hJ ▸ pow_pos hp.out.pos _
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.1 hJ0
    refine ⟨fun i => if i ∈ J then 1 else 0, i₀, hJI hi₀, ?_, ?_⟩
    · simp only [hi₀, ite_true]
      exact fun h => hp.out.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)
    · have : ∑ i ∈ I, u i * (if i ∈ J then 1 else 0) ^ d = ∑ i ∈ J, u i := by
        rw [← Finset.inter_eq_right.2 hJI, ← Finset.sum_ite_mem, Finset.inter_eq_right.2 hJI]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs
        · simp
        · simp [Nat.one_le_iff_ne_zero.1 hd]
      rw [this]
      exact_mod_cast hdvd
  · classical
    let f : MvPolynomial I (ZMod p) :=
      ∑ i : I, MvPolynomial.C (u i : ZMod p) * MvPolynomial.X i ^ d
    have hev (x : I → ZMod p) : MvPolynomial.eval x f = ∑ i : I, (u i : ZMod p) * x i ^ d := by
      simp [f, map_sum]
    have hdeg : f.totalDegree < Fintype.card I := by
      have : f.totalDegree ≤ d := by
        refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, zero_add]
      rw [Fintype.card_coe]
      omega
    have hdiv := char_dvd_card_solutions p hdeg
    let zero_sol : {x : I → ZMod p // MvPolynomial.eval x f = 0} :=
      ⟨0, by rw [hev]; simp [Nat.one_le_iff_ne_zero.1 hd]⟩
    obtain ⟨⟨x, hx⟩, hx0⟩ := Fintype.exists_ne_of_one_lt_card (hp.out.one_lt.trans_le <|
      Nat.le_of_dvd (Fintype.card_pos_iff.2 ⟨zero_sol⟩) hdiv) zero_sol
    rw [← Subtype.coe_ne_coe, Function.ne_iff] at hx0
    obtain ⟨i₀, hi₀⟩ := hx0
    choose g hg using fun c : ZMod p => ZMod.intCast_surjective c
    refine ⟨fun i => if h : i ∈ I then g (x ⟨i, h⟩) else 0, i₀, i₀.2, ?_, ?_⟩
    · beta_reduce
      rw [dite_eq_left i₀.2, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hg]
      exact hi₀
    · rw [multiplicity_eq_zero_of_not_dvd hpd, mul_zero, zero_add, pow_one,
        ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← Finset.sum_coe_sort, Int.cast_sum, ← hx, hev]
      refine Finset.sum_congr rfl fun i _ => ?_
      beta_reduce
      rw [dite_eq_left i.2]
      push_cast
      rw [hg]

/-- Hensel's lemma in counting form: a zero modulo `p ^ (2γ+1)` at which one partial derivative is
not divisible by `p ^ (γ+1)` lifts to `p ^ ((m-2γ-1)(s-1))` zeros modulo `p ^ m` that agree with
it modulo `p`. -/
theorem hensel_count (p : ℕ) [Fact p.Prime] {s d : ℕ} (hd : 1 ≤ d) (a r : Fin s → ℤ) (i₀ : Fin s)
    (γ m : ℕ) (hm : 2 * γ + 1 ≤ m) (h0 : (p : ℤ) ^ (2 * γ + 1) ∣ ∑ i, a i * r i ^ d)
    (h1 : ¬ (p : ℤ) ^ (γ + 1) ∣ d * a i₀ * r i₀ ^ (d - 1)) :
    p ^ ((m - (2 * γ + 1)) * (s - 1)) ≤
      Nat.card {t : Fin s → ZMod (p ^ m) // ∑ i, (a i : ZMod (p ^ m)) * t i ^ d = 0 ∧
        ∀ i, ∃ u : ℤ, (u : ZMod (p ^ m)) = t i ∧ (p : ℤ) ∣ u - r i} := by
  classical
  have _ := hd
  have hp : p.Prime := Fact.out
  have hm0 : m ≠ 0 := by omega
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hpm : p ^ m = p ^ (2 * γ + 1) * p ^ (m - (2 * γ + 1)) := by
    rw [← pow_add]; congr 1; omega
  let W := {i : Fin s // ¬ i = i₀} → Fin (p ^ (m - (2 * γ + 1)))
  let T : W → Fin s → ℤ := fun w i =>
    if h : i = i₀ then r i else r i + (p : ℤ) ^ (2 * γ + 1) * ((w ⟨i, h⟩ : ℕ) : ℤ)
  have hTi (w : W) : T w i₀ = r i₀ := dite_eq_left rfl
  have hTj (w : W) (i : Fin s) (h : ¬ i = i₀) :
      T w i = r i + (p : ℤ) ^ (2 * γ + 1) * ((w ⟨i, h⟩ : ℕ) : ℤ) := dite_eq_right h
  have hTr (w : W) (i : Fin s) : (p : ℤ) ^ (2 * γ + 1) ∣ T w i - r i := by
    by_cases h : i = i₀
    · subst h; rw [hTi, sub_self]; exact dvd_zero _
    · rw [hTj w i h, add_sub_cancel_left]; exact dvd_mul_right _ _
  have hT0 (w : W) : (p : ℤ) ^ (2 * γ + 1) ∣ ∑ i, a i * T w i ^ d := by
    have : (p : ℤ) ^ (2 * γ + 1) ∣ ∑ i, a i * T w i ^ d - ∑ i, a i * r i ^ d := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun i _ => ?_
      rw [← mul_sub]
      exact ((hTr w i).trans (sub_dvd_pow_sub_pow _ _ _)).mul_left _
    exact (dvd_iff_dvd_of_dvd_sub this).2 h0
  choose z hz1 hz0 using fun w : W =>
    lift_coord p Finset.univ a (T w) (Finset.mem_univ i₀) γ (hT0 w) (by rw [hTi]; exact h1)
  let g : W → Fin s → ZMod (p ^ m) := fun w i =>
    if i = i₀ then PadicInt.toZModPow m (z w) else (T w i : ZMod (p ^ m))
  have hg (w : W) : ∑ i, (a i : ZMod (p ^ m)) * g w i ^ d = 0 ∧
      ∀ i, ∃ u : ℤ, (u : ZMod (p ^ m)) = g w i ∧ (p : ℤ) ∣ u - r i := by
    constructor
    · have := congrArg (PadicInt.toZModPow m) (hz0 w)
      simp only [map_add, map_mul, map_pow, map_sum, map_intCast, map_zero] at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ← this]
      congr 1
      · simp only [g, ite_true]
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp only [g, ite_eq_right (Finset.ne_of_mem_erase hi)]
    · intro i
      by_cases h : i = i₀
      · subst h
        obtain ⟨u, hu, hdvd⟩ := exists_int_approx p m (z w)
        refine ⟨u, by simp only [g, ite_true, hu], ?_⟩
        rw [← PadicInt.norm_int_lt_one_iff_dvd]
        have h2 := norm_lt_one_of_dvd hm0 hdvd
        have h3 := hz1 w
        rw [hTi] at h3
        rw [← norm_neg] at h2
        have := PadicInt.norm_lt_one_add h2 h3
        convert this using 2
        push_cast
        ring
      · exact ⟨T w i, by simp only [g, ite_eq_right h],
          (dvd_pow_self (p : ℤ) (by omega)).trans (hTr w i)⟩
  have hinj : Function.Injective (fun w : W => (⟨g w, hg w⟩ :
      {t : Fin s → ZMod (p ^ m) // ∑ i, (a i : ZMod (p ^ m)) * t i ^ d = 0 ∧
        ∀ i, ∃ u : ℤ, (u : ZMod (p ^ m)) = t i ∧ (p : ℤ) ∣ u - r i})) := by
    intro w w' hww
    funext ⟨i, hi⟩
    have h2 : g w i = g w' i := congrFun (congrArg Subtype.val hww) i
    simp only [g, ite_eq_right hi] at h2
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, hTj w i hi, hTj w' i hi, add_sub_add_left_eq_sub,
      ← mul_sub, hpm, Nat.cast_mul, Nat.cast_pow p (2 * γ + 1)] at h2
    have h3 := Int.dvd_of_mul_dvd_mul_left
      (pow_ne_zero _ (Int.natCast_ne_zero.2 hp.ne_zero)) h2
    exact Fin.ext ((Nat.modEq_iff_dvd.2 h3).eq_of_lt_of_lt (w _).2 (w' _).2)
  have hcard : Nat.card W = p ^ ((m - (2 * γ + 1)) * (s - 1)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_fin, pow_mul]
  rw [← hcard]
  exact Nat.card_le_card_of_injective _ hinj

/-- A diagonal form of degree `d` in at least `d (2d³ + d + 1)` variables has a nontrivial zero in
the `p`-adic integers, for every prime `p`. -/
theorem exists_padic_zero (d : ℕ) (hd : 1 ≤ d) (p : ℕ) [Fact p.Prime] (s : ℕ)
    (hs : d * (2 * d ^ 3 + d + 1) ≤ s) (a : Fin s → ℤ) (ha : ∀ i, a i ≠ 0) :
    ∃ z : Fin s → ℤ_[p], z ≠ 0 ∧ ∑ i, (a i : ℤ_[p]) * z i ^ d = 0 := by
  classical
  have hp : p.Prime := Fact.out
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hd0 : d ≠ 0 := by omega
  have hdec (i : Fin s) : ∃ (v : ℕ) (u : ℤ), a i = (p : ℤ) ^ v * u ∧ ¬ (p : ℤ) ∣ u := by
    have hfin : FiniteMultiplicity (p : ℤ) (a i) :=
      Int.finiteMultiplicity_iff.2 ⟨by simpa using hp.one_lt.ne', ha i⟩
    obtain ⟨c, hc⟩ := hfin.exists_eq_pow_mul_and_not_dvd
    exact ⟨_, c, hc⟩
  choose v u hau hu using hdec
  obtain ⟨e, -, he⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := (Finset.univ : Finset (Fin s))) (t := Finset.range d) (f := fun i => v i % d)
    (n := 2 * d ^ 3 + d + 1) (fun i _ => Finset.mem_range.2 (Nat.mod_lt _ (by omega)))
    (Finset.nonempty_range_iff.2 hd0) (by simpa using hs)
  set I := {i ∈ (Finset.univ : Finset (Fin s)) | v i % d = e} with hIdef
  have hIe (i : Fin s) (hi : i ∈ I) : v i % d = e := (Finset.mem_filter.1 hi).2
  obtain ⟨y, i₀, hi₀, hy, hsum⟩ := exists_unit_zero_mod p hd I u he
  obtain ⟨z, hz1, hz0⟩ := lift_coord p I u y hi₀ (multiplicity p d) hsum (by
    intro h
    have h2 := hp'.pow_dvd_of_dvd_mul_right _ (fun h' => hy (hp'.dvd_of_dvd_pow h')) h
    have h3 := hp'.pow_dvd_of_dvd_mul_right _ (hu i₀) h2
    exact pow_succ_multiplicity_not_dvd hd0 (by exact_mod_cast h3))
  have hzne : z ≠ 0 := by
    rintro rfl
    rw [zero_sub, norm_neg, PadicInt.norm_int_lt_one_iff_dvd] at hz1
    exact hy hz1
  let Y : Fin s → ℤ_[p] := fun i => if i = i₀ then z else y i
  have hY : ∑ i ∈ I, (u i : ℤ_[p]) * Y i ^ d = 0 := by
    rw [← Finset.add_sum_erase _ _ hi₀, ← hz0]
    congr 1
    · simp only [Y, ite_true]
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Y, ite_eq_right (Finset.ne_of_mem_erase hi)]
  let w : ℕ := I.sup fun i => v i / d
  refine ⟨fun i => if i ∈ I then (p : ℤ_[p]) ^ (w - v i / d) * Y i else 0, ?_, ?_⟩
  · intro h
    have h2 := congrFun h i₀
    simp only [hi₀, ite_true, Y, Pi.zero_apply] at h2
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)) hzne h2
  · have hterm (i : Fin s) : (a i : ℤ_[p]) *
        (if i ∈ I then (p : ℤ_[p]) ^ (w - v i / d) * Y i else 0) ^ d =
        if i ∈ I then (p : ℤ_[p]) ^ (d * w + e) * ((u i : ℤ_[p]) * Y i ^ d) else 0 := by
      split_ifs with hi
      · have h1 : v i / d ≤ w := Finset.le_sup (f := fun i => v i / d) hi
        have h2 : d * w + e = v i + (w - v i / d) * d := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h1
          have h3 := Nat.div_add_mod (v i) d
          rw [hIe i hi] at h3
          rw [hk, Nat.add_sub_cancel_left]
          conv_rhs => rw [← h3]
          ring
        rw [h2, hau i, pow_add, pow_mul]
        push_cast
        ring
      · rw [zero_pow hd0, mul_zero]
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_ite_mem, Finset.univ_inter,
      ← Finset.mul_sum, hY, mul_zero]

/-- For every prime `p` the number of zeros modulo `p ^ m` is at least a constant times
`p ^ (m (s-1))`. -/
theorem local_lower_prime (d : ℕ) (hd : 1 ≤ d) (p : ℕ) [Fact p.Prime] (s : ℕ)
    (hs : d * (2 * d ^ 3 + d + 1) ≤ s) (a : Fin s → ℤ) (ha : ∀ i, a i ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, c * ((p : ℝ) ^ m) ^ s ≤ (p : ℝ) ^ m * localCount a d (p ^ m) := by
  classical
  have hp : p.Prime := Fact.out
  have hd0 : d ≠ 0 := by omega
  obtain ⟨z, hz, hz0⟩ := exists_padic_zero d hd p s hs a ha
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hz
  set x : ℤ_[p] := d * (a i₀ : ℤ_[p]) * z i₀ ^ (d - 1) with hx
  have hx0 : x ≠ 0 := mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hd0)
    (Int.cast_ne_zero.2 (ha i₀))) (pow_ne_zero _ hi₀)
  set γ := x.valuation with hγ
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hxγ : ¬ (p : ℤ_[p]) ^ (γ + 1) ∣ x := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, not_le,
      PadicInt.norm_eq_zpow_neg_valuation hx0]
    exact zpow_lt_zpow_right₀ hp1 (by push_cast; omega)
  choose r _ hr using fun i => exists_int_approx p (2 * γ + 1) (z i)
  have h0 : (p : ℤ) ^ (2 * γ + 1) ∣ ∑ i, a i * r i ^ d := by
    have h2 : (p : ℤ_[p]) ^ (2 * γ + 1) ∣
        ∑ i, (a i : ℤ_[p]) * z i ^ d - ∑ i, (a i : ℤ_[p]) * (r i : ℤ_[p]) ^ d := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun i _ => ?_
      rw [← mul_sub]
      exact ((hr i).trans (sub_dvd_pow_sub_pow _ _ _)).mul_left _
    rw [hz0, zero_sub, dvd_neg] at h2
    have h3 := (PadicInt.pow_p_dvd_int_iff (p := p) (2 * γ + 1) (∑ i, a i * r i ^ d)).1
      (by push_cast; exact h2)
    exact_mod_cast h3
  have h1 : ¬ (p : ℤ) ^ (γ + 1) ∣ d * a i₀ * r i₀ ^ (d - 1) := by
    intro h
    have h2 := (PadicInt.pow_p_dvd_int_iff (p := p) (γ + 1) (d * a i₀ * r i₀ ^ (d - 1))).2
      (by exact_mod_cast h)
    push_cast at h2
    have h3 : (p : ℤ_[p]) ^ (γ + 1) ∣ x - d * (a i₀ : ℤ_[p]) * (r i₀ : ℤ_[p]) ^ (d - 1) := by
      rw [hx, ← mul_sub]
      exact (((pow_dvd_pow _ (by omega)).trans (hr i₀)).trans
        (sub_dvd_pow_sub_pow _ _ _)).mul_left _
    exact hxγ ((dvd_iff_dvd_of_dvd_sub h3).2 h2)
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by have := i₀.2; omega⟩
  have hcount (m : ℕ) : p ^ ((m - (2 * γ + 1)) * k) ≤ localCount a d (p ^ m) := by
    have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
    unfold localCount
    rcases le_total (2 * γ + 1) m with hm | hm
    · refine (hensel_count p hd a r i₀ γ m hm h0 h1).trans ?_
      refine Nat.card_le_card_of_injective (fun t => ⟨t.1, t.2.1⟩) ?_
      intro t t' h
      exact Subtype.ext (congrArg (fun q => q.1) h)
    · rw [Nat.sub_eq_zero_of_le hm, zero_mul, pow_zero]
      have : Nonempty {r : Fin (k + 1) → ZMod (p ^ m) //
          ∑ i, (a i : ZMod (p ^ m)) * r i ^ d = 0} := ⟨0, by simp [hd0]⟩
      exact Nat.card_pos
  have hP : (0 : ℝ) < (p : ℝ) ^ ((2 * γ + 1) * k) := by positivity
  refine ⟨((p : ℝ) ^ ((2 * γ + 1) * k))⁻¹, by positivity, fun m => ?_⟩
  have h2 : (p : ℝ) ^ (m * k) ≤ (p : ℝ) ^ ((2 * γ + 1) * k) * localCount a d (p ^ m) := by
    calc (p : ℝ) ^ (m * k) ≤ (p : ℝ) ^ ((2 * γ + 1) * k + (m - (2 * γ + 1)) * k) := by
          refine pow_le_pow_right₀ hp1.le ?_
          rw [← add_mul]
          exact Nat.mul_le_mul_right _ (by omega)
      _ = (p : ℝ) ^ ((2 * γ + 1) * k) * (p : ℝ) ^ ((m - (2 * γ + 1)) * k) := pow_add _ _ _
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hP.le
          exact_mod_cast hcount m
  rw [inv_mul_le_iff₀ hP]
  calc ((p : ℝ) ^ m) ^ (k + 1) = (p : ℝ) ^ m * (p : ℝ) ^ (m * k) := by rw [pow_succ', pow_mul]
    _ ≤ (p : ℝ) ^ m * ((p : ℝ) ^ ((2 * γ + 1) * k) * localCount a d (p ^ m)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

end Birch

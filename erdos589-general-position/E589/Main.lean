/-
Copyright 2026 The Formal Conjectures Authors, Brett Kuprel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import E589.Plane
public import E589.Family
public import E589.Sample

/-!
# Balogh and Solymosi's upper bound

* `Erdos589.exists_grid_points`: with `ℓ = Nat.log 2 s`, a set of at least about
  `s ^ 6 / (2 * (ℓ + 100))` points of the grid of side `s ^ 3` without four on a line in which every
  subset without three on a line has at most `3000000 * s ^ 5 * (ℓ + 1) ^ 2` points.
* `Erdos589.exists_point_set`: for every `n ≥ 2` there are `n` points in the plane, no four on a
  line, such that every subset without three on a line has at most `C * n ^ (5 / 6) * (log n) ^ 3`
  points.
* `Erdos589.erdos_589.variants.balogh_solymosi` and `Erdos589.erdos_589.variants.sublinear`, whose
  statements are copied from `FormalConjectures/ErdosProblems/589.lean` of Google DeepMind's
  formal-conjectures repository. The labels in their docstrings are:
  [BaSo18] J. Balogh, J. Solymosi, *On the number of points in general position in the plane*,
  Discrete Anal. (2018), Paper No. 16; [Fu91b] Z. Füredi, *Maximal independent subsets in Steiner
  systems and in planar sets*, SIAM J. Discrete Math. (1991), 196-199.
-/

@[expose] public section

open Finset EuclideanGeometry Filter Asymptotics

namespace Erdos589

/-- The sample is thin enough for quadruples on a line. -/
private theorem thin_bound {k S l L : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) (hL : L ≤ l + 1)
    (h : k * (l + 100) ≤ S ^ 6) :
    16 * k ^ 3 * (500 * S ^ 18 * (1 + 3 * L)) ≤ S ^ 36 := by
  have h1 : 8000 * (1 + 3 * L) ≤ (l + 100) ^ 3 := by
    nlinarith [mul_nonneg hl hl, mul_nonneg hl (mul_nonneg hl hl)]
  have h2 : (k * (l + 100)) ^ 3 ≤ (S ^ 6) ^ 3 := pow_le_pow_left₀ (by positivity) h 3
  have h18 : 0 ≤ S ^ 18 := by nlinarith [sq_nonneg (S ^ 9)]
  calc 16 * k ^ 3 * (500 * S ^ 18 * (1 + 3 * L)) = S ^ 18 * (k ^ 3 * (8000 * (1 + 3 * L))) := by
        ring
    _ ≤ S ^ 18 * (k ^ 3 * (l + 100) ^ 3) := by gcongr
    _ = S ^ 18 * (k * (l + 100)) ^ 3 := by ring
    _ ≤ S ^ 18 * (S ^ 6) ^ 3 := by gcongr
    _ = S ^ 36 := by ring

/-- The number of containers is small compared with `2 ^ r`. -/
private theorem count_bound {s c : ℕ} (hs : 2 ≤ s)
    (hc : c ≤ (s ^ 9 + 1) ^ ((200 * s ^ 5 + 3) * (1323 * (Nat.log 2 s + 1)))) :
    2 * c < 2 ^ (3000000 * s ^ 5 * (Nat.log 2 s + 1) ^ 2) := by
  have hlt : s < 2 ^ (Nat.log 2 s + 1) := Nat.lt_pow_succ_log_self (by norm_num) s
  have hL : 1 ≤ Nat.log 2 s + 1 := by omega
  generalize Nat.log 2 s + 1 = L at hc hlt hL ⊢
  have h9 : s ^ 9 + 1 ≤ 2 ^ (9 * L) := by
    calc s ^ 9 + 1 ≤ (2 ^ L) ^ 9 := Nat.pow_lt_pow_left hlt (by norm_num)
      _ = 2 ^ (9 * L) := by rw [← pow_mul, mul_comm]
  have h5 : 32 ≤ s ^ 5 := Nat.pow_le_pow_left hs 5
  have hL2 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL
  calc 2 * c ≤ 2 * (2 ^ (9 * L)) ^ ((200 * s ^ 5 + 3) * (1323 * L)) :=
        Nat.mul_le_mul_left _ (hc.trans (Nat.pow_le_pow_left h9 _))
    _ = 2 ^ (1 + 11907 * (200 * s ^ 5 + 3) * L ^ 2) := by
        rw [← pow_mul, pow_add, pow_one]
        congr 2
        ring
    _ < 2 ^ (3000000 * s ^ 5 * L ^ 2) := by
        refine Nat.pow_lt_pow_right (by norm_num) ?_
        nlinarith [Nat.mul_le_mul_right (L ^ 2) h5]

/-- For `s ≥ 2` the grid of side `s ^ 3` contains a set of at least about
`s ^ 6 / (2 * (Nat.log 2 s + 100))` points without four on a line in which every subset without
three on a line has at most `3000000 * s ^ 5 * (Nat.log 2 s + 1) ^ 2` points. -/
theorem exists_grid_points {s : ℕ} (hs : 2 ≤ s) :
    ∃ P : Finset Pt, s ^ 6 / (Nat.log 2 s + 100) ≤ 2 * #P ∧
      (∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, ¬ Line4 a b c d) ∧
      ∀ T ⊆ P, Indep Line3 T → #T ≤ 3000000 * s ^ 5 * (Nat.log 2 s + 1) ^ 2 := by
  have hs1 : 1 ≤ s := by omega
  obtain ⟨𝒞, hC1, hC2, hC3⟩ := exists_family hs
  have hV : #(grid (s ^ 3)) = s ^ 9 := by rw [card_grid, ← pow_mul]
  have hkm : s ^ 6 / (Nat.log 2 s + 100) * (Nat.log 2 s + 100) ≤ s ^ 6 := Nat.div_mul_le_self _ _
  generalize hk : s ^ 6 / (Nat.log 2 s + 100) = k at hkm ⊢
  have hk6 : 100 * k ≤ s ^ 6 := by nlinarith [Nat.zero_le (k * Nat.log 2 s)]
  obtain ⟨P, hP, hPk, hP4, hPC⟩ := exists_sample (V := grid (s ^ 3))
    (card_pos.1 (by rw [hV]; positivity)) Line4 (𝒞 := 𝒞) (k := k)
    (r := 3000000 * s ^ 5 * (Nat.log 2 s + 1) ^ 2) (M := 100 * s ^ 8)
    (by
      rw [hV]
      have : s ^ 6 ≤ s ^ 9 := Nat.pow_le_pow_right hs1 (by norm_num)
      omega)
    (by
      have hq := card_line4_le (m := s ^ 3) (Nat.one_le_pow _ _ hs1)
      rw [hV, ← pow_mul]
      have hlog : Real.log s ≤ (Nat.log 2 s : ℝ) + 1 := by
        have h1 : (s : ℝ) ≤ 2 ^ (Nat.log 2 s + 1) := by
          exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) s).le
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_pow] at h2
        push_cast at h2
        have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 s)]
      have hb := thin_bound (k := (k : ℝ)) (S := (s : ℝ)) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) hlog (by exact_mod_cast hkm)
      push_cast at hq
      rw [Real.log_pow, ← pow_mul] at hq
      push_cast at hq
      have hfin := (mul_le_mul_of_nonneg_left hq
        (show (0 : ℝ) ≤ 16 * (k : ℝ) ^ 3 by positivity)).trans hb
      exact_mod_cast hfin)
    hC2
    (by
      rw [hV]
      have hL2 : 1 ≤ (Nat.log 2 s + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      have hk' : k ≤ s ^ 6 := by omega
      calc 6 * k * (100 * s ^ 8) ≤ 6 * s ^ 6 * (100 * s ^ 8) := by gcongr
        _ = 600 * s ^ 14 * 1 := by ring
        _ ≤ 3000000 * s ^ 14 * (Nat.log 2 s + 1) ^ 2 := by gcongr; norm_num
        _ = 3000000 * s ^ 5 * (Nat.log 2 s + 1) ^ 2 * s ^ 9 := by ring)
    (count_bound hs hC1)
  refine ⟨P, hPk, ?_, ?_⟩
  · rintro a ha b hb c hc d hd h
    obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := id h
    exact hP4 a ha b hb c hc d hd h1 h2 h3 h4 h5 h6 h
  · intro T hT hind
    obtain ⟨C, hC, hTC⟩ := hC3 T (hT.trans hP) hind
    exact (card_le_card (subset_inter hT hTC)).trans (hPC C hC).le

/-- For every `n ≥ 2` there is a side length `s` for which the sample has `n` points and `s ^ 6` is
at most of order `n * log n`. -/
private theorem exists_side {n : ℕ} (hn : 2 ≤ n) : ∃ s : ℕ, 2 ≤ s ∧
    2 * n * (Nat.log 2 s + 100) ≤ s ^ 6 ∧
    (s : ℝ) ^ 6 ≤ 25600 * (n * Real.log n) ∧ (Nat.log 2 s : ℝ) + 1 ≤ 200 * Real.log n := by
  classical
  have hex : ∃ s, 2 ≤ s ∧ 2 * n * (Nat.log 2 s + 100) ≤ s ^ 6 := by
    refine ⟨200 * n, by omega, ?_⟩
    have h1 : Nat.log 2 (200 * n) ≤ 200 * n := Nat.log_le_self _ _
    have h2 : (200 * n) ^ 2 ≤ (200 * n) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
    refine le_trans ?_ h2
    calc 2 * n * (Nat.log 2 (200 * n) + 100) ≤ 2 * n * (200 * n + 100) := by gcongr
      _ ≤ (200 * n) ^ 2 := by nlinarith
  obtain ⟨h2, h6⟩ := Nat.find_spec hex
  have hmin := fun {j} (hj : j < Nat.find hex) => Nat.find_min hex hj
  generalize Nat.find hex = s at h2 h6 hmin
  refine ⟨s, h2, h6, ?_⟩
  have hs3 : 3 ≤ s := by
    by_contra! h
    obtain rfl : s = 2 := by omega
    have : 2 * n * 100 ≤ 2 * n * (Nat.log 2 2 + 100) := Nat.mul_le_mul_left _ (by omega)
    norm_num at h6 this
    omega
  have hprev : (s - 1) ^ 6 < 2 * n * (Nat.log 2 s + 100) := by
    have h := hmin (j := s - 1) (by omega)
    push Not at h
    refine (h (by omega)).trans_le (Nat.mul_le_mul_left _ ?_)
    have := Nat.log_mono_right (b := 2) (show s - 1 ≤ s by omega)
    omega
  have hs6 : s ^ 6 ≤ 128 * n * (Nat.log 2 s + 100) := by
    calc s ^ 6 ≤ (2 * (s - 1)) ^ 6 := Nat.pow_le_pow_left (by omega) _
      _ = 64 * (s - 1) ^ 6 := by ring
      _ ≤ 64 * (2 * n * (Nat.log 2 s + 100)) := Nat.mul_le_mul_left _ hprev.le
      _ = 128 * n * (Nat.log 2 s + 100) := by ring
  have hs5 : s ^ 5 ≤ 6528 * n := by
    have h1 : Nat.log 2 s ≤ s := Nat.log_le_self _ _
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < s by omega)
    calc s ^ 5 * s = s ^ 6 := by ring
      _ ≤ 128 * n * (Nat.log 2 s + 100) := hs6
      _ ≤ 128 * n * (51 * s) := Nat.mul_le_mul_left _ (by omega)
      _ = 6528 * n * s := by ring
  have hpow : 2 ^ Nat.log 2 s ≤ 2 ^ 13 * n := by
    calc 2 ^ Nat.log 2 s ≤ s := Nat.pow_log_le_self _ (by omega)
      _ ≤ s ^ 5 := Nat.le_self_pow (by norm_num) _
      _ ≤ 2 ^ 13 * n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hln : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hnR
  have hl : (Nat.log 2 s : ℝ) * Real.log 2 ≤ 13 * Real.log 2 + Real.log n := by
    have h : (2 : ℝ) ^ Nat.log 2 s ≤ 2 ^ 13 * n := by exact_mod_cast hpow
    have h' := Real.log_le_log (by positivity) h
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h'
    exact_mod_cast h'
  have hl0 : (0 : ℝ) ≤ Nat.log 2 s := Nat.cast_nonneg _
  have hl' : (Nat.log 2 s : ℝ) + 100 ≤ 200 * Real.log n := by nlinarith
  refine ⟨?_, by linarith⟩
  have h : (s : ℝ) ^ 6 ≤ 128 * n * ((Nat.log 2 s : ℝ) + 100) := by exact_mod_cast hs6
  calc (s : ℝ) ^ 6 ≤ 128 * n * ((Nat.log 2 s : ℝ) + 100) := h
    _ ≤ 128 * n * (200 * Real.log n) := by gcongr
    _ = 25600 * (n * Real.log n) := by ring

/-- A bound for the sixth power gives a bound for the fifth power. -/
private theorem fifth_power_bound {s x L : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hL : 1 / 2 ≤ L)
    (h : s ^ 6 ≤ 25600 * (x * L)) : s ^ 5 ≤ 51200 * (x ^ (5 / 6 : ℝ) * L) := by
  have hL0 : 0 ≤ L := by linarith
  have e : s ^ 5 = (s ^ 6) ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_natCast s 6, ← Real.rpow_mul hs, ← Real.rpow_natCast s 5]
    norm_num
  have hc : (25600 : ℝ) ^ (5 / 6 : ℝ) ≤ 25600 := by
    conv_rhs => rw [← Real.rpow_one 25600]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hLL : L ^ (5 / 6 : ℝ) ≤ 2 * L := by
    calc L ^ (5 / 6 : ℝ) ≤ (2 * L) ^ (5 / 6 : ℝ) :=
          Real.rpow_le_rpow hL0 (by linarith) (by norm_num)
      _ ≤ (2 * L) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = 2 * L := Real.rpow_one _
  rw [e]
  calc (s ^ 6) ^ (5 / 6 : ℝ) ≤ (25600 * (x * L)) ^ (5 / 6 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h (by norm_num)
    _ = 25600 ^ (5 / 6 : ℝ) * (x ^ (5 / 6 : ℝ) * L ^ (5 / 6 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow hx hL0]
    _ ≤ 25600 * (x ^ (5 / 6 : ℝ) * (2 * L)) := by gcongr
    _ = 51200 * (x ^ (5 / 6 : ℝ) * L) := by ring

/-- For every `n ≥ 2` there are `n` points in the plane, no four on a line, such that every subset
without three points on a line has at most `C * n ^ (5 / 6) * (log n) ^ 3` points. -/
theorem exists_point_set : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    ∃ S : Finset ℝ², #S = n ∧ NonCollinearFor 4 (S : Set ℝ²) ∧
      ∀ T ⊆ S, NonCollinearFor 3 (T : Set ℝ²) →
        (#T : ℝ) ≤ C * (n : ℝ) ^ (5 / 6 : ℝ) * Real.log n ^ 3 := by
  refine ⟨3000000 * 51200 * 40000, by norm_num, fun n hn => ?_⟩
  obtain ⟨s, hs, hs6, hsR, hl⟩ := exists_side hn
  obtain ⟨P, hP, hP4, hPB⟩ := exists_grid_points hs
  have hnP : n ≤ #P := by
    have h : 2 * n ≤ s ^ 6 / (Nat.log 2 s + 100) := (Nat.le_div_iff_mul_le (by omega)).2 hs6
    omega
  obtain ⟨S, hS, hS4, hSB⟩ := exists_plane_set P hnP hP4 hPB
  refine ⟨S, hS, hS4, fun T hT hT3 => ?_⟩
  have hB : (#T : ℝ) ≤ 3000000 * (s : ℝ) ^ 5 * ((Nat.log 2 s : ℝ) + 1) ^ 2 := by
    exact_mod_cast hSB T hT hT3
  have hL : 1 / 2 ≤ Real.log n := by
    have h : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    linarith [Real.log_two_gt_d9]
  have h5 := fifth_power_bound (Nat.cast_nonneg s) (Nat.cast_nonneg n) hL hsR
  have hL0 : 0 ≤ Real.log n := by linarith
  calc (#T : ℝ) ≤ 3000000 * (s : ℝ) ^ 5 * ((Nat.log 2 s : ℝ) + 1) ^ 2 := hB
    _ ≤ 3000000 * (51200 * ((n : ℝ) ^ (5 / 6 : ℝ) * Real.log n)) * (200 * Real.log n) ^ 2 := by
        gcongr
    _ = 3000000 * 51200 * 40000 * (n : ℝ) ^ (5 / 6 : ℝ) * Real.log n ^ 3 := by ring

/-- Balogh and Solymosi [BaSo18] improved the upper bound to
$g(n)\ll n^{5/6+o(1)}$. Equivalently, for every $\varepsilon>0$,
$g(n)\ll n^{5/6+\varepsilon}$. -/
theorem erdos_589.variants.balogh_solymosi :
    ∀ ε : ℝ, 0 < ε → (fun n => (g n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (5 / 6 + ε : ℝ)) := by
  intro ε hε
  obtain ⟨C, hC, h⟩ := exists_point_set
  have hlog : (fun n : ℕ => Real.log n ^ 3) =O[atTop] fun n : ℕ => (n : ℝ) ^ ε := by
    have h1 := ((isLittleO_log_rpow_rpow_atTop 3 hε).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))).isBigO
    refine h1.congr_left fun n => ?_
    simp only [Function.comp_apply]
    exact_mod_cast Real.rpow_natCast (Real.log n) 3
  have h1 : (fun n => (g n : ℝ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (5 / 6 : ℝ) * Real.log n ^ 3 := by
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨S, hS, hS4, hSB⟩ := h n hn
    have hL : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hg : g n ≤ ⌊C * (n : ℝ) ^ (5 / 6 : ℝ) * Real.log n ^ 3⌋₊ :=
      g_le_of_exists ⟨S, hS, hS4, fun T hT hT3 => Nat.le_floor (hSB T hT hT3)⟩
    have hg' := (Nat.le_floor_iff (by positivity)).1 hg
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), ← mul_assoc]
    exact hg'
  refine (h1.trans ((isBigO_refl _ _).mul hlog)).congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (Real.rpow_add (by exact_mod_cast hn) _ _).symm

/-- Erdős thought that $g(n)\gg n$, but in fact $g(n)=o(n)$.
Füredi [Fu91b] proved this using the density Hales–Jewett theorem. -/
theorem erdos_589.variants.sublinear :
    (fun n => (g n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  refine (erdos_589.variants.balogh_solymosi (1 / 12) (by norm_num)).trans_isLittleO ?_
  have h : (fun x : ℝ => x ^ (5 / 6 + 1 / 12 : ℝ)) =o[atTop] fun x : ℝ => x := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx h0
      exact absurd h0 hx.ne'
    · refine (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 12 by norm_num)).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [show (-(1 / 12) : ℝ) = 5 / 6 + 1 / 12 - 1 by norm_num, Real.rpow_sub_one hx.ne']
  exact h.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))

end Erdos589

module

public import Mathlib

/-!
# A recurrence lemma

If many multiples `h β` with `1 ≤ h ≤ N` are close to integers, then a bounded multiple of `β` is
much closer to an integer.
-/

@[expose] public section

open Finset

namespace Birch

/-- Let `|β - x| ≤ 1 / ((4 N + 1) r)` where `r` is the denominator of the rational number `x`. If
`h ≤ N` and `h β` is within `ε` of the integer `m`, then `|h b - r m| ≤ r ε + 1 / 4`, where `b` is
the numerator of `x`. -/
private lemma abs_num_le {β ε : ℝ} {N h : ℕ} (hN : 1 ≤ N) (x : ℚ)
    (hx : |β - x| ≤ 1 / (((4 * N : ℕ) + 1 : ℝ) * x.den)) (hh : h ≤ N) {m : ℤ}
    (hm : |h * β - m| ≤ ε) :
    |(h * x.num - x.den * m : ℝ)| ≤ x.den * ε + 1 / 4 := by
  have hr : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hh' : (h : ℝ) ≤ N := by exact_mod_cast hh
  have hb : (x.num : ℝ) = x.den * x := by
    rw [Rat.cast_def x]; field_simp
  have h1 : |β - x| * (4 * N * x.den) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hx
    push_cast at hx
    nlinarith [abs_nonneg (β - x), mul_nonneg (abs_nonneg (β - x)) hr.le]
  have h2 : (h * x.num - x.den * m : ℝ) = x.den * (h * β - m) - x.den * h * (β - x) := by
    rw [hb]; ring
  rw [h2]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x.den * h)]
  have h3 : (x.den * h : ℝ) * |β - x| ≤ x.den * N * |β - x| := by gcongr
  have h4 : (x.den : ℝ) * |h * β - m| ≤ x.den * ε := by gcongr
  nlinarith

/-- A set of integers `h` in `[1, N]` for which `h b - r m h` lies in `[-J, J]`, with `b` prime to
`r`, has at most `(2 J + 1) (N / r + 1)` elements. -/
private lemma card_le_of_residues {N J : ℕ} (x : ℚ) (G : Finset ℕ) (hG : G ⊆ Icc 1 N) (m : ℕ → ℤ)
    (hm : ∀ h ∈ G, |(h * x.num - x.den * m h : ℤ)| ≤ J) :
    #G ≤ (2 * J + 1) * (N / x.den + 1) := by
  have hc : IsCoprime (x.den : ℤ) x.num := by
    rw [Int.isCoprime_iff_nat_coprime]; simpa using x.reduced.symm
  have h1 : #G ≤ #(Icc (-(J : ℤ)) J ×ˢ range (N / x.den + 1)) := by
    refine card_le_card_of_injOn (fun h => (h * x.num - x.den * m h, h / x.den)) ?_ ?_
    · intro h hh
      have := hm h hh
      have h2 := (mem_Icc.1 (hG hh)).2
      rw [abs_le] at this
      simp only [coe_product, Set.mem_prod, mem_coe, mem_Icc, mem_range]
      exact ⟨this, Nat.lt_succ_of_le (Nat.div_le_div_right h2)⟩
    · intro h _ k _ hk
      simp only [Prod.mk.injEq] at hk
      obtain ⟨h2, h3⟩ := hk
      have h4 : (x.den : ℤ) ∣ ((k : ℤ) - h) * x.num := ⟨m k - m h, by linear_combination -h2⟩
      have h5 : h ≡ k [MOD x.den] := Nat.modEq_iff_dvd.2 (hc.dvd_of_dvd_mul_right h4)
      have h6 : h % x.den = k % x.den := h5
      rw [← Nat.div_add_mod h x.den, ← Nat.div_add_mod k x.den, h3, h6]
  rw [card_product, card_range, Int.card_Icc] at h1
  convert h1 using 2
  omega

/-- **Recurrence lemma.** If `h β` is within `ε` of an integer for at least `η N` of the integers
`h` in `[1, N]`, where `40 ε ≤ η` and `6 ≤ η N`, then `r β` is within `3 ε / (η ^ 2 N)` of an
integer for some `1 ≤ r ≤ 3 / η`. -/
theorem recur (β : ℝ) {N : ℕ} (hN : 1 ≤ N) {η ε : ℝ} (hη : 0 < η) (hε : 0 ≤ ε)
    (h40 : 40 * ε ≤ η) (h6 : 6 ≤ η * N) (G : Finset ℕ) (hG : G ⊆ Icc 1 N) (hcard : η * N ≤ #G)
    (hgood : ∀ h ∈ G, |h * β - round (h * β)| ≤ ε) :
    ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ 3 / η ∧ |r * β - round (r * β)| ≤ 3 * ε / (η ^ 2 * N) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨x, hx, hxd⟩ := Real.exists_rat_abs_sub_le_and_den_le β (n := 4 * N) (by omega)
  have hr : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have hr1 : (1 : ℝ) ≤ x.den := by exact_mod_cast x.den_pos
  have hrN : (x.den : ℝ) ≤ 4 * N := by exact_mod_cast hxd
  have key : ∀ h ∈ G, |(h * x.num - x.den * round (h * β) : ℝ)| ≤ x.den * ε + 1 / 4 :=
    fun h hh => abs_num_le hN x hx (mem_Icc.1 (hG hh)).2 (hgood h hh)
  have h0 : (0 : ℝ) ≤ x.den * ε + 1 / 4 := by positivity
  -- the bound for the denominator
  have hrη : (x.den : ℝ) * η ≤ 3 := by
    have h1 := card_le_of_residues (J := ⌊(x.den * ε + 1 / 4 : ℝ)⌋₊) x G hG
      (fun h => round (h * β)) (by
        intro h hh
        have := Nat.le_floor (n := (h * x.num - x.den * round (h * β) : ℤ).natAbs)
          (a := (x.den * ε + 1 / 4 : ℝ)) (by
            rw [Nat.cast_natAbs]; push_cast; exact key h hh)
        rw [Int.abs_eq_natAbs]
        exact_mod_cast this)
    have h2 : (#G : ℝ) ≤ (2 * (x.den * ε + 1 / 4) + 1) * (N / x.den + 1) := by
      have h3 : (#G : ℝ) ≤ (2 * (⌊(x.den * ε + 1 / 4 : ℝ)⌋₊ : ℝ) + 1) * ((N / x.den : ℕ) + 1) := by
        exact_mod_cast h1
      refine h3.trans ?_
      gcongr
      · exact Nat.floor_le h0
      · exact Nat.cast_div_le
    have h3 : (#G : ℝ) * x.den ≤ (2 * (x.den * ε + 1 / 4) + 1) * (N + x.den) := by
      calc (#G : ℝ) * x.den ≤ ((2 * (x.den * ε + 1 / 4) + 1) * (N / x.den + 1)) * x.den := by gcongr
        _ = _ := by field_simp
    have h4 : η * N * x.den ≤ (2 * (x.den * ε + 1 / 4) + 1) * (N + x.den) :=
      le_trans (by gcongr) h3
    have h5 : (x.den * ε : ℝ) * x.den ≤ x.den * ε * (4 * N) := by gcongr
    have h7 : (40 * ε) * (x.den * N) ≤ η * (x.den * N) := by gcongr
    have h8 : 6 * (x.den : ℝ) ≤ η * N * x.den := by gcongr
    have h9 : (x.den * η) * N ≤ 3 * (N : ℝ) := by nlinarith
    exact le_of_mul_le_mul_right h9 (by linarith)
  -- so `h b = r m` for all good `h`
  have hzero : ∀ h ∈ G, (h : ℝ) * x.num = x.den * round (h * β) := by
    intro h hh
    have h1 : |(h * x.num - x.den * round (h * β) : ℝ)| < 1 := by
      refine (key h hh).trans_lt ?_
      nlinarith
    have h2 : |(h * x.num - x.den * round (h * β) : ℤ)| < 1 := by exact_mod_cast h1
    have h3 := Int.abs_lt_one_iff.1 h2
    have h4 : (h * x.num : ℤ) = x.den * round (h * β) := by linarith
    exact_mod_cast h4
  -- a large good `h`
  have hne : G.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < #G := by linarith
    exact_mod_cast this
  have hmax := G.max'_mem hne
  set h := G.max' hne with hh
  have hhN : η * N ≤ h := by
    refine hcard.trans ?_
    have : G ⊆ Icc 1 h := fun k hk => mem_Icc.2 ⟨(mem_Icc.1 (hG hk)).1, G.le_max' k hk⟩
    have := card_le_card this
    rw [Nat.card_Icc] at this
    exact_mod_cast this
  have hpos : 0 < η * N := by linarith
  refine ⟨x.den, x.den_pos, by rwa [le_div_iff₀ hη], ?_⟩
  refine (round_le _ x.num).trans ?_
  have h1 : (h : ℝ) * (x.den * β - x.num) = x.den * (h * β - round (h * β)) := by
    linear_combination -hzero h hmax
  have h2 : (h : ℝ) * |x.den * β - x.num| = x.den * |h * β - round (h * β)| := by
    have := congrArg abs h1
    rwa [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg h), abs_of_pos hr] at this
  have h3 : η * N * |x.den * β - x.num| ≤ x.den * ε := by
    calc η * N * |x.den * β - x.num| ≤ h * |x.den * β - x.num| := by gcongr
      _ = _ := h2
      _ ≤ _ := by gcongr; exact hgood h hmax
  rw [le_div_iff₀ (by positivity)]
  calc |x.den * β - x.num| * (η ^ 2 * N) = η * (η * N * |x.den * β - x.num|) := by ring
    _ ≤ η * (x.den * ε) := by gcongr
    _ = (x.den * η) * ε := by ring
    _ ≤ 3 * ε := by gcongr

end Birch

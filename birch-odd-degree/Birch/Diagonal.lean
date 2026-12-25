module

public import Birch.Compare
public import Birch.Local
public import Birch.NearZeros

/-!
# Diagonal forms of odd degree in many variables have nontrivial zeros
-/

@[expose] public section

open Finset

namespace Birch

/-- Lower bound for the number of near zeros, from the zeros modulo `M` and the real points where
the form is small. -/
theorem exists_nearZeros_lower (d : ℕ) (hd : Odd d) (s : ℕ) (hs : 1 ≤ s) (a : Fin s → ℤ)
    (ha : ∀ i, a i ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 1 ≤ M → ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ P₀ : ℕ, ∀ P ≥ P₀,
      c * localCount a d M * η * P ^ s / M ^ s ≤ nearZeros a d M ⌊η * (P : ℝ) ^ d⌋₊ P := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  exact exists_nearZeros_lower_succ d hd k a ha

/-- For every odd `d` there is `s` such that every diagonal form of degree `d` with integer
coefficients in `s` variables has a nontrivial integer zero. -/
theorem exists_diagonal_zero (d : ℕ) (hd : Odd d) :
    ∃ s : ℕ, ∀ a : Fin s → ℤ, ∃ t : Fin s → ℤ, t ≠ 0 ∧ ∑ i, a i * t i ^ d = 0 := by
  obtain ⟨s₀, hcomp⟩ := compare d hd.pos
  obtain ⟨s₁, hloc⟩ := exists_local_lower d hd.pos
  set s := s₀ + s₁ + (d + 1) with hs
  refine ⟨s, fun a => ?_⟩
  by_cases ha : ∀ i, a i ≠ 0
  swap
  · push Not at ha
    obtain ⟨i, hi⟩ := ha
    refine ⟨Pi.single i 1, by simp, Finset.sum_eq_zero fun j _ => ?_⟩
    by_cases hj : j = i
    · subst hj
      rw [hi, zero_mul]
    · rw [Pi.single_eq_of_ne hj, zero_pow hd.pos.ne', mul_zero]
  obtain ⟨c₁, hc₁, hloc⟩ := hloc s (by omega) a ha
  obtain ⟨c₂, hc₂, hnear⟩ := exists_nearZeros_lower d hd s (by omega) a ha
  set c₀ : ℝ := c₁ * c₂ / 3 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  obtain ⟨K, -, η', hη', hcomp⟩ := hcomp s (by omega) a ha (c₀ / 2) (by positivity)
  set η : ℝ := min η' 1 with hη
  have hη0 : 0 < η := lt_min hη' one_pos
  set M : ℕ := K.factorial with hM
  have hM1 : 1 ≤ M := K.factorial_pos
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM1
  obtain ⟨P₀, hnear⟩ := hnear M hM1 η hη0 (min_le_right _ _)
  set P : ℕ := P₀ + ⌈M / η⌉₊ + ⌈4 / c₀⌉₊ + 1 with hP
  have hP1 : 1 ≤ P := by omega
  have hPR : (1 : ℝ) ≤ P := by exact_mod_cast hP1
  have hPM : (M : ℝ) / η ≤ P := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
  have hPc : 4 / c₀ ≤ P := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
  rw [div_le_iff₀ (by positivity)] at hPM hPc
  have hPd : (P : ℝ) ≤ (P : ℝ) ^ d := le_self_pow₀ hPR hd.pos.ne'
  have hPs : (P : ℝ) * (P : ℝ) ^ d ≤ (P : ℝ) ^ s := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ hPR (by omega)
  have hPd0 : (0 : ℝ) < (P : ℝ) ^ d := by positivity
  have hPs0 : (0 : ℝ) < (P : ℝ) ^ s := by positivity
  have hnear := hnear P (by omega)
  set H : ℕ := ⌊η * (P : ℝ) ^ d⌋₊ with hH
  have hHle : (H : ℝ) ≤ η * (P : ℝ) ^ d := Nat.floor_le (by positivity)
  have hcomp := hcomp M hM1 (fun q h1 h2 => Nat.dvd_factorial h1 h2) P H hP1
    (hHle.trans (by gcongr; exact min_le_left _ _))
  have hW : 2 * ((H / M : ℕ) : ℝ) + 1 ≤ 3 * (η * (P : ℝ) ^ d / M) := by
    have h1 : ((H / M : ℕ) : ℝ) ≤ η * (P : ℝ) ^ d / M :=
      Nat.cast_div_le.trans (by gcongr)
    have h2 : 1 ≤ η * (P : ℝ) ^ d / M := by
      rw [one_le_div hMR]
      nlinarith
    linarith
  have hlow : c₀ * (P : ℝ) ^ s / (P : ℝ) ^ d ≤
      (nearZeros a d M H P : ℝ) / (2 * ((H / M : ℕ) : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ hnear
    have h1 : c₁ / M ≤ localCount a d M / (M : ℝ) ^ s := by
      rw [div_le_div_iff₀ hMR (by positivity)]
      linarith [hloc M hM1]
    calc c₀ * (P : ℝ) ^ s / (P : ℝ) ^ d * (2 * ((H / M : ℕ) : ℝ) + 1)
        ≤ c₀ * (P : ℝ) ^ s / (P : ℝ) ^ d * (3 * (η * (P : ℝ) ^ d / M)) := by gcongr
      _ = c₂ * η * (P : ℝ) ^ s * (c₁ / M) := by
          rw [hc₀]
          field_simp
      _ ≤ c₂ * η * (P : ℝ) ^ s * (localCount a d M / (M : ℝ) ^ s) := by gcongr
      _ = c₂ * localCount a d M * η * (P : ℝ) ^ s / (M : ℝ) ^ s := by ring
  have hzeros : (2 : ℝ) ≤ zeros a d P := by
    have h1 : c₀ / 2 * (P : ℝ) ≤ c₀ / 2 * ((P : ℝ) ^ s / (P : ℝ) ^ d) := by
      gcongr
      rwa [le_div_iff₀ hPd0]
    have h2 := hlow.trans hcomp
    rw [mul_div_assoc] at h2
    rw [mul_div_assoc] at h2
    linarith
  have hcard : 1 < #{t ∈ box s P | diag a d t = 0} := by
    have : 2 ≤ zeros a d P := by exact_mod_cast hzeros
    exact this
  obtain ⟨t, ht, ht0⟩ := Finset.exists_mem_ne hcard 0
  exact ⟨t, ht0, (Finset.mem_filter.mp ht).2⟩

end Birch

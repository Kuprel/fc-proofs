/-
Copyright 2026 Brett Kuprel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import E589.Lines
public import E589.Supersat
public import E589.Step

/-!
# Containers for the sets of grid points without three on a line
-/

@[expose] public section

open Finset

namespace Erdos589

/-- A line through two different points contains few points of a set of grid points. -/
private theorem card_line3_le {m : ℕ} {X : Finset Pt} (hX : X ⊆ grid m) (x y : Pt) :
    #{z ∈ X | Line3 x y z} ≤ m := by
  by_cases h : x = y
  · have : ({z ∈ X | Line3 x y z} : Finset Pt) = ∅ :=
      filter_eq_empty_iff.2 fun z _ hz => hz.1 h
    simp [this]
  · refine le_trans (card_le_card fun z hz => ?_) (card_line_le m h)
    rw [mem_filter] at hz ⊢
    exact ⟨hX hz.1, hz.2.2.2.2⟩

/-- The numerical conditions of the container step. -/
private theorem step_bounds {S N t : ℝ} (hS : 1 ≤ S) (hN : 100 * S ^ 8 ≤ N)
    (h : N ^ 4 ≤ 4000 * S ^ 18 * t) :
    64 * N ≤ (100 * S ^ 5 / N) ^ 2 * t ∧ 128 * S ^ 3 * N ≤ 100 * S ^ 5 / N * t ∧
      100 * S ^ 5 / N * S ^ 3 ≤ 1 := by
  have hS0 : 0 < S := by linarith
  have hS8 : 0 < S ^ 8 := by positivity
  have hN0 : 0 < N := by linarith
  have hS18 : 0 < 4000 * S ^ 18 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ hS18
    calc 4000 * S ^ 18 * (64 * N * N ^ 2) = 256000 * S ^ 10 * N ^ 3 * S ^ 8 := by ring
      _ ≤ 256000 * S ^ 10 * N ^ 3 * (N / 100) := by gcongr; linarith
      _ ≤ 10000 * S ^ 10 * N ^ 4 := by
        have : 0 ≤ S ^ 10 * N ^ 4 := by positivity
        linarith
      _ ≤ 10000 * S ^ 10 * (4000 * S ^ 18 * t) := by gcongr
      _ = 4000 * S ^ 18 * ((100 * S ^ 5) ^ 2 * t) := by ring
  · rw [div_mul_eq_mul_div, le_div_iff₀ hN0]
    refine le_of_mul_le_mul_left ?_ hS18
    calc 4000 * S ^ 18 * (128 * S ^ 3 * N * N) = 512000 * S ^ 5 * N ^ 2 * (S ^ 8) ^ 2 := by ring
      _ ≤ 512000 * S ^ 5 * N ^ 2 * (N / 100) ^ 2 := by gcongr; linarith
      _ ≤ 100 * S ^ 5 * N ^ 4 := by
        have : 0 ≤ S ^ 5 * N ^ 4 := by positivity
        linarith
      _ ≤ 100 * S ^ 5 * (4000 * S ^ 18 * t) := by gcongr
      _ = 4000 * S ^ 18 * (100 * S ^ 5 * t) := by ring
  · rw [div_mul_eq_mul_div, div_le_one hN0]
    linarith [show 100 * S ^ 5 * S ^ 3 = 100 * S ^ 8 by ring]

/-- After `K` steps, sets with fewer than `(64 / 63) ^ K` triples are covered by small
containers. -/
private theorem family_induction {s : ℕ} (hs : 1 ≤ s) (K : ℕ) : ∀ X ⊆ grid (s ^ 3),
    63 ^ K * #(triples Line3 X) < 64 ^ K →
    ∃ 𝒞 : Finset (Finset Pt), #𝒞 ≤ (s ^ 9 + 1) ^ ((200 * s ^ 5 + 3) * K) ∧
      (∀ C ∈ 𝒞, #C ≤ 100 * s ^ 8) ∧ ∀ I ⊆ X, Indep Line3 I → ∃ C ∈ 𝒞, I ⊆ C := by
  induction K with
  | zero =>
    intro X hX hK
    refine ⟨{X}, by simp, ?_, fun I hI _ => ⟨X, by simp, hI⟩⟩
    intro C hC
    rw [mem_singleton] at hC
    subst hC
    by_contra! hc
    have h6 : 12 * (s ^ 3) ^ 2 ≤ #C := by
      have : s ^ 6 ≤ s ^ 8 := Nat.pow_le_pow_right hs (by norm_num)
      rw [show (s ^ 3) ^ 2 = s ^ 6 by ring]
      omega
    have h := supersaturation (Nat.one_le_pow _ _ hs) hX h6
    have h0 : #(triples Line3 C) = 0 := by simpa using hK
    rw [h0, mul_zero] at h
    have : 0 < #C ^ 4 := pow_pos (by omega) _
    omega
  | succ K ih =>
    intro X hX hK
    by_cases hc : #X ≤ 100 * s ^ 8
    · refine ⟨{X}, ?_, by simpa using hc, fun I hI _ => ⟨X, by simp, hI⟩⟩
      rw [card_singleton]
      exact Nat.one_le_pow _ _ (Nat.succ_pos _)
    push Not at hc
    have h6 : 12 * (s ^ 3) ^ 2 ≤ #X := by
      have : s ^ 6 ≤ s ^ 8 := Nat.pow_le_pow_right hs (by norm_num)
      rw [show (s ^ 3) ^ 2 = s ^ 6 by ring]
      omega
    have hsat := supersaturation (Nat.one_le_pow _ _ hs) hX h6
    have hX0 : 0 < #X := by omega
    have ht : 0 < #(triples Line3 X) := by
      rcases Nat.eq_zero_or_pos #(triples Line3 X) with h0 | h0
      · rw [h0, mul_zero] at hsat
        have : 0 < #X ^ 4 := pow_pos hX0 _
        omega
      · exact h0
    have hsatR : (#X : ℝ) ^ 4 ≤ 4000 * (s : ℝ) ^ 18 * #(triples Line3 X) := by
      have h : ((#X ^ 4 : ℕ) : ℝ) ≤ ((4000 * (s ^ 3) ^ 6 * #(triples Line3 X) : ℕ) : ℝ) :=
        Nat.cast_le.2 hsat
      push_cast at h
      rwa [← pow_mul] at h
    have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have hcR : 100 * (s : ℝ) ^ 8 ≤ #X := by exact_mod_cast hc.le
    have hXR : (0 : ℝ) < #X := by exact_mod_cast hX0
    obtain ⟨h1, h2, h3⟩ := step_bounds hsR hcR hsatR
    obtain ⟨𝒟, hD1, hD2, hD3⟩ := exists_containers_step Line3 (fun _ _ _ h => h.swap12)
      (fun _ _ _ h => h.swap23) X (s ^ 3) (fun x _ y _ => card_line3_le hX x y) ht
      (100 * (s : ℝ) ^ 5 / #X) (by positivity) h1 (by push_cast; exact h2)
      (by push_cast; exact h3) (200 * s ^ 5 + 3) (by
        push_cast
        rw [mul_assoc, div_mul_cancel₀ _ hXR.ne']
        linarith)
    have hstep : ∀ D ∈ 𝒟, ∃ 𝒞 : Finset (Finset Pt),
        #𝒞 ≤ (s ^ 9 + 1) ^ ((200 * s ^ 5 + 3) * K) ∧
        (∀ C ∈ 𝒞, #C ≤ 100 * s ^ 8) ∧ ∀ I ⊆ D, Indep Line3 I → ∃ C ∈ 𝒞, I ⊆ C := by
      intro D hD
      obtain ⟨hDX, hDt⟩ := hD2 D hD
      refine ih D (hDX.trans hX) ?_
      refine Nat.lt_of_mul_lt_mul_left (a := 64) ?_
      calc 64 * (63 ^ K * #(triples Line3 D)) = 63 ^ K * (64 * #(triples Line3 D)) := by ring
        _ ≤ 63 ^ K * (63 * #(triples Line3 X)) := Nat.mul_le_mul_left _ hDt
        _ = 63 ^ (K + 1) * #(triples Line3 X) := by ring
        _ < 64 ^ (K + 1) := hK
        _ = 64 * 64 ^ K := by ring
    choose! F hF1 hF2 hF3 using hstep
    refine ⟨𝒟.biUnion F, ?_, ?_, ?_⟩
    · have hXc : #X ≤ s ^ 9 := by
        have h := card_le_card hX
        rwa [card_grid, ← pow_mul] at h
      calc #(𝒟.biUnion F) ≤ #𝒟 * (s ^ 9 + 1) ^ ((200 * s ^ 5 + 3) * K) :=
            card_biUnion_le_card_mul _ _ _ hF1
        _ ≤ (s ^ 9 + 1) ^ (200 * s ^ 5 + 3) * (s ^ 9 + 1) ^ ((200 * s ^ 5 + 3) * K) := by
            refine Nat.mul_le_mul_right _ (hD1.trans ?_)
            exact Nat.pow_le_pow_left (by omega) _
        _ = (s ^ 9 + 1) ^ ((200 * s ^ 5 + 3) * (K + 1)) := by
            rw [← pow_add]
            congr 1
            ring
    · intro C hC
      obtain ⟨D, hD, hCD⟩ := mem_biUnion.1 hC
      exact hF2 D hD C hCD
    · intro I hI hind
      obtain ⟨D, hD, hID⟩ := hD3 I hI hind
      obtain ⟨C, hC, hIC⟩ := hF3 D hD I hID hind
      exact ⟨C, mem_biUnion.2 ⟨D, hD, hC⟩, hIC⟩

/-- The grid has at most `s ^ 21` triples on a line. -/
private theorem card_triples_grid (s : ℕ) : #(triples Line3 (grid (s ^ 3))) ≤ s ^ 21 := by
  have h : triples Line3 (grid (s ^ 3)) ⊆ (grid (s ^ 3) ×ˢ grid (s ^ 3)).biUnion
      fun p => ({z ∈ grid (s ^ 3) | Line3 p.1 p.2 z}).image fun z => (p.1, p.2, z) := by
    rintro ⟨x, y, z⟩ h
    simp only [triples, mem_filter, mem_product] at h
    simp only [mem_biUnion, mem_product, mem_image, mem_filter]
    exact ⟨(x, y), ⟨h.1.1, h.1.2.1⟩, z, ⟨h.1.2.2, h.2⟩, rfl⟩
  refine (card_le_card h).trans ((card_biUnion_le_card_mul _ _ (s ^ 3) fun p _ =>
    card_image_le.trans (card_line3_le subset_rfl p.1 p.2)).trans ?_)
  rw [card_product, card_grid]
  exact le_of_eq (by ring)

/-- `1323 * (log s + 1)` steps are enough. -/
private theorem start_bound (s : ℕ) :
    63 ^ (1323 * (Nat.log 2 s + 1)) * s ^ 21 < 64 ^ (1323 * (Nat.log 2 s + 1)) := by
  have h2 : 2 * 63 ^ 63 ≤ 64 ^ 63 := by norm_num
  have hs : s < 2 ^ (Nat.log 2 s + 1) := Nat.lt_pow_succ_log_self (by norm_num) s
  generalize Nat.log 2 s + 1 = L at hs
  have e : ∀ a : ℕ, a ^ (1323 * L) = (a ^ 63) ^ (21 * L) := fun a => by
    rw [← pow_mul]
    congr 1
    ring
  rw [e, e]
  calc (63 ^ 63) ^ (21 * L) * s ^ 21 < (63 ^ 63) ^ (21 * L) * (2 ^ L) ^ 21 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hs (by norm_num)) (by positivity)
    _ = (2 * 63 ^ 63) ^ (21 * L) := by
        rw [mul_pow, ← pow_mul 2 L 21, mul_comm L 21, mul_comm]
    _ ≤ (64 ^ 63) ^ (21 * L) := Nat.pow_le_pow_left h2 _

/-- Every set of points of the grid of side `s ^ 3` without three on a line lies in a member of a
small family of sets with at most `100 * s ^ 8` points. -/
theorem exists_family {s : ℕ} (hs : 2 ≤ s) :
    ∃ 𝒞 : Finset (Finset Pt),
      #𝒞 ≤ (s ^ 9 + 1) ^ ((200 * s ^ 5 + 3) * (1323 * (Nat.log 2 s + 1))) ∧
      (∀ C ∈ 𝒞, #C ≤ 100 * s ^ 8) ∧
      ∀ I ⊆ grid (s ^ 3), Indep Line3 I → ∃ C ∈ 𝒞, I ⊆ C :=
  family_induction (by omega) _ _ subset_rfl
    ((Nat.mul_le_mul_left _ (card_triples_grid s)).trans_lt (start_bound s))

end Erdos589

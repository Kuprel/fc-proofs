/-
Copyright 2026 Brett Kuprel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import E589.Defs

/-!
# Lines in the grid

A line through two different points meets the grid in at most `m` points, and there are at most
`500 * m ^ 6 * (1 + log m)` ordered quadruples of different grid points on a line.
-/

@[expose] public section

open Finset

namespace Erdos589

theorem mem_grid {m : ℕ} {c : Pt} : c ∈ grid m ↔
    (0 ≤ c.1 ∧ c.1 < m) ∧ (0 ≤ c.2.1 ∧ c.2.1 < m) ∧ (0 ≤ c.2.2 ∧ c.2.2 < m) := by
  simp [grid]

/-- A line meets the grid in at most `m` points. -/
theorem card_line_le (m : ℕ) {a b : Pt} (hab : a ≠ b) : #{c ∈ grid m | Col a b c} ≤ m := by
  have key : ∀ f : Pt → ℤ, (∀ c ∈ grid m, 0 ≤ f c ∧ f c < m) →
      (∀ c c', Col a b c → Col a b c' → f c = f c' → c = c') →
      #{c ∈ grid m | Col a b c} ≤ m := by
    intro f hf hinj
    have h := card_le_card_of_injOn (s := {c ∈ grid m | Col a b c}) (t := Ico (0 : ℤ) m) f
      (fun c hc => by
        have := hf c (mem_filter.1 hc).1
        simpa using this)
      (fun c hc c' hc' h => hinj c c' (mem_filter.1 hc).2 (mem_filter.1 hc').2 h)
    simpa using h
  have hne : b.1 - a.1 ≠ 0 ∨ b.2.1 - a.2.1 ≠ 0 ∨ b.2.2 - a.2.2 ≠ 0 := by
    by_contra! h
    exact hab (Prod.ext (by linarith [h.1]) (Prod.ext (by linarith [h.2.1]) (by linarith [h.2.2])))
  rcases hne with h | h | h
  · refine key (fun c => c.1) (fun c hc => (mem_grid.1 hc).1) ?_
    rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ ⟨h1, h2, -⟩ ⟨h1', h2', -⟩ (rfl : x = x')
    have hy : y = y' := mul_left_cancel₀ h (by linear_combination h1 - h1')
    have hz : z = z' := mul_left_cancel₀ h (by linear_combination h2 - h2')
    rw [hy, hz]
  · refine key (fun c => c.2.1) (fun c hc => (mem_grid.1 hc).2.1) ?_
    rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ ⟨h1, -, h2⟩ ⟨h1', -, h2'⟩ (rfl : y = y')
    have hx : x = x' := mul_left_cancel₀ h (by linear_combination h1' - h1)
    have hz : z = z' := mul_left_cancel₀ h (by linear_combination h2 - h2')
    rw [hx, hz]
  · refine key (fun c => c.2.2) (fun c hc => (mem_grid.1 hc).2.2) ?_
    rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ ⟨-, h1, h2⟩ ⟨-, h1', h2'⟩ (rfl : z = z')
    have hx : x = x' := mul_left_cancel₀ h (by linear_combination h1' - h1)
    have hy : y = y' := mul_left_cancel₀ h (by linear_combination h2' - h2)
    rw [hx, hy]

/-- `Line3` does not change if the first two points are exchanged. -/
theorem Line3.swap12 {a b c : Pt} (h : Line3 a b c) : Line3 b a c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1.symm, h3, h2, by linear_combination -h4, by linear_combination -h5,
    by linear_combination -h6⟩

/-- `Line3` does not change if the last two points are exchanged. -/
theorem Line3.swap23 {a b c : Pt} (h : Line3 a b c) : Line3 a c b := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h2, h1, h3.symm, h4.symm, h5.symm, h6.symm⟩

theorem card_grid (m : ℕ) : #(grid m) = m ^ 3 := by
  simp only [grid, card_product, Int.card_Ico, sub_zero, Int.toNat_natCast]
  ring

/-! ### Quadruples on a line -/

/-- The points of the grid of the form `a + i • v` with an integer `i`. -/
noncomputable def progr (m : ℕ) (a v : Pt) : Finset Pt := by
  classical exact {c ∈ grid m | ∃ i : ℤ, c = a + i • v}

theorem mem_progr {m : ℕ} {a v c : Pt} :
    c ∈ progr m a v ↔ c ∈ grid m ∧ ∃ i : ℤ, c = a + i • v := by
  simp [progr]

/-- The vectors of maximum norm `r`. -/
def shell (r : ℕ) : Finset Pt :=
  (Icc (-(r : ℤ)) r ×ˢ Icc (-(r : ℤ)) r ×ˢ Icc (-(r : ℤ)) r) \
    (Ioo (-(r : ℤ)) r ×ˢ Ioo (-(r : ℤ)) r ×ˢ Ioo (-(r : ℤ)) r)

/-- There are at most `26 * r ^ 2` vectors of maximum norm `r`. -/
theorem card_shell_le {r : ℕ} (hr : 1 ≤ r) : (#(shell r) : ℝ) ≤ 26 * (r : ℝ) ^ 2 := by
  have hsub : Ioo (-(r : ℤ)) r ×ˢ Ioo (-(r : ℤ)) r ×ˢ Ioo (-(r : ℤ)) r ⊆
      Icc (-(r : ℤ)) r ×ˢ Icc (-(r : ℤ)) r ×ˢ Icc (-(r : ℤ)) r :=
    product_subset_product Ioo_subset_Icc_self
      (product_subset_product Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have h := card_sdiff_add_card_eq_card hsub
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have h1 : #(Icc (-((k + 1 : ℕ) : ℤ)) (k + 1 : ℕ)) = 2 * k + 3 := by
    rw [Int.card_Icc]; omega
  have h2 : #(Ioo (-((k + 1 : ℕ) : ℤ)) (k + 1 : ℕ)) = 2 * k + 1 := by
    rw [Int.card_Ioo]; omega
  simp only [card_product, h1, h2] at h
  have h' : (#(shell (k + 1)) : ℝ) + (2 * k + 1) * ((2 * k + 1) * (2 * k + 1)) =
      (2 * k + 3) * ((2 * k + 3) * (2 * k + 3)) := by
    exact_mod_cast h
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  push_cast
  nlinarith

/-- Every nonzero vector whose coordinates are at most `m` lies in a shell `1 ≤ r ≤ m`. -/
theorem exists_shell {m : ℕ} {v : Pt} (hv : v ≠ 0) (h1 : |v.1| ≤ m) (h2 : |v.2.1| ≤ m)
    (h3 : |v.2.2| ≤ m) : ∃ r ∈ Icc 1 m, v ∈ shell r := by
  obtain ⟨x, y, z⟩ := v
  have h0 : ¬ (x = 0 ∧ y = 0 ∧ z = 0) := by
    rintro ⟨rfl, rfl, rfl⟩
    exact hv rfl
  refine ⟨max x.natAbs (max y.natAbs z.natAbs), ?_, ?_⟩
  · simp only [Int.abs_eq_natAbs] at h1 h2 h3
    rw [mem_Icc]
    omega
  · simp only [shell, mem_sdiff, mem_product, mem_Icc, mem_Ioo]
    omega

/-- A progression with difference of maximum norm `r` has at most `m / r + 1` points in the
grid. -/
theorem card_progr_le {m r : ℕ} (hr : 1 ≤ r) {a v : Pt} (hv : v ∈ shell r) :
    #(progr m a v) ≤ m / r + 1 := by
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  have key : ∀ f : Pt → ℤ, (∀ c ∈ grid m, 0 ≤ f c ∧ f c < m) →
      (∀ i : ℤ, f (a + i • v) = f a + i * f v) → |f v| = r → #(progr m a v) ≤ m / r + 1 := by
    intro f hf hadd hfv
    have h := card_le_card_of_injOn (s := progr m a v) (t := Ico (0 : ℤ) ((m / r + 1 : ℕ) : ℤ))
      (fun c => f c / r)
      (fun c hc => by
        obtain ⟨h0, h1⟩ := hf c (mem_progr.1 hc).1
        have h2 := Int.ediv_le_ediv hr' h1.le
        have h3 := Int.ediv_nonneg h0 hr'.le
        simp only [coe_Ico, Set.mem_Ico]
        push_cast
        exact ⟨h3, by omega⟩)
      (fun c hc c' hc' h => by
        obtain ⟨-, i, rfl⟩ := mem_progr.1 hc
        obtain ⟨-, j, rfl⟩ := mem_progr.1 hc'
        simp only at h
        have e1 := Int.mul_ediv_add_emod (f (a + i • v)) r
        have e2 := Int.mul_ediv_add_emod (f (a + j • v)) r
        have l1 := Int.emod_nonneg (f (a + i • v)) hr'.ne'
        have l2 := Int.emod_nonneg (f (a + j • v)) hr'.ne'
        have u1 := Int.emod_lt_of_pos (f (a + i • v)) hr'
        have u2 := Int.emod_lt_of_pos (f (a + j • v)) hr'
        rw [h] at e1
        have hlt : |f (a + i • v) - f (a + j • v)| < r := by
          rw [abs_lt]
          constructor <;> linarith
        rw [hadd, hadd, show f a + i * f v - (f a + j * f v) = (i - j) * f v by ring, abs_mul,
          hfv] at hlt
        have hij : |i - j| < 1 := by
          by_contra! hge
          nlinarith
        rw [sub_eq_zero.1 (Int.abs_lt_one_iff.1 hij)])
    rwa [Int.card_Ico, sub_zero, Int.toNat_natCast] at h
  have hc : |v.1| = r ∨ |v.2.1| = r ∨ |v.2.2| = r := by
    simp only [shell, mem_sdiff, mem_product, mem_Icc, mem_Ioo] at hv
    simp only [Int.abs_eq_natAbs]
    omega
  rcases hc with h | h | h
  · exact key (fun c => c.1) (fun c hc => (mem_grid.1 hc).1) (fun i => by simp) h
  · exact key (fun c => c.2.1) (fun c hc => (mem_grid.1 hc).2.1) (fun i => by simp) h
  · exact key (fun c => c.2.2) (fun c hc => (mem_grid.1 hc).2.2) (fun i => by simp) h

/-- A nonzero integer vector is a multiple of a vector whose coordinates have an integer
combination equal to one. -/
theorem exists_primitive {x y z : ℤ} (h : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) :
    ∃ g p q r α β γ : ℤ, g ≠ 0 ∧ x = g * p ∧ y = g * q ∧ z = g * r ∧
      α * p + β * q + γ * r = 1 := by
  have e1 := Int.gcd_eq_gcd_ab y z
  have e2 := Int.gcd_eq_gcd_ab x (Int.gcd y z)
  have d1 : (Int.gcd x (Int.gcd y z) : ℤ) ∣ x := Int.gcd_dvd_left ..
  have d2 : (Int.gcd x (Int.gcd y z) : ℤ) ∣ Int.gcd y z := Int.gcd_dvd_right ..
  have d3 := d2.trans (Int.gcd_dvd_left y z)
  have d4 := d2.trans (Int.gcd_dvd_right y z)
  generalize (Int.gcd x (Int.gcd y z) : ℤ) = g at *
  have hg : g ≠ 0 := by
    rintro rfl
    exact h ⟨zero_dvd_iff.1 d1, zero_dvd_iff.1 d3, zero_dvd_iff.1 d4⟩
  obtain ⟨p, hp⟩ := d1
  obtain ⟨q, hq⟩ := d3
  obtain ⟨r, hr⟩ := d4
  refine ⟨g, p, q, r, Int.gcdA x (Int.gcd y z), Int.gcdB x (Int.gcd y z) * Int.gcdA y z,
    Int.gcdB x (Int.gcd y z) * Int.gcdB y z, hg, hp, hq, hr, mul_left_cancel₀ hg ?_⟩
  linear_combination -e2 - Int.gcdB x (Int.gcd y z) * e1 - Int.gcdA x (Int.gcd y z) * hp -
    Int.gcdB x (Int.gcd y z) * Int.gcdA y z * hq - Int.gcdB x (Int.gcd y z) * Int.gcdB y z * hr

/-- The integer points of a line through `a` and `b` form a progression. -/
theorem exists_direction {a b : Pt} (hab : a ≠ b) : ∃ v : Pt, v ≠ 0 ∧
    (∃ g : ℤ, g ≠ 0 ∧ b = a + g • v) ∧ ∀ c, Col a b c → ∃ i : ℤ, c = a + i • v := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  have hne : ¬ (b1 - a1 = 0 ∧ b2 - a2 = 0 ∧ b3 - a3 = 0) := by
    rintro ⟨h1, h2, h3⟩
    apply hab
    rw [sub_eq_zero.1 h1, sub_eq_zero.1 h2, sub_eq_zero.1 h3]
  obtain ⟨g, p, q, r, α, β, γ, hg, h1, h2, h3, hb⟩ := exists_primitive hne
  refine ⟨(p, q, r), ?_, ⟨g, hg, ?_⟩, ?_⟩
  · intro h
    simp only [Prod.mk_eq_zero] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp at hb
  · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨c1, c2, c3⟩ ⟨e1, e2, e3⟩
    simp only [h1, h2, h3] at e1 e2 e3
    have f1 : p * (c2 - a2) = (c1 - a1) * q := mul_left_cancel₀ hg (by linear_combination e1)
    have f2 : p * (c3 - a3) = (c1 - a1) * r := mul_left_cancel₀ hg (by linear_combination e2)
    have f3 : q * (c3 - a3) = (c2 - a2) * r := mul_left_cancel₀ hg (by linear_combination e3)
    refine ⟨α * (c1 - a1) + β * (c2 - a2) + γ * (c3 - a3), ?_⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (-(c1 - a1)) * hb - β * f1 - γ * f2
    · linear_combination (-(c2 - a2)) * hb + α * f1 - γ * f3
    · linear_combination (-(c3 - a3)) * hb + α * f2 + β * f3

/-- A quadruple of different grid points on a line lies in a progression whose difference has
maximum norm between `1` and `m`. -/
theorem exists_progr {m : ℕ} {a b c d : Pt} (ha : a ∈ grid m) (hb : b ∈ grid m)
    (hc : c ∈ grid m) (hd : d ∈ grid m) (h : Line4 a b c d) :
    ∃ r ∈ Icc 1 m, ∃ v ∈ shell r, b ∈ progr m a v ∧ c ∈ progr m a v ∧ d ∈ progr m a v := by
  obtain ⟨hab, -, -, -, -, -, hc', hd'⟩ := h
  obtain ⟨v, hv, ⟨g, hg, hbv⟩, hall⟩ := exists_direction hab
  have key : ∀ x y w : ℤ, (0 ≤ x ∧ x < m) → (0 ≤ y ∧ y < m) → y = x + g * w → |w| ≤ m := by
    intro x y w hx hy hyx
    have h1 : 1 ≤ |g| := Int.one_le_abs hg
    have h2 : |g| * |w| ≤ m := by
      rw [← abs_mul, abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    nlinarith [abs_nonneg w]
  have ha' := mem_grid.1 ha
  have hb' := mem_grid.1 hb
  obtain ⟨r, hr, hvr⟩ := exists_shell hv
    (key _ _ _ ha'.1 hb'.1 (by rw [hbv]; simp))
    (key _ _ _ ha'.2.1 hb'.2.1 (by rw [hbv]; simp))
    (key _ _ _ ha'.2.2 hb'.2.2 (by rw [hbv]; simp))
  exact ⟨r, hr, v, hvr, mem_progr.2 ⟨hb, g, hbv⟩, mem_progr.2 ⟨hc, hall c hc'⟩,
    mem_progr.2 ⟨hd, hall d hd'⟩⟩

/-- The number of ordered quadruples of different grid points on a line. -/
theorem card_line4_le {m : ℕ} (hm : 1 ≤ m) :
    (#{p ∈ grid m ×ˢ grid m ×ˢ grid m ×ˢ grid m | Line4 p.1 p.2.1 p.2.2.1 p.2.2.2} : ℝ) ≤
      500 * (m : ℝ) ^ 6 * (1 + Real.log m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hsub : {p ∈ grid m ×ˢ grid m ×ˢ grid m ×ˢ grid m | Line4 p.1 p.2.1 p.2.2.1 p.2.2.2} ⊆
      (grid m).biUnion fun a => (Icc 1 m).biUnion fun r => (shell r).biUnion fun v =>
        {a} ×ˢ progr m a v ×ˢ progr m a v ×ˢ progr m a v := by
    rintro ⟨a, b, c, d⟩ hp
    simp only [mem_filter, mem_product] at hp
    obtain ⟨⟨ha, hb, hc, hd⟩, h⟩ := hp
    obtain ⟨r, hr, v, hv, h1, h2, h3⟩ := exists_progr ha hb hc hd h
    simp only [mem_biUnion, mem_product, mem_singleton]
    exact ⟨a, ha, r, hr, v, hv, rfl, h1, h2, h3⟩
  have hnat : #{p ∈ grid m ×ˢ grid m ×ˢ grid m ×ˢ grid m |
      Line4 p.1 p.2.1 p.2.2.1 p.2.2.2} ≤
      ∑ a ∈ grid m, ∑ r ∈ Icc 1 m, ∑ v ∈ shell r, #(progr m a v) ^ 3 := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun a _ => ?_))
    refine card_biUnion_le.trans (sum_le_sum fun r _ => ?_)
    refine card_biUnion_le.trans (sum_le_sum fun v _ => ?_)
    simp only [card_product, card_singleton]
    exact le_of_eq (by ring)
  have hterm : ∀ a ∈ grid m, ∀ r ∈ Icc 1 m,
      ∑ v ∈ shell r, (#(progr m a v) : ℝ) ^ 3 ≤ 208 * (m : ℝ) ^ 3 * (r : ℝ)⁻¹ := by
    intro a _ r hr
    obtain ⟨hr1, hrm⟩ := mem_Icc.1 hr
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
    have hrm' : (r : ℝ) ≤ m := by exact_mod_cast hrm
    have h1 : ∀ v ∈ shell r, (#(progr m a v) : ℝ) ^ 3 ≤ (2 * m / r) ^ 3 := by
      intro v hv
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 3
      have h2 : (#(progr m a v) : ℝ) ≤ (m / r : ℕ) + 1 := by
        exact_mod_cast card_progr_le (m := m) (a := a) hr1 hv
      have h3 : ((m / r : ℕ) : ℝ) ≤ m / r := Nat.cast_div_le
      have h4 : (1 : ℝ) ≤ m / r := (one_le_div hr0).2 hrm'
      calc (#(progr m a v) : ℝ) ≤ m / r + m / r := by linarith
        _ = 2 * m / r := by ring
    calc ∑ v ∈ shell r, (#(progr m a v) : ℝ) ^ 3 ≤ #(shell r) * (2 * m / r : ℝ) ^ 3 := by
          simpa using sum_le_sum h1
      _ ≤ 26 * (r : ℝ) ^ 2 * (2 * m / r : ℝ) ^ 3 := by
          gcongr
          exact card_shell_le hr1
      _ = 208 * (m : ℝ) ^ 3 * (r : ℝ)⁻¹ := by
          field_simp
          ring
  have hharm : ∑ r ∈ Icc 1 m, (r : ℝ)⁻¹ ≤ 1 + Real.log m := by
    have h := harmonic_le_one_add_log m
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    exact h
  have hlog : 0 ≤ 1 + Real.log m := by
    have := Real.log_natCast_nonneg m
    linarith
  calc (#{p ∈ grid m ×ˢ grid m ×ˢ grid m ×ˢ grid m |
        Line4 p.1 p.2.1 p.2.2.1 p.2.2.2} : ℝ)
      ≤ ∑ a ∈ grid m, ∑ r ∈ Icc 1 m, ∑ v ∈ shell r, (#(progr m a v) : ℝ) ^ 3 := by
        exact_mod_cast hnat
    _ ≤ ∑ a ∈ grid m, ∑ r ∈ Icc 1 m, 208 * (m : ℝ) ^ 3 * (r : ℝ)⁻¹ :=
        sum_le_sum fun a ha => sum_le_sum fun r hr => hterm a ha r hr
    _ = 208 * (m : ℝ) ^ 6 * ∑ r ∈ Icc 1 m, (r : ℝ)⁻¹ := by
        rw [sum_const, card_grid, ← mul_sum, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ 208 * (m : ℝ) ^ 6 * (1 + Real.log m) := by gcongr
    _ ≤ 500 * (m : ℝ) ^ 6 * (1 + Real.log m) := by
        gcongr
        norm_num

end Erdos589

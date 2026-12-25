module

public import HexWind.Honeycomb

/-!
# Helper lemmas for windings

Coordinates of lattice points near the bottom row, half-edges, the winding sum of a closed
polygon around a point, and the local computation at a vertex of degree three that fixes the
orientation of a cycle closed by a walk.
-/

@[expose] public section

open Complex Real SelfAvoidingWalk

namespace HexWind

theorem midpoint_eq_half (a b : ℂ) : midpoint ℝ a b = (a + b) / 2 := by
  rw [midpoint_eq_smul_add, Complex.real_smul, invOf_eq_inv]
  push_cast
  ring

theorem div_I_re (z : ℂ) : (z / I).re = z.im := by
  rw [div_I]; simp

theorem div_neg_I_re (z : ℂ) : (z / -I).re = -z.im := by
  rw [div_neg, div_I]; simp

theorem inHalfPlane_I_iff (z : ℂ) : InHalfPlane I z ↔ 0 < z.im := by
  rw [InHalfPlane, div_I_re]

theorem inHalfPlane_neg_I_iff (z : ℂ) : InHalfPlane (-I) z ↔ z.im < 0 := by
  rw [InHalfPlane, div_neg_I_re, neg_pos]

theorem hexPos_re (a : ℤ × ℤ) : (hexPos a).re = Real.sqrt 3 / 2 * a.1 := rfl

theorem hexPos_im (a : ℤ × ℤ) :
    (hexPos a).im = 3 / 2 * a.2 - if Even (a.1 + a.2) then 0 else 1 / 2 := rfl

theorem hexPos_im_ge (a : ℤ × ℤ) : 3 / 2 * (a.2 : ℝ) - 1 / 2 ≤ (hexPos a).im := by
  rw [hexPos_im]; split_ifs <;> linarith

theorem hexPos_im_le (a : ℤ × ℤ) : (hexPos a).im ≤ 3 / 2 * (a.2 : ℝ) := by
  rw [hexPos_im]; split_ifs <;> linarith

/-- A vertex in a row `≥ 0` lies at height at least `-1/2`. -/
theorem hexPos_im_ge_of_row {a : ℤ × ℤ} (h : 0 ≤ a.2) : -1 / 2 ≤ (hexPos a).im := by
  have h1 := hexPos_im_ge a
  have h2 : (0 : ℝ) ≤ a.2 := by exact_mod_cast h
  linarith

/-- An edge going up a row is vertical, of length one. -/
theorem up_edge {a b : ℤ × ℤ} (h : hexagonalLattice.Adj a b) (hlt : a.2 < b.2) :
    b.2 = a.2 + 1 ∧ hexPos b = hexPos a + I ∧ (hexPos a).im = 3 / 2 * a.2 := by
  have h' : (|a.1 - b.1| = 1 ∧ a.2 = b.2) ∨
      (a.1 = b.1 ∧ |a.2 - b.2| = 1 ∧ Even (a.1 + min a.2 b.2)) := h
  rcases h' with ⟨_, h2⟩ | ⟨h1, h2, h3⟩
  · omega
  · have hb2 : b.2 = a.2 + 1 := by
      rcases (abs_eq (zero_le_one' ℤ)).mp h2 with h | h <;> omega
    rw [min_eq_left hlt.le] at h3
    have hb : b = (a.1, a.2 + 1) := Prod.ext h1.symm hb2
    have h3' : ¬Even (a.1 + (a.2 + 1)) := by
      rw [← add_assoc, Int.even_add_one]; exact not_not.mpr h3
    refine ⟨hb2, ?_, ?_⟩
    · rw [hb]
      apply Complex.ext
      · simp [hexPos_re]
      · rw [Complex.add_im, Complex.I_im, hexPos_im, hexPos_im]
        dsimp only
        rw [ite_eq_right h3', ite_eq_left h3]
        push_cast
        ring
    · rw [hexPos_im, ite_eq_left h3]; ring

theorem midPath_zero (v : ℕ → ℤ × ℤ) (m : ℕ) (e : ℤ × ℤ) :
    midPath v m e 0 = midpoint ℝ (hexPos (v 0)) (hexPos (v 1)) := by
  simp [midPath]

theorem midPath_of_le {v : ℕ → ℤ × ℤ} {m k : ℕ} (e : ℤ × ℤ) (hk : k ≠ 0) (hkm : k ≤ m) :
    midPath v m e k = hexPos (v k) := by
  simp [midPath, hk, hkm]

theorem midPath_of_lt {v : ℕ → ℤ × ℤ} {m k : ℕ} (e : ℤ × ℤ) (h : m < k) :
    midPath v m e k = midpoint ℝ (hexPos (v m)) (hexPos e) := by
  have hk : k ≠ 0 := by omega
  simp [midPath, hk, Nat.not_le.mpr h]

theorem arg_div_two_div (x y : ℂ) : arg (x / 2 / y) = arg (x / y) := by
  rw [show x / 2 / y = ((1 / 2 : ℝ) : ℂ) * (x / y) by push_cast; ring]
  exact arg_ofReal_mul (by norm_num) _

theorem arg_div_two_div_two (x y : ℂ) : arg (x / 2 / (y / 2)) = arg (x / y) := by
  rw [div_div_div_cancel_right₀ two_ne_zero x y]

theorem arg_div_I_eq_zero {z : ℂ} {r : ℝ} (hr : 0 < r) (h : z = r * I) : arg (z / I) = 0 := by
  rw [h, mul_div_assoc, div_self I_ne_zero, mul_one]
  exact arg_ofReal_of_nonneg hr.le

theorem arg_div_neg_I_eq_zero {z : ℂ} {r : ℝ} (hr : 0 < r) (h : z = r * -I) :
    arg (z / -I) = 0 := by
  rw [h, mul_div_assoc, div_self (neg_ne_zero.mpr I_ne_zero), mul_one]
  exact arg_ofReal_of_nonneg hr.le

/-- A real number seen from `I` and from `-I`. -/
theorem arg_ofReal_div_I_sub {r : ℝ} (hr : r ≠ 0) :
    arg ((r : ℂ) / I) - arg ((r : ℂ) / -I) = if 0 < r then -π else π := by
  rcases lt_or_gt_of_ne hr with h | h
  · rw [ite_eq_right (by linarith)]
    rw [show (r : ℂ) / I = ((-r : ℝ) : ℂ) * I by rw [div_I]; push_cast; ring,
      show (r : ℂ) / -I = ((-r : ℝ) : ℂ) * -I by rw [div_neg, div_I]; push_cast; ring,
      arg_ofReal_mul (by linarith), arg_ofReal_mul (by linarith), arg_I, arg_neg_I]
    ring
  · rw [ite_eq_left h]
    rw [show (r : ℂ) / I = (r : ℂ) * -I by rw [div_I]; ring,
      show (r : ℂ) / -I = (r : ℂ) * I by rw [div_neg, div_I]; ring,
      arg_ofReal_mul h, arg_ofReal_mul h, arg_I, arg_neg_I]
    ring

/-- The far end of an edge is not on its first half. -/
theorem not_mem_half_segment {A B : ℂ} (h : A ≠ B) : B ∉ segment ℝ A (midpoint ℝ A B) := by
  rintro ⟨a, b, ha, hb, hab, hB⟩
  rw [midpoint_eq_half, Complex.real_smul, Complex.real_smul] at hB
  apply h
  have hc : ((a + b / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; linarith
  have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
  have h0 : ((a + b / 2 : ℝ) : ℂ) * (A - B) = 0 := by
    push_cast
    linear_combination hB - B * hab'
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact absurd h1 hc
  · exact sub_eq_zero.mp h1

/-- The first half of an edge misses every edge that does not contain its first vertex. -/
theorem disjoint_half_segment {a b c d : ℤ × ℤ} (hab : hexagonalLattice.Adj a b)
    (hcd : hexagonalLattice.Adj c d) (hac : a ≠ c) (had : a ≠ d) :
    Disjoint (segment ℝ (hexPos a) (midpoint ℝ (hexPos a) (hexPos b)))
      (segment ℝ (hexPos c) (hexPos d)) := by
  have hsub : segment ℝ (hexPos a) (midpoint ℝ (hexPos a) (hexPos b)) ⊆
      segment ℝ (hexPos a) (hexPos b) :=
    (convex_segment _ _).segment_subset (left_mem_segment _ _ _) (midpoint_mem_segment _ _)
  have hnot : hexPos b ∉ segment ℝ (hexPos a) (midpoint ℝ (hexPos a) (hexPos b)) :=
    not_mem_half_segment (hexPos_injective.ne hab.ne)
  by_cases hbc : b = c
  · subst hbc
    rw [Set.disjoint_left]
    intro z hz hz'
    have hz2 : z ∈ segment ℝ (hexPos a) (hexPos b) ∩ segment ℝ (hexPos b) (hexPos d) :=
      ⟨hsub hz, hz'⟩
    rw [segment_inter_segment_of_adj hab hcd had, Set.mem_singleton_iff] at hz2
    exact hnot (hz2 ▸ hz)
  by_cases hbd : b = d
  · subst hbd
    rw [Set.disjoint_left]
    intro z hz hz'
    rw [segment_symm] at hz'
    have hz2 : z ∈ segment ℝ (hexPos a) (hexPos b) ∩ segment ℝ (hexPos b) (hexPos c) :=
      ⟨hsub hz, hz'⟩
    rw [segment_inter_segment_of_adj hab hcd.symm hac, Set.mem_singleton_iff] at hz2
    exact hnot (hz2 ▸ hz)
  exact (disjoint_segment_of_adj hab hcd hac had hbc hbd).mono_left hsub

/-- The angle swept around `c` by the closed polygon `z 0, …, z n`. -/
noncomputable def windSum (z : ℕ → ℂ) (n : ℕ) (c : ℂ) : ℝ :=
  ∑ k ∈ Finset.range n, arg ((z (k + 1) - c) / (z k - c))

/-- The winding sum does not change along a segment that misses the polygon. -/
theorem windSum_eq_of_disjoint {z : ℕ → ℂ} {n : ℕ} (hz : z n = z 0) {c c' : ℂ}
    (h : ∀ k < n, Disjoint (segment ℝ c c') (segment ℝ (z k) (z (k + 1)))) :
    windSum z n c' = windSum z n c := by
  have := sum_arg_sub_center z n h
  rw [hz, sub_self] at this
  exact sub_eq_zero.mp this

/-- The winding sum around a point on one side of the polygon is zero. -/
theorem windSum_eq_zero {z : ℕ → ℂ} {n : ℕ} (hz : z n = z 0) {c h : ℂ}
    (hh : ∀ k ≤ n, InHalfPlane h (z k - c)) : windSum z n c = 0 := by
  have := sum_arg_div_eq_of_inHalfPlane (fun k => z k - c) hh
  rw [windSum, this, hz, sub_self]

/-- The winding sum does not change along a polygonal path that misses the polygon. -/
theorem windSum_path {z : ℕ → ℂ} {n : ℕ} (hz : z n = z 0) (q : ℕ → ℂ) (s : ℕ)
    (h : ∀ r < s, ∀ k < n,
      Disjoint (segment ℝ (q r) (q (r + 1))) (segment ℝ (z k) (z (k + 1)))) :
    windSum z n (q s) = windSum z n (q 0) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [windSum_eq_of_disjoint hz (h s (Nat.lt_succ_self s)), ih fun r hr => h r (by omega)]

/-- The sign of the argument of a quotient is the sign of the imaginary part. -/
theorem arg_div_sign {z w : ℂ} {y : ℝ} (hw : w ≠ 0)
    (h : 0 < (z.im * w.re - z.re * w.im) * y) : 0 < arg (z / w) * y := by
  have hN : 0 < normSq w := Complex.normSq_pos.mpr hw
  have him : (z / w).im = (z.im * w.re - z.re * w.im) / normSq w := by
    rw [Complex.div_im]; ring
  have h' : 0 < (z / w).im * y := by
    rw [him, div_mul_eq_mul_div]; exact div_pos h hN
  rcases lt_trichotomy y 0 with hy | hy | hy
  · have h1 : (z / w).im < 0 := by nlinarith
    have h2 := Complex.arg_neg_iff.mpr h1
    exact mul_pos_of_neg_of_neg h2 hy
  · rw [hy, mul_zero] at h'; exact absurd h' (lt_irrefl 0)
  · have him0 : 0 < (z / w).im := by nlinarith
    have h1 : 0 ≤ arg (z / w) := Complex.arg_nonneg_iff.mpr him0.le
    have h2 : arg (z / w) ≠ 0 := fun h0 => by
      rw [Complex.arg_eq_zero_iff] at h0; linarith [h0.2]
    exact mul_pos (lt_of_le_of_ne h1 (Ne.symm h2)) hy

theorem eq_of_pm {A c y : ℝ} (hc : 0 < c) (hA : A = c ∨ A = -c) (h : 0 < A * y) :
    (0 < y → A = c) ∧ (y < 0 → A = -c) := by
  rcases hA with rfl | rfl
  · exact ⟨fun _ => rfl, fun hy => by exfalso; nlinarith⟩
  · exact ⟨fun hy => by exfalso; nlinarith, fun _ => rfl⟩

theorem ne_zero_of_re {w : ℂ} (h : w.re ≠ 0) : w ≠ 0 := fun hw => h (by rw [hw]; rfl)

/-- The local computation at a vertex `V` with neighbours `P₁, P₂, P₃`. If the turning `Λ` of a
cycle through `P₃, V, P₂` is given by Hopf's formula at `V`, and the angle `Φ` swept from `V` by
the rest of the cycle is related to the angles at `p` (the midpoint of the edge to `P₁`) as stated,
then the orientation of the cycle is fixed by the side on which `P₁` lies. -/
theorem local_return {V P₁ P₂ P₃ : ℂ} (h₁ : ‖P₁ - V‖ = 1) (h₂ : ‖P₂ - V‖ = 1)
    (h₃ : ‖P₃ - V‖ = 1) (hsum : P₁ + P₂ + P₃ = 3 * V)
    (hA₁ : arg ((P₂ - V) / (V - P₁)) = π / 3 ∨ arg ((P₂ - V) / (V - P₁)) = -(π / 3))
    (hA₂ : arg ((P₃ - V) / (V - P₁)) = π / 3 ∨ arg ((P₃ - V) / (V - P₁)) = -(π / 3))
    (hA₃ : arg ((P₂ - V) / (V - P₃)) = π / 3 ∨ arg ((P₂ - V) / (V - P₃)) = -(π / 3))
    {Λ Φ : ℝ} (hΛ : Λ = 2 * π ∨ Λ = -(2 * π))
    (hΛΦ : Λ = 2 * Φ + 2 * arg ((P₂ - V) / (V - P₃)))
    (hΦ : Φ = -arg ((V - midpoint ℝ P₁ V) / (P₃ - midpoint ℝ P₁ V)) -
      arg ((P₂ - midpoint ℝ P₁ V) / (V - midpoint ℝ P₁ V)) -
      arg ((P₃ - midpoint ℝ P₁ V) / (P₃ - V)) + arg ((P₂ - midpoint ℝ P₁ V) / (P₂ - V))) :
    arg ((P₂ - V) / (V - P₁)) + Λ - arg ((P₂ - V) / (V - P₃)) =
      4 * arg ((P₃ - V) / (V - P₁)) := by
  obtain ⟨u, rfl⟩ : ∃ u, P₁ = V + u := ⟨P₁ - V, by ring⟩
  have hu1 : ‖u‖ = 1 := by simpa using h₁
  have hu : u ≠ 0 := by rintro rfl; simp at hu1
  obtain ⟨r, rfl⟩ : ∃ r, P₂ = V + r * u := ⟨(P₂ - V) / u, by rw [div_mul_cancel₀ _ hu]; ring⟩
  obtain rfl : P₃ = V - (1 + r) * u := by linear_combination hsum
  have hr1 : ‖r‖ = 1 := by simpa [hu1] using h₂
  have hr2 : ‖1 + r‖ = 1 := by
    rw [show V - (1 + r) * u - V = -((1 + r) * u) by ring, norm_neg, norm_mul, hu1,
      mul_one] at h₃
    exact h₃
  have hn1 : r.re * r.re + r.im * r.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hr1]; norm_num
  have hn2 : (1 + r.re) * (1 + r.re) + r.im * r.im = 1 := by
    have := Complex.normSq_eq_norm_sq (1 + r)
    rw [hr2, Complex.normSq_apply] at this
    simpa using this
  have hre : r.re = -1 / 2 := by nlinarith
  have hy : r.im * r.im = 3 / 4 := by rw [hre] at hn1; linarith
  have hy0 : r.im ≠ 0 := by rintro h; rw [h] at hy; norm_num at hy
  have hp : midpoint ℝ (V + u) V = V + u / 2 := by rw [midpoint_eq_half]; ring
  rw [hp] at hΦ
  have e1 : (V + r * u - V) / (V - (V + u)) = r / (-1) := by
    rw [show V + r * u - V = r * u by ring, show V - (V + u) = (-1) * u by ring,
      mul_div_mul_right _ _ hu]
  have e2 : (V - (1 + r) * u - V) / (V - (V + u)) = (-1 - r) / (-1) := by
    rw [show V - (1 + r) * u - V = (-1 - r) * u by ring, show V - (V + u) = (-1) * u by ring,
      mul_div_mul_right _ _ hu]
  have e3 : (V + r * u - V) / (V - (V - (1 + r) * u)) = r / (1 + r) := by
    rw [show V + r * u - V = r * u by ring, show V - (V - (1 + r) * u) = (1 + r) * u by ring,
      mul_div_mul_right _ _ hu]
  have e4 : (V - (V + u / 2)) / (V - (1 + r) * u - (V + u / 2)) = (-1 / 2) / (-3 / 2 - r) := by
    rw [show V - (V + u / 2) = (-1 / 2) * u by ring,
      show V - (1 + r) * u - (V + u / 2) = (-3 / 2 - r) * u by ring, mul_div_mul_right _ _ hu]
  have e5 : (V + r * u - (V + u / 2)) / (V - (V + u / 2)) = (r - 1 / 2) / (-1 / 2) := by
    rw [show V + r * u - (V + u / 2) = (r - 1 / 2) * u by ring,
      show V - (V + u / 2) = (-1 / 2) * u by ring, mul_div_mul_right _ _ hu]
  have e6 : (V - (1 + r) * u - (V + u / 2)) / (V - (1 + r) * u - V) =
      (-3 / 2 - r) / (-1 - r) := by
    rw [show V - (1 + r) * u - (V + u / 2) = (-3 / 2 - r) * u by ring,
      show V - (1 + r) * u - V = (-1 - r) * u by ring, mul_div_mul_right _ _ hu]
  have e7 : (V + r * u - (V + u / 2)) / (V + r * u - V) = (r - 1 / 2) / r := by
    rw [show V + r * u - (V + u / 2) = (r - 1 / 2) * u by ring,
      show V + r * u - V = r * u by ring, mul_div_mul_right _ _ hu]
  rw [e4, e5, e6, e7] at hΦ
  rw [e1] at hA₁ ⊢
  rw [e2] at hA₂ ⊢
  rw [e3] at hA₃ hΛΦ ⊢
  have s1 : 0 < arg (r / (-1)) * (-r.im) :=
    arg_div_sign (by norm_num) (by simp; nlinarith)
  have s2 : 0 < arg ((-1 - r) / (-1)) * r.im :=
    arg_div_sign (by norm_num) (by simp; nlinarith)
  have s3 : 0 < arg (r / (1 + r)) * r.im :=
    arg_div_sign (ne_zero_of_re (by norm_num [hre])) (by simp [hre]; nlinarith)
  have s4 : 0 < arg ((-1 / 2) / (-3 / 2 - r)) * (-r.im) :=
    arg_div_sign (ne_zero_of_re (by norm_num [hre])) (by simp [hre]; nlinarith)
  have s5 : 0 < arg ((r - 1 / 2) / (-1 / 2)) * (-r.im) :=
    arg_div_sign (by norm_num) (by simp [hre]; nlinarith)
  have s6 : 0 < arg ((-3 / 2 - r) / (-1 - r)) * (-r.im) :=
    arg_div_sign (ne_zero_of_re (by norm_num [hre])) (by simp [hre]; nlinarith)
  have s7 : 0 < arg ((r - 1 / 2) / r) * r.im :=
    arg_div_sign (ne_zero_of_re (by norm_num [hre])) (by simp [hre]; nlinarith)
  have key : 0 < Λ * r.im := by
    have : Λ * r.im = 2 * (arg ((-1 / 2) / (-3 / 2 - r)) * (-r.im)) +
        2 * (arg ((r - 1 / 2) / (-1 / 2)) * (-r.im)) +
        2 * (arg ((-3 / 2 - r) / (-1 - r)) * (-r.im)) +
        2 * (arg ((r - 1 / 2) / r) * r.im) + 2 * (arg (r / (1 + r)) * r.im) := by
      rw [hΛΦ, hΦ]; ring
    rw [this]; linarith
  have hπ : 0 < π / 3 := by positivity
  have h2π : 0 < 2 * π := by positivity
  rcases lt_or_gt_of_ne hy0 with hneg | hpos
  · rw [(eq_of_pm hπ hA₁ s1).1 (by linarith), (eq_of_pm hπ hA₂ s2).2 hneg,
      (eq_of_pm hπ hA₃ s3).2 hneg, (eq_of_pm h2π hΛ key).2 hneg]
    ring
  · rw [(eq_of_pm hπ hA₁ s1).2 (by linarith), (eq_of_pm hπ hA₂ s2).1 hpos,
      (eq_of_pm hπ hA₃ s3).1 hpos, (eq_of_pm h2π hΛ key).1 hpos]
    ring

end HexWind

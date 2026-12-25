module

public import Mathlib

/-!
# Arguments in half-planes

`InHalfPlane h z` says that `z` makes an acute angle with `h`. Within such a half-plane the
argument of a quotient is a difference of arguments, so sums of arguments of consecutive quotients
telescope. Two disjoint segments are separated by a line, so all differences of their points lie
in one open half-plane.
-/

@[expose] public section

open Complex Real

namespace HexWind

/-- `z` lies in the open half-plane of the vectors that make an acute angle with `h`. -/
def InHalfPlane (h z : ℂ) : Prop := 0 < (z / h).re

theorem InHalfPlane.ne_zero {h z : ℂ} (hz : InHalfPlane h z) : z ≠ 0 := by
  rintro rfl
  simp [InHalfPlane] at hz

theorem InHalfPlane.dir_ne_zero {h z : ℂ} (hz : InHalfPlane h z) : h ≠ 0 := by
  rintro rfl
  simp [InHalfPlane] at hz

theorem InHalfPlane.add {h z w : ℂ} (hz : InHalfPlane h z) (hw : InHalfPlane h w) :
    InHalfPlane h (z + w) := by
  unfold InHalfPlane at *
  rw [add_div, add_re]
  linarith

theorem InHalfPlane.smul {h z : ℂ} {t : ℝ} (hz : InHalfPlane h z) (ht : 0 < t) :
    InHalfPlane h (t • z) := by
  unfold InHalfPlane at *
  rw [Complex.real_smul, mul_div_assoc, re_ofReal_mul]
  positivity

theorem inHalfPlane_neg_neg {h z : ℂ} : InHalfPlane (-h) (-z) ↔ InHalfPlane h z := by
  unfold InHalfPlane
  rw [neg_div_neg_eq]

theorem inHalfPlane_self {h : ℂ} (hh : h ≠ 0) : InHalfPlane h h := by
  unfold InHalfPlane
  rw [div_self hh, one_re]
  exact one_pos

theorem InHalfPlane.abs_arg_lt {h z : ℂ} (hz : InHalfPlane h z) : |arg (z / h)| < π / 2 := by
  exact abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)

/-- The argument of a quotient is the difference of the arguments relative to `h`, provided these
differ by less than `π`. -/
theorem arg_div_eq_sub_of_abs_lt {h a b : ℂ} (hh : h ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hlt : |arg (b / h) - arg (a / h)| < π) : arg (b / a) = arg (b / h) - arg (a / h) := by
  have hah : a / h ≠ 0 := div_ne_zero ha hh
  have hbh : b / h ≠ 0 := div_ne_zero hb hh
  have e : b / a = (b / h) / (a / h) := by field_simp
  have key : ((arg (b / a) : ℝ) : Real.Angle) =
      ((arg (b / h) - arg (a / h) : ℝ) : Real.Angle) := by
    rw [e, arg_div_coe_angle hbh hah, Real.Angle.coe_sub]
  have h1 := congrArg Real.Angle.toReal key
  rw [arg_coe_angle_toReal_eq_arg] at h1
  rw [h1, Real.Angle.toReal_coe_eq_self_iff]
  rw [abs_lt] at hlt
  exact ⟨hlt.1, hlt.2.le⟩

/-- In an open half-plane the argument of a quotient is the difference of the arguments. -/
theorem arg_div_eq_sub {h a b : ℂ} (ha : InHalfPlane h a) (hb : InHalfPlane h b) :
    arg (b / a) = arg (b / h) - arg (a / h) := by
  apply arg_div_eq_sub_of_abs_lt ha.dir_ne_zero ha.ne_zero hb.ne_zero
  have h1 := ha.abs_arg_lt
  have h2 := hb.abs_arg_lt
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith

/-- Three vectors in an open half-plane: the angles add up. -/
theorem arg_div_add_arg_div {h a b c : ℂ} (ha : InHalfPlane h a) (hb : InHalfPlane h b)
    (hc : InHalfPlane h c) : arg (b / a) + arg (c / b) = arg (c / a) := by
  rw [arg_div_eq_sub ha hb, arg_div_eq_sub hb hc, arg_div_eq_sub ha hc]
  ring

/-- Four vectors in an open half-plane: the two ways from `a` to `c` give the same angle. -/
theorem arg_div_add_arg_div_eq {h a b c d : ℂ} (ha : InHalfPlane h a) (hb : InHalfPlane h b)
    (hc : InHalfPlane h c) (hd : InHalfPlane h d) :
    arg (b / a) + arg (c / b) = arg (d / a) + arg (c / d) := by
  rw [arg_div_add_arg_div ha hb hc, arg_div_add_arg_div ha hd hc]

/-- Two disjoint closed segments: all differences of their points lie in one open half-plane. -/
theorem exists_inHalfPlane_sub_of_disjoint {u₁ u₂ w₁ w₂ : ℂ}
    (h : Disjoint (segment ℝ u₁ u₂) (segment ℝ w₁ w₂)) :
    ∃ c : ℂ, ∀ u ∈ segment ℝ u₁ u₂, ∀ w ∈ segment ℝ w₁ w₂, InHalfPlane c (w - u) := by
  have hc₁ : IsCompact (segment ℝ u₁ u₂) := by
    rw [← convexHull_pair (𝕜 := ℝ)]
    exact (Set.toFinite _).isCompact_convexHull ℝ
  have hc₂ : IsCompact (segment ℝ w₁ w₂) := by
    rw [← convexHull_pair (𝕜 := ℝ)]
    exact (Set.toFinite _).isCompact_convexHull ℝ
  obtain ⟨f, s, t, hs, hst, ht⟩ := geometric_hahn_banach_compact_closed (convex_segment u₁ u₂)
    hc₁ (convex_segment w₁ w₂) hc₂.isClosed h
  have hf : ∀ z : ℂ, f z = z.re * f 1 + z.im * f I := by
    intro z
    have hz : z = z.re • (1 : ℂ) + z.im • I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  set c : ℂ := (f 1 : ℂ) + (f I : ℂ) * I with hcdef
  have hcre : c.re = f 1 := by simp [c]
  have hcim : c.im = f I := by simp [c]
  have hlt : f u₁ < f w₁ := by
    have := hs u₁ (left_mem_segment ℝ u₁ u₂)
    have := ht w₁ (left_mem_segment ℝ w₁ w₂)
    linarith
  have hc0 : c ≠ 0 := by
    intro h0
    have h1 : f 1 = 0 := by rw [← hcre, h0, zero_re]
    have h2 : f I = 0 := by rw [← hcim, h0, zero_im]
    rw [hf u₁, hf w₁, h1, h2] at hlt
    simp at hlt
  refine ⟨c, fun u hu w hw => ?_⟩
  unfold InHalfPlane
  rw [div_re]
  have hpos : 0 < normSq c := normSq_pos.mpr hc0
  have hfu := hs u hu
  have hfw := ht w hw
  rw [hf] at hfu hfw
  have : 0 < (w - u).re * c.re + (w - u).im * c.im := by
    rw [hcre, hcim, sub_re, sub_im]
    nlinarith
  rw [← add_div]
  apply div_pos _ hpos
  linarith

/-- Telescoping of arguments, when consecutive arguments relative to `h` differ by less than
`π`. -/
theorem sum_arg_div_eq_of_abs_lt (w : ℕ → ℂ) {h : ℂ} {m : ℕ} (hh : h ≠ 0)
    (hw : ∀ k ≤ m, w k ≠ 0) (hstep : ∀ k < m, |arg (w (k + 1) / h) - arg (w k / h)| < π) :
    ∑ k ∈ Finset.range m, arg (w (k + 1) / w k) = arg (w m / h) - arg (w 0 / h) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (fun k hk => hw k (by omega)) (fun k hk => hstep k (by omega)),
      arg_div_eq_sub_of_abs_lt hh (hw m (by omega)) (hw (m + 1) le_rfl) (hstep m (by omega))]
    ring

/-- Telescoping of arguments in an open half-plane. -/
theorem sum_arg_div_eq_of_inHalfPlane (w : ℕ → ℂ) {h : ℂ} {m : ℕ}
    (hw : ∀ k ≤ m, InHalfPlane h (w k)) :
    ∑ k ∈ Finset.range m, arg (w (k + 1) / w k) = arg (w m / h) - arg (w 0 / h) := by
  have hh : h ≠ 0 := (hw 0 (Nat.zero_le _)).dir_ne_zero
  apply sum_arg_div_eq_of_abs_lt w hh (fun k hk => (hw k hk).ne_zero)
  intro k hk
  have h1 := (hw k hk.le).abs_arg_lt
  have h2 := (hw (k + 1) hk).abs_arg_lt
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith

end HexWind

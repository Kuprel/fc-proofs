module

public import HexWind.Vertex

/-!
# The boundary identity in a trapezoid

`trap T L` is the trapezoid `{0 ≤ y ≤ T, x - y ≤ L, -L ≤ x + y}`. For even `L ≥ 2` its slanted
sides consist of even vertices, so a walk leaves it in one of four ways: up from row `T`, down from
row `0`, or sideways through one of the two slanted sides. The turning of a walk that leaves is
fixed by the way it leaves (`wturn_exit_top`, `wturn_exit_bottom`, `wturn_exit_right`,
`wturn_exit_left`). Summing the vertex relation over the vertices of the trapezoid, the terms of the
walks that do not leave cancel in pairs, and the walk `[v₀, v₁]` and the walks that leave remain:
`1 = B + cos(3π/8) A + cos(π/4) E`, where `A`, `B` and `E` are the weighted counts of the walks that
leave through the bottom, the top and the slanted sides.
-/

@[expose] public section

open Complex Real SelfAvoidingWalk

namespace HexWind

/-- The trapezoid `{0 ≤ y ≤ T, x - y ≤ L, -L ≤ x + y}`. -/
def trap (T L : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-((L : ℤ) + T)) ((L : ℤ) + T) ×ˢ Finset.Icc (0 : ℤ) T).filter
    (fun v => v.1 - v.2 ≤ L ∧ -(L : ℤ) ≤ v.1 + v.2)

/-- The horizontal strip of the rows `0, …, T`. -/
def strip (T : ℕ) : Set (ℤ × ℤ) := {v | 0 ≤ v.2 ∧ v.2 ≤ T}


theorem mem_trap {T L : ℕ} {v : ℤ × ℤ} :
    v ∈ trap T L ↔ 0 ≤ v.2 ∧ v.2 ≤ T ∧ v.1 - v.2 ≤ L ∧ -(L : ℤ) ≤ v.1 + v.2 := by
  simp only [trap, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

/-- The weighted count of the walks in `trap T L` that leave through the bottom. -/
noncomputable def asum (T L : ℕ) : ℝ :=
  ∑ w ∈ (walks (trap T L)).filter (fun w => (endB w).2 = -1), xc ^ nv w

/-- The weighted count of the walks in `trap T L` that leave through the top. -/
noncomputable def bsum (T L : ℕ) : ℝ :=
  ∑ w ∈ (walks (trap T L)).filter (fun w => (endB w).2 = T + 1), xc ^ nv w

/-- The weighted count of the walks in `trap T L` that leave through a slanted side. -/
noncomputable def esum (T L : ℕ) : ℝ :=
  ∑ w ∈ (walks (trap T L)).filter
      (fun w => 0 ≤ (endB w).2 ∧ (endB w).2 ≤ T ∧ endB w ∉ trap T L), xc ^ nv w

/-! ### Walks in the trapezoid -/

private theorem endA_nil : endA [v₀, v₁] = v₀ := rfl

private theorem endB_nil : endB [v₀, v₁] = v₁ := rfl

private theorem walk_nv_pos {D : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} (hw : IsWalk D w)
    (h : w ≠ [v₀, v₁]) : 1 ≤ nv w := by
  obtain ⟨r, rfl⟩ := hw.start
  rcases r with _ | ⟨a, r⟩
  · exact absurd rfl h
  · simp [nv]

private theorem endA_mem {D : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} (hw : IsWalk D w)
    (h : w ≠ [v₀, v₁]) : endA w ∈ D := by
  rw [endA_eq_wseq hw.two_le_length]
  exact hw.wseq_mem (walk_nv_pos hw h) le_rfl

private theorem adj_ends {D : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} (hw : IsWalk D w) :
    hexagonalLattice.Adj (endA w) (endB w) := by
  have h2 := hw.two_le_length
  rw [endA_eq_wseq h2, endB_eq_wseq h2]
  exact hw.adj (by unfold nv; omega)

private theorem endB_ne_prev {D : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} (hw : IsWalk D w)
    (hm : 1 ≤ nv w) : endB w ≠ wseq w (nv w - 1) := by
  have h2 := hw.two_le_length
  rw [endB_eq_wseq h2]
  have := hw.noRev (nv w - 1) (by unfold nv at *; omega)
  rw [show nv w - 1 + 2 = nv w + 1 by omega] at this
  exact fun h => this h.symm

private theorem v₀_nmem {T L : ℕ} : v₀ ∉ trap T L := by
  intro h
  have := (mem_trap.1 h).1
  change (0 : ℤ) ≤ -1 at this
  omega

private theorem v₁_mem {T L : ℕ} (hL2 : 2 ≤ L) : v₁ ∈ trap T L := by
  rw [mem_trap]
  change (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ T ∧ (1 : ℤ) - 0 ≤ L ∧ -(L : ℤ) ≤ 1 + 0
  omega

private theorem walk_hyps {T L : ℕ} {w : List (ℤ × ℤ)} (hw : IsWalk (trap T L) w) :
    (∀ k < nv w, hexagonalLattice.Adj (wseq w k) (wseq w (k + 1))) ∧
    Set.InjOn (wseq w) (Set.Icc 0 (nv w)) ∧ (wseq w 0).2 = -1 ∧
    (∀ k, 1 ≤ k → k ≤ nv w → 0 ≤ (wseq w k).2 ∧ (wseq w k).2 ≤ T) ∧
    hexagonalLattice.Adj (wseq w (nv w)) (endB w) := by
  have h2 := hw.two_le_length
  refine ⟨fun k hk => hw.adj (by unfold nv at hk; omega), hw.injOn v₀_nmem,
    by rw [hw.wseq_zero]; rfl, fun k h1 h3 => ?_, ?_⟩
  · have := mem_trap.1 (hw.wseq_mem h1 h3)
    exact ⟨this.1, this.2.1⟩
  · rw [← endA_eq_wseq h2]; exact adj_ends hw

private theorem row_close {A B : ℤ × ℤ} (h : hexagonalLattice.Adj A B) :
    A.2 - 1 ≤ B.2 ∧ B.2 ≤ A.2 + 1 := by
  rcases hexagonalLattice_adj_iff.1 h with h | h | ⟨-, h⟩ | ⟨-, h⟩ <;> subst h <;>
    constructor <;> dsimp only <;> omega

/-- A neighbour beyond the right side `x - y = L` of a vertex on the near side of it. -/
private theorem right_step {L : ℤ} (hL : L % 2 = 0) {A B : ℤ × ℤ}
    (hadj : hexagonalLattice.Adj A B) (hA : A.1 - A.2 ≤ L) (hB : L < B.1 - B.2) :
    A.1 - A.2 = L ∧ (A.1 + A.2) % 2 = 0 ∧ B = (A.1 + 1, A.2) := by
  obtain ⟨a, b⟩ := A
  obtain ⟨c, d⟩ := B
  rcases hexagonalLattice_adj_iff.1 hadj with h | h | ⟨h1, h⟩ | ⟨h1, h⟩
  all_goals simp only [Prod.mk.injEq, Int.even_iff] at *
  all_goals omega

/-- A neighbour beyond the left side `x + y = -L` of a vertex on the near side of it. -/
private theorem left_step {L : ℤ} (hL : L % 2 = 0) {A B : ℤ × ℤ}
    (hadj : hexagonalLattice.Adj A B) (hA : -L ≤ A.1 + A.2) (hB : B.1 + B.2 < -L) :
    A.1 + A.2 = -L ∧ (A.1 + A.2) % 2 = 0 ∧ B = (A.1 - 1, A.2) := by
  obtain ⟨a, b⟩ := A
  obtain ⟨c, d⟩ := B
  rcases hexagonalLattice_adj_iff.1 hadj with h | h | ⟨h1, h⟩ | ⟨h1, h⟩
  all_goals simp only [Prod.mk.injEq, Int.even_iff] at *
  all_goals omega

/-! ### The directions of the slanted exits -/

/-- The direction `e^{-iπ/6}` of a step to the right from an even vertex. -/
private noncomputable def dR : ℂ := ⟨Real.sqrt 3 / 2, -1 / 2⟩

/-- The direction `e^{-5iπ/6}` of a step to the left from an even vertex. -/
private noncomputable def dL : ℂ := ⟨-(Real.sqrt 3 / 2), -1 / 2⟩

private theorem s3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

private theorem dR_ne : dR ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [dR, Complex.zero_im] at this
  norm_num at this

private theorem dL_ne : dL ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [dL, Complex.zero_im] at this
  norm_num at this

private theorem dR_inv : dR⁻¹ = ⟨Real.sqrt 3 / 2, 1 / 2⟩ := by
  apply inv_eq_of_mul_eq_one_right
  apply Complex.ext
  · simp only [dR, Complex.mul_re, Complex.one_re]; linear_combination s3 / 4
  · simp only [dR, Complex.mul_im, Complex.one_im]; ring

private theorem dL_inv : dL⁻¹ = ⟨-(Real.sqrt 3 / 2), 1 / 2⟩ := by
  apply inv_eq_of_mul_eq_one_right
  apply Complex.ext
  · simp only [dL, Complex.mul_re, Complex.one_re]; linear_combination s3 / 4
  · simp only [dL, Complex.mul_im, Complex.one_im]; ring

private theorem hexPos_right {A : ℤ × ℤ} (h : (A.1 + A.2) % 2 = 0) :
    hexPos (A.1 + 1, A.2) = hexPos A + dR := by
  obtain ⟨a, b⟩ := A
  have h1 : Even (a + b) := Int.even_iff.2 h
  have h2 : ¬Even (a + 1 + b) := by rw [Int.even_iff]; simp only at h; omega
  apply Complex.ext <;> simp [hexPos, dR, h1, h2] <;> ring

private theorem hexPos_left {A : ℤ × ℤ} (h : (A.1 + A.2) % 2 = 0) :
    hexPos (A.1 - 1, A.2) = hexPos A + dL := by
  obtain ⟨a, b⟩ := A
  have h1 : Even (a + b) := Int.even_iff.2 h
  have h2 : ¬Even (a - 1 + b) := by rw [Int.even_iff]; simp only at h; omega
  apply Complex.ext <;> simp [hexPos, dL, h1, h2] <;> ring

private theorem re_hexPos_div_dR (v : ℤ × ℤ) :
    (hexPos v / dR).re = 3 / 4 * ((v.1 : ℝ) - v.2) + (if Even (v.1 + v.2) then 0 else 1 / 4) := by
  rw [div_eq_mul_inv, dR_inv, Complex.mul_re, hexPos_re, hexPos_im]
  dsimp only
  split_ifs <;> linear_combination (v.1 : ℝ) / 4 * s3

private theorem re_hexPos_div_dL (v : ℤ × ℤ) :
    (hexPos v / dL).re =
      -(3 / 4) * ((v.1 : ℝ) + v.2) + (if Even (v.1 + v.2) then 0 else 1 / 4) := by
  rw [div_eq_mul_inv, dL_inv, Complex.mul_re, hexPos_re, hexPos_im]
  dsimp only
  split_ifs <;> linear_combination -(v.1 : ℝ) / 4 * s3

private theorem re_div_dR_le {L : ℤ} (hL : L % 2 = 0) {v : ℤ × ℤ} (hv : v.1 - v.2 ≤ L) :
    (hexPos v / dR).re ≤ 3 / 4 * L := by
  rw [re_hexPos_div_dR]
  split_ifs with h
  · have : ((v.1 : ℝ) - v.2) ≤ L := by exact_mod_cast hv
    linarith
  · rw [Int.even_iff] at h
    have h' : v.1 - v.2 ≤ L - 1 := by omega
    have : ((v.1 : ℝ) - v.2) ≤ L - 1 := by exact_mod_cast h'
    linarith

private theorem re_div_dL_le {L : ℤ} (hL : L % 2 = 0) {v : ℤ × ℤ} (hv : -L ≤ v.1 + v.2) :
    (hexPos v / dL).re ≤ 3 / 4 * L := by
  rw [re_hexPos_div_dL]
  split_ifs with h
  · have : (-L : ℝ) ≤ (v.1 : ℝ) + v.2 := by exact_mod_cast hv
    linarith
  · rw [Int.even_iff] at h
    have h' : -L + 1 ≤ v.1 + v.2 := by omega
    have : (-L + 1 : ℝ) ≤ (v.1 : ℝ) + v.2 := by exact_mod_cast h'
    linarith

private theorem re_div_dR_eq {L : ℤ} (hL : L % 2 = 0) {v : ℤ × ℤ} (hv : v.1 - v.2 = L) :
    (hexPos v / dR).re = 3 / 4 * L := by
  rw [re_hexPos_div_dR, ite_eq_left (Int.even_iff.2 (by omega))]
  have : ((v.1 : ℝ) - v.2) = L := by exact_mod_cast hv
  rw [this]; ring

private theorem re_div_dL_eq {L : ℤ} (hL : L % 2 = 0) {v : ℤ × ℤ} (hv : v.1 + v.2 = -L) :
    (hexPos v / dL).re = 3 / 4 * L := by
  rw [re_hexPos_div_dL, ite_eq_left (Int.even_iff.2 (by omega))]
  have : ((v.1 : ℝ) + v.2) = -L := by exact_mod_cast hv
  rw [this]; ring

private theorem z0_re : (hexPos v₀ + I / 2).re = Real.sqrt 3 / 2 := by
  simp [hexPos, v₀]

private theorem z0_im : (hexPos v₀ + I / 2).im = -1 := by
  simp [hexPos, v₀]; norm_num

private theorem z0_div_dR : ((hexPos v₀ + I / 2) / dR).re = 5 / 4 := by
  rw [div_eq_mul_inv, dR_inv, Complex.mul_re, z0_re, z0_im]
  dsimp only
  linear_combination s3 / 4

private theorem z0_div_dL : ((hexPos v₀ + I / 2) / dL).re = -1 / 4 := by
  rw [div_eq_mul_inv, dL_inv, Complex.mul_re, z0_re, z0_im]
  dsimp only
  linear_combination -s3 / 4

private theorem half_re : ((1 : ℂ) / 2).re = 1 / 2 := by norm_num

private theorem half_im (z : ℂ) : (z / 2).im = z.im / 2 := by simp

private theorem arg_I_div_dR : arg (I / dR) = 2 * π / 3 := by
  have hc : Real.cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  have hs : Real.sin (2 * π / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have h := arg_cos_add_sin_mul_I (θ := 2 * π / 3)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs] at h
  convert h using 2
  rw [div_eq_mul_inv, dR_inv]
  apply Complex.ext <;> norm_num

private theorem arg_I_div_dL : arg (I / dL) = -(2 * π / 3) := by
  have hc : Real.cos (-(2 * π / 3)) = -1 / 2 := by
    rw [Real.cos_neg, show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; norm_num
  have hs : Real.sin (-(2 * π / 3)) = -(Real.sqrt 3 / 2) := by
    rw [Real.sin_neg, show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have h := arg_cos_add_sin_mul_I (θ := -(2 * π / 3))
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs] at h
  convert h using 2
  rw [div_eq_mul_inv, dL_inv]
  apply Complex.ext <;> norm_num

/-- Seen from `I` and from `h`, a vector in both open half-planes. -/
private theorem arg_sub_of_re_pos {Z h : ℂ} (hh : h ≠ 0) (h1 : 0 < (Z / I).re)
    (h2 : 0 < (Z / h).re) : arg (Z / I) - arg (Z / h) = -arg (I / h) := by
  have hZ : Z ≠ 0 := by rintro rfl; simp at h1
  have key := arg_div_eq_sub (h := 1) (a := Z / I) (b := Z / h)
    (by unfold InHalfPlane; rwa [div_one]) (by unfold InHalfPlane; rwa [div_one])
  rw [div_one, div_one, show Z / h / (Z / I) = I / h by field_simp] at key
  linarith

/-- The turning of a walk whose first point lies below all later points and whose last point lies
beyond all earlier points in the direction `h₁` of its last edge. -/
private theorem turning_exit_side {v : ℕ → ℤ × ℤ} {m : ℕ} {e : ℤ × ℤ} {h₁ : ℂ} (hm : 1 ≤ m)
    (hadj : ∀ k < m, hexagonalLattice.Adj (v k) (v (k + 1))) (hinj : Set.InjOn v (Set.Icc 0 m))
    (h0 : (v 0).2 = -1) (hrows : ∀ k, 1 ≤ k → k ≤ m → 0 ≤ (v k).2)
    (he : hexagonalLattice.Adj (v m) e) (hback : e ≠ v (m - 1))
    (hdir : hexPos e = hexPos (v m) + h₁) (hne : h₁ ≠ 0)
    (hend : ∀ k, 1 ≤ k → k ≤ m → InHalfPlane h₁ (hexPos (v m) + h₁ / 2 - hexPos (v k)))
    (hN0 : 0 ≤ ((hexPos (v m) + h₁ / 2 - (hexPos (v 0) + I / 2)) / I).re)
    (hN1 : 0 ≤ ((hexPos (v m) + h₁ / 2 - (hexPos (v 0) + I / 2)) / h₁).re) :
    turning (midPath v m e) (m + 1) =
      arg ((hexPos (v m) + h₁ / 2 - (hexPos (v 0) + I / 2)) / I) -
        arg ((hexPos (v m) + h₁ / 2 - (hexPos (v 0) + I / 2)) / h₁) := by
  have hv1 := hrows 1 le_rfl hm
  have hadj0 : hexagonalLattice.Adj (v 0) (v 1) := hadj 0 (by omega)
  obtain ⟨-, hP1, hP0⟩ := up_edge hadj0 (by omega)
  have hP0' : (hexPos (v 0)).im = -3 / 2 := by rw [hP0, h0]; norm_num
  have hs := midPath_isSimplePath hm hadj hinj he hback
  have hz0 : midPath v m e 0 = hexPos (v 0) + I / 2 := by
    rw [midPath_zero, hP1, midpoint_eq_half]; ring
  have hzl : ∀ l, 1 ≤ l → l ≤ m → midPath v m e l = hexPos (v l) :=
    fun l h1 h2 => midPath_of_le e (by omega) h2
  have hzN : midPath v m e (m + 1) = hexPos (v m) + h₁ / 2 := by
    rw [midPath_of_lt e (by omega : m < m + 1), hdir, midpoint_eq_half]; ring
  have hstart : ∀ l, 1 ≤ l → l < m + 1 →
      InHalfPlane I (midPath v m e l - midPath v m e 0) := by
    intro l h1 h2
    rw [hzl l h1 (by omega), hz0, inHalfPlane_I_iff]
    have := hexPos_im_ge_of_row (hrows l h1 (by omega))
    simp
    linarith
  have hend' : ∀ k, 1 ≤ k → k < m + 1 →
      InHalfPlane h₁ (midPath v m e (m + 1) - midPath v m e k) := by
    intro k h1 h2
    rw [hzl k h1 (by omega), hzN]
    exact hend k h1 (by omega)
  have hN0' : 0 ≤ ((midPath v m e (m + 1) - midPath v m e 0) / I).re := by
    rw [hzN, hz0]; exact hN0
  have hN1' : 0 ≤ ((midPath v m e (m + 1) - midPath v m e 0) / h₁).re := by
    rw [hzN, hz0]; exact hN1
  have ha1 : arg ((hexPos (v m) + h₁ / 2 - hexPos (v m)) / h₁) = 0 := by
    rw [show hexPos (v m) + h₁ / 2 - hexPos (v m) = ((1 / 2 : ℝ) : ℂ) * h₁ by push_cast; ring,
      mul_div_assoc, div_self hne, mul_one]
    exact arg_ofReal_of_nonneg (by norm_num)
  have ha2 : arg ((hexPos (v 0) + I - (hexPos (v 0) + I / 2)) / I) = 0 :=
    arg_div_I_eq_zero (r := 1 / 2) (by norm_num) (by push_cast; ring)
  rw [turning_eq_of_extremal hs (by omega) hstart hend' hN0' hN1', show m + 1 - 1 = m by omega,
    hzN, hzl m hm le_rfl, hzl 1 le_rfl hm, hz0, hP1, ha1, ha2]
  ring

/-- A walk that leaves through the top has turning `0`. -/
theorem wturn_exit_top {T L : ℕ} {w : List (ℤ × ℤ)} (hw : IsWalk (trap T L) w)
    (hB : (endB w).2 = T + 1) : wturn w = 0 := by
  obtain ⟨hadj, hinj, h0, hrows, he⟩ := walk_hyps hw
  have hm : 1 ≤ nv w := walk_nv_pos hw (by
    rintro rfl; rw [endB_nil] at hB; change (0 : ℤ) = T + 1 at hB; omega)
  exact turning_exit_top hm hadj hinj h0 hrows he hB

/-- A walk that leaves through the bottom has turning `-π` if it leaves to the right of `v₀` and
`π` if it leaves to the left. -/
theorem wturn_exit_bottom {T L : ℕ} {w : List (ℤ × ℤ)} (hw : IsWalk (trap T L) w)
    (hB : (endB w).2 = -1) : wturn w = if 1 < (endB w).1 then -π else π := by
  obtain ⟨hadj, hinj, h0, hrows, he⟩ := walk_hyps hw
  have hne : w ≠ [v₀, v₁] := by
    rintro rfl; rw [endB_nil] at hB; change (0 : ℤ) = -1 at hB; omega
  have hm := walk_nv_pos hw hne
  have h2 := hw.two_le_length
  have hBv : endB w ≠ wseq w 0 := by
    rw [hw.wseq_zero]
    intro hBe
    have hAv : wseq w (nv w) = v₁ := by
      have hadj' : hexagonalLattice.Adj v₀ (wseq w (nv w)) := by rw [← hBe]; exact he.symm
      have hrow := (hrows (nv w) hm le_rfl).1
      generalize wseq w (nv w) = A at hadj' hrow ⊢
      obtain ⟨a, b⟩ := A
      rcases hexagonalLattice_adj_iff.1 hadj' with h | h | ⟨-, h⟩ | ⟨-, h⟩ <;>
        simp only [v₀, v₁, Prod.mk.injEq] at h hrow ⊢ <;> omega
    have h1 : nv w = 1 :=
      hinj (Set.mem_Icc.2 ⟨Nat.zero_le _, le_rfl⟩) (Set.mem_Icc.2 ⟨Nat.zero_le 1, hm⟩)
        (hAv.trans hw.wseq_one.symm)
    have := hw.noRev 0 (by unfold nv at h1; omega)
    rw [hw.wseq_zero, show 0 + 2 = nv w + 1 by omega, ← endB_eq_wseq h2, hBe] at this
    exact this rfl
  have := turning_exit_bottom hm hadj hinj h0 (fun k h1 h2 => (hrows k h1 h2).1) he hB hBv
  rw [hw.wseq_zero] at this
  exact this

/-- A walk that leaves through the right side `x - y = L` has turning `-2π/3`. -/
theorem wturn_exit_right {T L : ℕ} (hL : Even L) (hL2 : 2 ≤ L) {w : List (ℤ × ℤ)}
    (hw : IsWalk (trap T L) w) (h0 : 0 ≤ (endB w).2) (hT : (endB w).2 ≤ T)
    (hR : (L : ℤ) < (endB w).1 - (endB w).2) : wturn w = -(2 * π / 3) := by
  have hLm : (L : ℤ) % 2 = 0 := by obtain ⟨k, hk⟩ := hL; omega
  obtain ⟨hadj, hinj, hv0, hrows, he⟩ := walk_hyps hw
  have hne : w ≠ [v₀, v₁] := by
    rintro rfl; rw [endB_nil] at hR; change (L : ℤ) < 1 - 0 at hR; omega
  have hm := walk_nv_pos hw hne
  have hAt := mem_trap.1 (hw.wseq_mem hm le_rfl)
  obtain ⟨hAL, hAe, hB⟩ := right_step hLm he hAt.2.2.1 hR
  have hdir : hexPos (endB w) = hexPos (wseq w (nv w)) + dR := by
    rw [hB]; exact hexPos_right hAe
  have hsplit : ∀ z : ℂ, (hexPos (wseq w (nv w)) + dR / 2 - z) / dR =
      hexPos (wseq w (nv w)) / dR + 1 / 2 - z / dR := by
    intro z; rw [sub_div, add_div, div_right_comm dR 2 dR, div_self dR_ne]
  have hAval := re_div_dR_eq hLm hAL
  have hend : ∀ k, 1 ≤ k → k ≤ nv w →
      InHalfPlane dR (hexPos (wseq w (nv w)) + dR / 2 - hexPos (wseq w k)) := by
    intro k h1 h2
    have hk := re_div_dR_le hLm (mem_trap.1 (hw.wseq_mem h1 h2)).2.2.1
    unfold InHalfPlane
    rw [hsplit, Complex.sub_re, Complex.add_re, half_re]
    linarith
  have hZR : 0 < ((hexPos (wseq w (nv w)) + dR / 2 - (hexPos (wseq w 0) + I / 2)) / dR).re := by
    rw [hsplit, hw.wseq_zero, Complex.sub_re, Complex.add_re, half_re, hAval, z0_div_dR]
    have : (2 : ℝ) ≤ ((L : ℤ) : ℝ) := by exact_mod_cast hL2
    linarith
  have hZI : 0 < ((hexPos (wseq w (nv w)) + dR / 2 - (hexPos (wseq w 0) + I / 2)) / I).re := by
    rw [div_I_re, hw.wseq_zero, Complex.sub_im, Complex.add_im, half_im, z0_im]
    have := hexPos_im_ge_of_row hAt.1
    have hd : dR.im = -1 / 2 := rfl
    linarith
  unfold wturn
  rw [turning_exit_side hm hadj hinj hv0 (fun k h1 h2 => (hrows k h1 h2).1) he
    (endB_ne_prev hw hm) hdir dR_ne hend hZI.le hZR.le, arg_sub_of_re_pos dR_ne hZI hZR,
    arg_I_div_dR]

/-- A walk that leaves through the left side `x + y = -L` has turning `2π/3`. -/
theorem wturn_exit_left {T L : ℕ} (hL : Even L) (hL2 : 2 ≤ L) {w : List (ℤ × ℤ)}
    (hw : IsWalk (trap T L) w) (h0 : 0 ≤ (endB w).2) (hT : (endB w).2 ≤ T)
    (hLf : (endB w).1 + (endB w).2 < -(L : ℤ)) : wturn w = 2 * π / 3 := by
  have hLm : (L : ℤ) % 2 = 0 := by obtain ⟨k, hk⟩ := hL; omega
  obtain ⟨hadj, hinj, hv0, hrows, he⟩ := walk_hyps hw
  have hne : w ≠ [v₀, v₁] := by
    rintro rfl; rw [endB_nil] at hLf; change (1 : ℤ) + 0 < -(L : ℤ) at hLf; omega
  have hm := walk_nv_pos hw hne
  have hAt := mem_trap.1 (hw.wseq_mem hm le_rfl)
  obtain ⟨hAL, hAe, hB⟩ := left_step hLm he hAt.2.2.2 hLf
  have hdir : hexPos (endB w) = hexPos (wseq w (nv w)) + dL := by
    rw [hB]; exact hexPos_left hAe
  have hsplit : ∀ z : ℂ, (hexPos (wseq w (nv w)) + dL / 2 - z) / dL =
      hexPos (wseq w (nv w)) / dL + 1 / 2 - z / dL := by
    intro z; rw [sub_div, add_div, div_right_comm dL 2 dL, div_self dL_ne]
  have hAval := re_div_dL_eq hLm hAL
  have hend : ∀ k, 1 ≤ k → k ≤ nv w →
      InHalfPlane dL (hexPos (wseq w (nv w)) + dL / 2 - hexPos (wseq w k)) := by
    intro k h1 h2
    have hk := re_div_dL_le hLm (mem_trap.1 (hw.wseq_mem h1 h2)).2.2.2
    unfold InHalfPlane
    rw [hsplit, Complex.sub_re, Complex.add_re, half_re]
    linarith
  have hZR : 0 < ((hexPos (wseq w (nv w)) + dL / 2 - (hexPos (wseq w 0) + I / 2)) / dL).re := by
    rw [hsplit, hw.wseq_zero, Complex.sub_re, Complex.add_re, half_re, hAval, z0_div_dL]
    have : (2 : ℝ) ≤ ((L : ℤ) : ℝ) := by exact_mod_cast hL2
    linarith
  have hZI : 0 < ((hexPos (wseq w (nv w)) + dL / 2 - (hexPos (wseq w 0) + I / 2)) / I).re := by
    rw [div_I_re, hw.wseq_zero, Complex.sub_im, Complex.add_im, half_im, z0_im]
    have := hexPos_im_ge_of_row hAt.1
    have hd : dL.im = -1 / 2 := rfl
    linarith
  unfold wturn
  rw [turning_exit_side hm hadj hinj hv0 (fun k h1 h2 => (hrows k h1 h2).1) he
    (endB_ne_prev hw hm) hdir dL_ne hend hZI.le hZR.le, arg_sub_of_re_pos dL_ne hZI hZR,
    arg_I_div_dL, neg_neg]

/-! ### The boundary identity -/

private theorem sum_ite_or (D : Finset (ℤ × ℤ)) {a b : ℤ × ℤ} (hab : a ≠ b) (g : ℤ × ℤ → ℂ) :
    ∑ v ∈ D, (if a = v ∨ b = v then g v else 0) =
      (if a ∈ D then g a else 0) + (if b ∈ D then g b else 0) := by
  rw [← Finset.sum_ite_eq D a g, ← Finset.sum_ite_eq D b g, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases ha : a = v
  · have hb : ¬b = v := fun hb => hab (ha.trans hb.symm)
    simp [ha, hb]
  · by_cases hb : b = v <;> simp [ha, hb]

private theorem re_term (c : ℂ) (r θ : ℝ) :
    (c * ((r : ℂ) * Complex.exp (-((θ : ℝ) : ℂ) * I))).re =
      r * (c.re * Real.cos θ + c.im * Real.sin θ) := by
  rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private theorem trig_side :
    -1 / 2 * Real.cos (5 * π / 12) + Real.sqrt 3 / 2 * Real.sin (5 * π / 12) =
      Real.cos (π / 4) := by
  rw [show 5 * π / 12 = π / 4 + π / 6 by ring, Real.cos_add, Real.sin_add, Real.cos_pi_div_four,
    Real.sin_pi_div_four, Real.cos_pi_div_six, Real.sin_pi_div_six]
  linear_combination Real.sqrt 2 / 8 * s3

private theorem hexPos_v₁ : hexPos v₁ = hexPos v₀ + I := by
  apply Complex.ext <;> norm_num [hexPos, v₀, v₁]

/-- The contribution of one walk to the sum of the vertex relations over the trapezoid. -/
private theorem walk_term {T L : ℕ} (hL : Even L) (hL2 : 2 ≤ L) {w : List (ℤ × ℤ)}
    (hw : IsWalk (trap T L) w) :
    (-2 * I * ∑ v ∈ trap T L,
        (if endA w = v ∨ endB w = v then (wend w - hexPos v) * wt xc w else 0)).re =
      -(if w = [v₀, v₁] then (1 : ℝ) else 0) + (if (endB w).2 = T + 1 then xc ^ nv w else 0) +
        Real.cos (3 * π / 8) * (if (endB w).2 = -1 then xc ^ nv w else 0) +
        Real.cos (π / 4) *
          (if 0 ≤ (endB w).2 ∧ (endB w).2 ≤ T ∧ endB w ∉ trap T L then xc ^ nv w else 0) := by
  have hLm : (L : ℤ) % 2 = 0 := by obtain ⟨k, hk⟩ := hL; omega
  rw [sum_ite_or _ (adj_ends hw).ne]
  by_cases hnil : w = [v₀, v₁]
  · subst hnil
    have wt0 : wt xc [v₀, v₁] = 1 := by rw [wt, wturn_nil]; simp [nv]
    have hA0 : endA [v₀, v₁] ∉ trap T L := v₀_nmem
    have hB0 : endB [v₀, v₁] ∈ trap T L := v₁_mem hL2
    rw [ite_eq_right hA0, ite_eq_left hB0, wt0, wend, endA_nil, endB_nil,
      hexPos_v₁, midpoint_eq_half, ite_eq_left rfl,
      ite_eq_right (show ¬(v₁.2 = (T : ℤ) + 1) by change ¬(0 : ℤ) = T + 1; omega),
      ite_eq_right (show ¬(v₁.2 = -1) by change ¬(0 : ℤ) = -1; omega),
      ite_eq_right (fun h => h.2.2 (v₁_mem hL2))]
    have e : -2 * I * (0 + ((hexPos v₀ + (hexPos v₀ + I)) / 2 - (hexPos v₀ + I)) * 1) = -1 := by
      linear_combination I_sq
    rw [e]
    simp
  have hAin : endA w ∈ trap T L := endA_mem hw hnil
  rw [ite_eq_left hAin, ite_eq_right hnil]
  have hadjAB := adj_ends hw
  have hAt := mem_trap.1 hAin
  have hrc := row_close hadjAB
  by_cases hBin : endB w ∈ trap T L
  · have hBt := mem_trap.1 hBin
    rw [ite_eq_left hBin, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (fun h => h.2.2 hBin),
      show (wend w - hexPos (endA w)) * wt xc w + (wend w - hexPos (endB w)) * wt xc w = 0 by
        rw [wend, midpoint_eq_half]; ring]
    simp
  have hBt : ¬(0 ≤ (endB w).2 ∧ (endB w).2 ≤ T ∧ (endB w).1 - (endB w).2 ≤ L ∧
      -(L : ℤ) ≤ (endB w).1 + (endB w).2) := fun h => hBin (mem_trap.2 h)
  rw [ite_eq_right hBin, add_zero,
    show -2 * I * ((wend w - hexPos (endA w)) * wt xc w) =
      (-I * (hexPos (endB w) - hexPos (endA w))) *
        (((xc ^ nv w : ℝ) : ℂ) * Complex.exp (-((5 / 8 * wturn w : ℝ) : ℂ) * I)) by
      rw [wend, midpoint_eq_half, wt]; push_cast; ring, re_term]
  rcases (by omega : (endB w).2 = T + 1 ∨ (endB w).2 = -1 ∨
      (0 ≤ (endB w).2 ∧ (endB w).2 ≤ T)) with h | h | h
  · -- the top
    obtain ⟨-, hP, -⟩ := up_edge hadjAB (by omega)
    have c1 : (-I * (hexPos (endB w) - hexPos (endA w))).re = 1 := by rw [hP]; simp
    have c2 : (-I * (hexPos (endB w) - hexPos (endA w))).im = 0 := by rw [hP]; simp
    rw [c1, c2, wturn_exit_top hw h, ite_eq_left h, ite_eq_right (by omega),
      ite_eq_right (fun h' => by have := h'.2.1; omega), mul_zero, Real.cos_zero]
    ring
  · -- the bottom
    obtain ⟨-, hP, -⟩ := up_edge hadjAB.symm (by omega)
    have c1 : (-I * (hexPos (endB w) - hexPos (endA w))).re = -1 := by rw [hP]; simp
    have c2 : (-I * (hexPos (endB w) - hexPos (endA w))).im = 0 := by rw [hP]; simp
    have h58 : Real.cos (5 / 8 * π) = -Real.cos (3 * π / 8) := by
      rw [show 5 / 8 * π = π - 3 * π / 8 by ring, Real.cos_pi_sub]
    have hc : Real.cos (5 / 8 * wturn w) = -Real.cos (3 * π / 8) := by
      rw [wturn_exit_bottom hw h]
      split_ifs
      · rw [show 5 / 8 * -π = -(5 / 8 * π) by ring, Real.cos_neg, h58]
      · exact h58
    rw [c1, c2, ite_eq_right (by omega), ite_eq_left h,
      ite_eq_right (fun h' => by have := h'.1; omega)]
    linear_combination (-xc ^ nv w) * hc
  · -- the slanted sides
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨h.1, h.2, hBin⟩]
    rcases (by omega : (L : ℤ) < (endB w).1 - (endB w).2 ∨
        (endB w).1 + (endB w).2 < -(L : ℤ)) with hR | hLf
    · obtain ⟨-, hAe, hB⟩ := right_step hLm hadjAB hAt.2.2.1 hR
      have hP : hexPos (endB w) = hexPos (endA w) + dR := by rw [hB]; exact hexPos_right hAe
      have c1 : (-I * (hexPos (endB w) - hexPos (endA w))).re = -1 / 2 := by
        rw [hP]; simp [dR]
      have c2 : (-I * (hexPos (endB w) - hexPos (endA w))).im = -(Real.sqrt 3 / 2) := by
        rw [hP]; simp [dR]
      rw [c1, c2, wturn_exit_right hL hL2 hw h.1 h.2 hR,
        show 5 / 8 * -(2 * π / 3) = -(5 * π / 12) by ring, Real.cos_neg, Real.sin_neg]
      linear_combination xc ^ nv w * trig_side
    · obtain ⟨-, hAe, hB⟩ := left_step hLm hadjAB hAt.2.2.2 hLf
      have hP : hexPos (endB w) = hexPos (endA w) + dL := by rw [hB]; exact hexPos_left hAe
      have c1 : (-I * (hexPos (endB w) - hexPos (endA w))).re = -1 / 2 := by
        rw [hP]; simp [dL]
      have c2 : (-I * (hexPos (endB w) - hexPos (endA w))).im = Real.sqrt 3 / 2 := by
        rw [hP]; simp [dL]
      rw [c1, c2, wturn_exit_left hL hL2 hw h.1 h.2 hLf,
        show 5 / 8 * (2 * π / 3) = 5 * π / 12 by ring]
      linear_combination xc ^ nv w * trig_side

/-- **The boundary identity** (Duminil-Copin and Smirnov). -/
theorem boundary_identity (T L : ℕ) (hL : Even L) (hL2 : 2 ≤ L) :
    bsum T L + Real.cos (3 * π / 8) * asum T L + Real.cos (π / 4) * esum T L = 1 := by
  have hD : ∀ v ∈ trap T L, 0 ≤ v.2 := fun v hv => (mem_trap.1 hv).1
  have h0 : ∑ w ∈ walks (trap T L), ∑ v ∈ trap T L,
      (if endA w = v ∨ endB w = v then (wend w - hexPos v) * wt xc w else 0) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [← Finset.sum_filter]
    exact vertex_relation _ hD v hv
  have h1 := congrArg (fun z => (-2 * I * z).re) h0
  simp only [mul_zero, Complex.zero_re] at h1
  rw [Finset.mul_sum, Complex.re_sum,
    Finset.sum_congr rfl fun w hw => walk_term hL hL2 (mem_walks.1 hw),
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, Finset.sum_ite_eq', ite_eq_left (mem_walks.2 (isWalk_nil _)),
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_filter, ← Finset.sum_filter,
    ← Finset.sum_filter] at h1
  unfold bsum asum esum
  linarith

end HexWind

module

public import HexWind.Hopf

/-!
# The brick-wall lattice as a regular honeycomb

`hexPos` places the brick-wall lattice in the plane with unit edges in the six directions
`π/6 + k π/3`. Edges without a common vertex are disjoint, so self-avoiding walks and cycles give
simple polygonal paths and polygons.
-/

@[expose] public section

open Complex Real SelfAvoidingWalk

namespace HexWind

private lemma sqrt3_mul : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

private lemma sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)

private lemma norm_eq_one_of {z : ℂ} (h : z.re * z.re + z.im * z.im = 1) : ‖z‖ = 1 := by
  have h2 : ‖z‖ ^ 2 = 1 := by rw [Complex.sq_norm, Complex.normSq_apply, h]
  have := norm_nonneg z
  nlinarith

private lemma one_le_norm_of {z : ℂ} (h : 1 ≤ z.re * z.re + z.im * z.im) : 1 ≤ ‖z‖ := by
  by_contra! hlt
  have h2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  linarith

/-- Twice the imaginary part of `hexPos v`, an integer. -/
private def iy (v : ℤ × ℤ) : ℤ := 3 * v.2 - if Even (v.1 + v.2) then 0 else 1

private lemma hexPos_re (v : ℤ × ℤ) : (hexPos v).re = Real.sqrt 3 / 2 * v.1 := rfl

private lemma hexPos_im (v : ℤ × ℤ) : (hexPos v).im = (iy v : ℝ) / 2 := by
  simp only [hexPos, iy]
  split_ifs <;> push_cast <;> ring

private lemma iy_sep {a c : ℤ × ℤ} (h : a ≠ c) :
    4 ≤ 3 * (a.1 - c.1) ^ 2 + (iy a - iy c) ^ 2 := by
  obtain ⟨x, y⟩ := a
  obtain ⟨x', y'⟩ := c
  simp only [ne_eq, Prod.mk.injEq] at h
  have key : ∀ D : ℤ, D = iy (x, y) - iy (x', y') →
      (2 ≤ x - x' ∨ x - x' ≤ -2) ∨ ((x - x' = 1 ∨ x - x' = -1) ∧ (1 ≤ D ∨ D ≤ -1)) ∨
        (x - x' = 0 ∧ (2 ≤ D ∨ D ≤ -2)) := by
    intro D hD
    simp only [iy] at hD
    split_ifs at hD with h1 h2 <;> simp only [Int.even_iff] at * <;> omega
  simp only
  rcases key _ rfl with (h | h) | ⟨h1 | h1, h | h⟩ | ⟨h1, h | h⟩
  · nlinarith [sq_nonneg (iy (x, y) - iy (x', y'))]
  · nlinarith [sq_nonneg (iy (x, y) - iy (x', y'))]
  all_goals rw [h1]; nlinarith

/-- Distinct vertices are at distance at least `1`. -/
private lemma one_le_norm_hexPos_sub {a c : ℤ × ℤ} (h : a ≠ c) :
    1 ≤ ‖hexPos a - hexPos c‖ := by
  apply one_le_norm_of
  simp only [sub_re, sub_im, hexPos_re, hexPos_im]
  have h' : (4 : ℝ) ≤ 3 * ((a.1 : ℝ) - c.1) ^ 2 + ((iy a : ℝ) - iy c) ^ 2 := by
    exact_mod_cast iy_sep h
  have e : (Real.sqrt 3 / 2 * a.1 - Real.sqrt 3 / 2 * c.1) *
      (Real.sqrt 3 / 2 * a.1 - Real.sqrt 3 / 2 * c.1) = 3 / 4 * ((a.1 : ℝ) - c.1) ^ 2 := by
    linear_combination (1 / 4 * ((a.1 : ℝ) - c.1) ^ 2) * sqrt3_mul
  nlinarith [e, h']

/-- Sign of the three edge directions at a vertex. -/
private def sgn (b : ℤ × ℤ) : ℂ := if Even (b.1 + b.2) then 1 else -1

/-- The three edge directions at a vertex `x + y` even. -/
private noncomputable def dir : Fin 3 → ℂ
  | 0 => ⟨Real.sqrt 3 / 2, -1 / 2⟩
  | 1 => ⟨-(Real.sqrt 3 / 2), -1 / 2⟩
  | 2 => ⟨0, 1⟩

/-- The three neighbours of a vertex. -/
private def nb (b : ℤ × ℤ) : Fin 3 → ℤ × ℤ
  | 0 => if Even (b.1 + b.2) then (b.1 + 1, b.2) else (b.1 - 1, b.2)
  | 1 => if Even (b.1 + b.2) then (b.1 - 1, b.2) else (b.1 + 1, b.2)
  | 2 => if Even (b.1 + b.2) then (b.1, b.2 + 1) else (b.1, b.2 - 1)

private lemma sgn_norm (b : ℤ × ℤ) : ‖sgn b‖ = 1 := by
  unfold sgn; split_ifs <;> simp

private lemma sgn_ne (b : ℤ × ℤ) : sgn b ≠ 0 := by
  intro h; have := sgn_norm b; rw [h, norm_zero] at this; norm_num at this

private lemma dir_norm (i : Fin 3) : ‖dir i‖ = 1 := by
  apply norm_eq_one_of
  fin_cases i <;> simp [dir] <;> linarith [sqrt3_mul]

private lemma dir_ne (i : Fin 3) : dir i ≠ 0 := by
  intro h; have := dir_norm i; rw [h, norm_zero] at this; norm_num at this

private lemma hexPos_nb (b : ℤ × ℤ) (i : Fin 3) :
    hexPos (nb b i) - hexPos b = sgn b * dir i := by
  obtain ⟨x, y⟩ := b
  by_cases h : Even (x + y)
  · have h1 : ¬Even (x + 1 + y) := by
      rw [add_right_comm, Int.even_add_one]; exact not_not.2 h
    have h2 : ¬Even (x - 1 + y) := by
      rw [sub_add_eq_add_sub, Int.even_sub_one]; exact not_not.2 h
    have h3 : ¬Even (x + (y + 1)) := by
      rw [← add_assoc, Int.even_add_one]; exact not_not.2 h
    fin_cases i <;> apply Complex.ext <;> simp [nb, hexPos, sgn, dir, h, h1, h2, h3] <;> ring
  · have h1 : Even (x + 1 + y) := by
      rw [add_right_comm, Int.even_add_one]; exact h
    have h2 : Even (x - 1 + y) := by
      rw [sub_add_eq_add_sub, Int.even_sub_one]; exact h
    have h3 : Even (x + (y - 1)) := by
      rw [← add_sub_assoc, Int.even_sub_one]; exact h
    fin_cases i <;> apply Complex.ext <;> simp [nb, hexPos, sgn, dir, h, h1, h2, h3] <;> ring

private lemma nb_injective (b : ℤ × ℤ) : Function.Injective (nb b) := by
  intro i j h
  by_cases he : Even (b.1 + b.2) <;> fin_cases i <;> fin_cases j <;>
    simp [nb, he, Prod.ext_iff] at h ⊢ <;> omega

private lemma dir_sum {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    dir i + dir j + dir k = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk ⊢ <;>
    apply Complex.ext <;> simp [dir] <;> ring

private lemma dir_turn {i j : Fin 3} (hij : i ≠ j) :
    -dir j = (⟨1 / 2, Real.sqrt 3 / 2⟩ : ℂ) * dir i ∨
      -dir j = (⟨1 / 2, -(Real.sqrt 3 / 2)⟩ : ℂ) * dir i := by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
    first
    | (left; apply Complex.ext <;> simp [dir] <;> linarith [sqrt3_mul])
    | (right; apply Complex.ext <;> simp [dir] <;> linarith [sqrt3_mul])

private lemma dir_indep {i j : Fin 3} (hij : i ≠ j) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : (α : ℂ) * dir i = β * dir j) : β = 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  fin_cases i <;> fin_cases j <;> simp at hij <;> simp [dir] at hre him <;>
    nlinarith [sqrt3_pos]

private lemma arg_rot_pos : arg (⟨1 / 2, Real.sqrt 3 / 2⟩ : ℂ) = π / 3 := by
  have : (⟨1 / 2, Real.sqrt 3 / 2⟩ : ℂ) =
      Complex.cos ((π / 3 : ℝ) : ℂ) + Complex.sin ((π / 3 : ℝ) : ℂ) * I := by
    rw [← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
    apply Complex.ext <;> simp
  rw [this, arg_cos_add_sin_mul_I ⟨by linarith [pi_pos], by linarith [pi_pos]⟩]

private lemma arg_rot_neg : arg (⟨1 / 2, -(Real.sqrt 3 / 2)⟩ : ℂ) = -(π / 3) := by
  have : (⟨1 / 2, -(Real.sqrt 3 / 2)⟩ : ℂ) =
      Complex.cos ((-(π / 3) : ℝ) : ℂ) + Complex.sin ((-(π / 3) : ℝ) : ℂ) * I := by
    rw [← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    apply Complex.ext <;> simp
  rw [this, arg_cos_add_sin_mul_I ⟨by linarith [pi_pos], by linarith [pi_pos]⟩]

private lemma disj_aux {A B C D : ℂ} (hAB : ‖B - A‖ = 1) (hCD : ‖D - C‖ = 1)
    (h1 : 1 ≤ ‖A - C‖) (h2 : 1 ≤ ‖A - D‖) (h3 : 1 ≤ ‖B - C‖) (h4 : 1 ≤ ‖B - D‖) :
    Disjoint (segment ℝ A B) (segment ℝ C D) := by
  rw [Set.disjoint_left]
  rintro p hp hq
  rw [segment_eq_image'] at hp hq
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hp
  obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := hq
  simp only [Complex.real_smul] at ht
  have e1 : A - C = (t : ℂ) * (D - C) - (s : ℂ) * (B - A) := by linear_combination -ht
  have e2 : A - D = ((t - 1 : ℝ) : ℂ) * (D - C) - (s : ℂ) * (B - A) := by
    push_cast; linear_combination -ht
  have e3 : B - C = (t : ℂ) * (D - C) + ((1 - s : ℝ) : ℂ) * (B - A) := by
    push_cast; linear_combination -ht
  have e4 : B - D = ((t - 1 : ℝ) : ℂ) * (D - C) + ((1 - s : ℝ) : ℂ) * (B - A) := by
    push_cast; linear_combination -ht
  have nm : ∀ r : ℝ, ∀ z : ℂ, ‖z‖ = 1 → ‖(r : ℂ) * z‖ = |r| := by
    intro r z hz; rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have b1 : ‖A - C‖ ≤ t + s := by
    rw [e1]; refine (norm_sub_le _ _).trans ?_
    rw [nm _ _ hCD, nm _ _ hAB, abs_of_nonneg ht0, abs_of_nonneg hs0]
  have b2 : ‖A - D‖ ≤ (1 - t) + s := by
    rw [e2]; refine (norm_sub_le _ _).trans ?_
    rw [nm _ _ hCD, nm _ _ hAB, abs_of_nonpos (by linarith), abs_of_nonneg hs0]; linarith
  have b3 : ‖B - C‖ ≤ t + (1 - s) := by
    rw [e3]; refine (norm_add_le _ _).trans ?_
    rw [nm _ _ hCD, nm _ _ hAB, abs_of_nonneg ht0, abs_of_nonneg (by linarith)]
  have b4 : ‖B - D‖ ≤ (1 - t) + (1 - s) := by
    rw [e4]; refine (norm_add_le _ _).trans ?_
    rw [nm _ _ hCD, nm _ _ hAB, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    linarith
  have hs : s = 1 / 2 := by linarith
  have ht' : t = 1 / 2 := by linarith
  have k1 : (D - C) - (B - A) = 2 * (A - C) := by rw [e1, hs, ht']; push_cast; ring
  have k2 : (D - C) + (B - A) = -2 * (A - D) := by rw [e2, hs, ht']; push_cast; ring
  have n1 : ‖(D - C) - (B - A)‖ = 2 * ‖A - C‖ := by rw [k1, norm_mul]; norm_num
  have n2 : ‖(D - C) + (B - A)‖ = 2 * ‖A - D‖ := by rw [k2, norm_mul]; norm_num
  have pl := parallelogram_law_with_norm ℝ (D - C) (B - A)
  rw [n1, n2, hCD, hAB] at pl
  nlinarith

private lemma mid_eq (x y : ℂ) : midpoint ℝ x y = (x + y) / 2 := by
  rw [midpoint_eq_smul_add, Complex.real_smul]
  simp [invOf_eq_inv]
  ring

private lemma not_mem_half {x y : ℂ} (hxy : x ≠ y) : y ∉ segment ℝ x (midpoint ℝ x y) := by
  intro h
  rw [segment_eq_image'] at h
  obtain ⟨t, ⟨_, ht1⟩, ht⟩ := h
  rw [mid_eq] at ht
  simp only [Complex.real_smul] at ht
  have : ((t : ℂ) - 2) * (y - x) = 0 := by linear_combination 2 * ht
  rcases mul_eq_zero.1 this with h | h
  · have h2 : (t : ℂ) = (2 : ℝ) := by rw [sub_eq_zero.1 h]; norm_num
    have := Complex.ofReal_injective h2
    linarith
  · exact hxy (sub_eq_zero.1 h).symm

theorem hexagonalLattice_adj_iff {a b : ℤ × ℤ} :
    hexagonalLattice.Adj a b ↔
      b = (a.1 + 1, a.2) ∨ b = (a.1 - 1, a.2) ∨
        (Even (a.1 + a.2) ∧ b = (a.1, a.2 + 1)) ∨ (¬Even (a.1 + a.2) ∧ b = (a.1, a.2 - 1)) := by
  obtain ⟨x, y⟩ := a
  obtain ⟨x', y'⟩ := b
  show ((|x - x'| = 1 ∧ y = y') ∨ (x = x' ∧ |y - y'| = 1 ∧ Even (x + min y y'))) ↔ _
  simp only [Prod.mk.injEq, Int.even_iff, abs_eq (zero_le_one' ℤ), min_def]
  split_ifs <;> omega

private lemma exists_nb {b c : ℤ × ℤ} (h : hexagonalLattice.Adj b c) : ∃ i, c = nb b i := by
  rcases hexagonalLattice_adj_iff.1 h with h | h | ⟨h1, h⟩ | ⟨h1, h⟩
  · by_cases he : Even (b.1 + b.2)
    · exact ⟨0, by simp [nb, he, h]⟩
    · exact ⟨1, by simp [nb, he, h]⟩
  · by_cases he : Even (b.1 + b.2)
    · exact ⟨1, by simp [nb, he, h]⟩
    · exact ⟨0, by simp [nb, he, h]⟩
  · exact ⟨2, by simp [nb, h1, h]⟩
  · exact ⟨2, by simp [nb, h1, h]⟩

theorem hexPos_injective : Function.Injective hexPos := by
  intro a c h
  by_contra hne
  have := one_le_norm_hexPos_sub hne
  rw [h, sub_self, norm_zero] at this
  norm_num at this

theorem norm_hexPos_sub_of_adj {a b : ℤ × ℤ} (h : hexagonalLattice.Adj a b) :
    ‖hexPos b - hexPos a‖ = 1 := by
  obtain ⟨i, rfl⟩ := exists_nb h
  rw [hexPos_nb, norm_mul, sgn_norm, dir_norm, mul_one]

/-- The three neighbours of a vertex: their positions add up to three times its position. -/
theorem hexPos_add_add_of_adj {a b c d : ℤ × ℤ} (ha : hexagonalLattice.Adj b a)
    (hc : hexagonalLattice.Adj b c) (hd : hexagonalLattice.Adj b d) (hac : a ≠ c) (had : a ≠ d)
    (hcd : c ≠ d) : hexPos a + hexPos c + hexPos d = 3 * hexPos b := by
  obtain ⟨i, rfl⟩ := exists_nb ha
  obtain ⟨j, rfl⟩ := exists_nb hc
  obtain ⟨k, rfl⟩ := exists_nb hd
  have hij : i ≠ j := fun h => hac (by rw [h])
  have hik : i ≠ k := fun h => had (by rw [h])
  have hjk : j ≠ k := fun h => hcd (by rw [h])
  have e1 := hexPos_nb b i
  have e2 := hexPos_nb b j
  have e3 := hexPos_nb b k
  have := dir_sum hij hik hjk
  linear_combination e1 + e2 + e3 + sgn b * this

/-- Every turn of a walk without backtracking is a turn by `π/3` to the left or to the right. -/
theorem arg_turn_of_adj {a b c : ℤ × ℤ} (hab : hexagonalLattice.Adj a b)
    (hbc : hexagonalLattice.Adj b c) (hac : a ≠ c) :
    arg ((hexPos c - hexPos b) / (hexPos b - hexPos a)) = π / 3 ∨
      arg ((hexPos c - hexPos b) / (hexPos b - hexPos a)) = -(π / 3) := by
  obtain ⟨i, rfl⟩ := exists_nb hab.symm
  obtain ⟨j, rfl⟩ := exists_nb hbc
  have hij : i ≠ j := fun h => hac (by rw [h])
  have e1 := hexPos_nb b i
  have e2 := hexPos_nb b j
  have hne : hexPos b - hexPos (nb b i) ≠ 0 := by
    rw [← neg_sub, e1, neg_ne_zero]; exact mul_ne_zero (sgn_ne b) (dir_ne i)
  rcases dir_turn hij with hr | hr
  · left
    rw [← arg_rot_pos]
    congr 1
    rw [div_eq_iff hne]
    linear_combination e2 + (-sgn b) * hr + (⟨1 / 2, Real.sqrt 3 / 2⟩ : ℂ) * e1
  · right
    rw [← arg_rot_neg]
    congr 1
    rw [div_eq_iff hne]
    linear_combination e2 + (-sgn b) * hr + (⟨1 / 2, -(Real.sqrt 3 / 2)⟩ : ℂ) * e1

/-- Edges without a common vertex are disjoint. -/
theorem disjoint_segment_of_adj {a b c d : ℤ × ℤ} (hab : hexagonalLattice.Adj a b)
    (hcd : hexagonalLattice.Adj c d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Disjoint (segment ℝ (hexPos a) (hexPos b)) (segment ℝ (hexPos c) (hexPos d)) := by
  apply disj_aux (norm_hexPos_sub_of_adj hab) (norm_hexPos_sub_of_adj hcd)
    (one_le_norm_hexPos_sub hac) (one_le_norm_hexPos_sub had) (one_le_norm_hexPos_sub hbc)
    (one_le_norm_hexPos_sub hbd)

/-- Two edges with exactly one common vertex meet only there. -/
theorem segment_inter_segment_of_adj {a b c : ℤ × ℤ} (hab : hexagonalLattice.Adj a b)
    (hbc : hexagonalLattice.Adj b c) (hac : a ≠ c) :
    segment ℝ (hexPos a) (hexPos b) ∩ segment ℝ (hexPos b) (hexPos c) = {hexPos b} := by
  apply Set.Subset.antisymm
  · rintro p ⟨hp, hq⟩
    obtain ⟨i, rfl⟩ := exists_nb hab.symm
    obtain ⟨j, rfl⟩ := exists_nb hbc
    have hij : i ≠ j := fun h => hac (by rw [h])
    have e1 := hexPos_nb b i
    have e2 := hexPos_nb b j
    rw [segment_eq_image'] at hp hq
    obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hp
    obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := hq
    simp only [Complex.real_smul] at ht ⊢
    have key : ((1 - s : ℝ) : ℂ) * dir i = (t : ℂ) * dir j := by
      apply mul_left_cancel₀ (sgn_ne b)
      push_cast
      linear_combination (-1 + (s : ℂ)) * e1 + (t : ℂ) * e2 - ht
    have := dir_indep hij (by linarith) ht0 key
    rw [Set.mem_singleton_iff, ← ht, this]
    simp
  · rintro p rfl
    exact ⟨right_mem_segment _ _ _, left_mem_segment _ _ _⟩

private lemma hexPos_sub_ne {a b : ℤ × ℤ} (h : hexagonalLattice.Adj a b) :
    hexPos b - hexPos a ≠ 0 := by
  intro h0
  have := norm_hexPos_sub_of_adj h
  rw [h0, norm_zero] at this
  norm_num at this

/-- A full edge and the half of an adjacent edge away from their common vertex are disjoint. -/
private lemma half_disj {o e q : ℤ × ℤ} (hoe : hexagonalLattice.Adj o e)
    (heq : hexagonalLattice.Adj e q) (hoq : o ≠ q) :
    Disjoint (segment ℝ (hexPos o) (hexPos e))
      (segment ℝ (hexPos q) (midpoint ℝ (hexPos q) (hexPos e))) := by
  rw [Set.disjoint_left]
  intro p hp hq
  have hq' : p ∈ segment ℝ (hexPos e) (hexPos q) := by
    rw [segment_symm]
    exact (convex_segment _ _).segment_subset (left_mem_segment _ _ _)
      (midpoint_mem_segment _ _) hq
  have : p ∈ segment ℝ (hexPos o) (hexPos e) ∩ segment ℝ (hexPos e) (hexPos q) := ⟨hp, hq'⟩
  rw [segment_inter_segment_of_adj hoe heq hoq, Set.mem_singleton_iff] at this
  subst this
  exact not_mem_half (fun h => heq.ne (hexPos_injective h).symm) hq

/-- A self-avoiding walk from the midpoint of the edge `v 0 v 1` through `v 1, …, v m` to the
midpoint of the edge from `v m` to `e` is a simple polygonal path. The end `e` may be a vertex of
the walk. -/
theorem midPath_isSimplePath {v : ℕ → ℤ × ℤ} {m : ℕ} {e : ℤ × ℤ} (hm : 1 ≤ m)
    (hadj : ∀ k < m, hexagonalLattice.Adj (v k) (v (k + 1))) (hinj : Set.InjOn v (Set.Icc 0 m))
    (he : hexagonalLattice.Adj (v m) e) (hback : e ≠ v (m - 1)) :
    IsSimplePath (midPath v m e) (m + 1) := by
  obtain ⟨w, hwv, hwe⟩ : ∃ w : ℕ → ℤ × ℤ, (∀ k ≤ m, w k = v k) ∧ w (m + 1) = e :=
    ⟨fun k => if k ≤ m then v k else e, fun k hk => ite_eq_left hk, ite_eq_right (by omega)⟩
  have wadj : ∀ k ≤ m, hexagonalLattice.Adj (w k) (w (k + 1)) := by
    intro k hk
    rcases lt_or_eq_of_le hk with hk | rfl
    · rw [hwv k hk.le, hwv (k + 1) hk]; exact hadj k hk
    · rw [hwv k le_rfl, hwe]; exact he
  have winj : ∀ k ≤ m, ∀ l ≤ m, w k = w l → k = l := by
    intro k hk l hl h
    rw [hwv k hk, hwv l hl] at h
    exact hinj ⟨Nat.zero_le _, hk⟩ ⟨Nat.zero_le _, hl⟩ h
  have z0 : midPath v m e 0 = midpoint ℝ (hexPos (w 0)) (hexPos (w 1)) := by
    simp [midPath, hwv 0 (Nat.zero_le _), hwv 1 hm]
  have zk : ∀ k, 1 ≤ k → k ≤ m → midPath v m e k = hexPos (w k) := by
    intro k hk1 hk2
    simp [midPath, show k ≠ 0 by omega, hk2, hwv k hk2]
  have zm : midPath v m e (m + 1) = midpoint ℝ (hexPos (w m)) (hexPos (w (m + 1))) := by
    simp [midPath, hwv m le_rfl, hwe]
  have hsub : ∀ k ≤ m, segment ℝ (midPath v m e k) (midPath v m e (k + 1)) ⊆
      segment ℝ (hexPos (w k)) (hexPos (w (k + 1))) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [z0, zk 1 le_rfl hm]
      exact (convex_segment _ _).segment_subset (midpoint_mem_segment _ _)
        (right_mem_segment _ _ _)
    rcases lt_or_eq_of_le hk with hk' | rfl
    · rw [zk k hk0 hk, zk (k + 1) (by omega) hk']
    · rw [zk k hk0 le_rfl, zm]
      exact (convex_segment _ _).segment_subset (left_mem_segment _ _ _)
        (midpoint_mem_segment _ _)
  have hvec : ∀ k ≤ m, ∃ c : ℝ, 0 < c ∧ midPath v m e (k + 1) - midPath v m e k =
      c * (hexPos (w (k + 1)) - hexPos (w k)) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · refine ⟨1 / 2, by norm_num, ?_⟩
      rw [z0, zk 1 le_rfl hm, mid_eq]; push_cast; ring
    rcases lt_or_eq_of_le hk with hk' | rfl
    · refine ⟨1, by norm_num, ?_⟩
      rw [zk k hk0 hk, zk (k + 1) (by omega) hk']; push_cast; ring
    · refine ⟨1 / 2, by norm_num, ?_⟩
      rw [zk k hk0 le_rfl, zm, mid_eq]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · intro k hk h
    obtain ⟨c, hc, hv⟩ := hvec k (by omega)
    rw [h, sub_self] at hv
    rcases mul_eq_zero.1 hv.symm with h1 | h1
    · exact hc.ne' (by exact_mod_cast h1)
    · exact hexPos_sub_ne (wadj k (by omega)) h1
  · intro k hk
    obtain ⟨c₁, hc₁, hv₁⟩ := hvec k (by omega)
    obtain ⟨c₂, hc₂, hv₂⟩ := hvec (k + 1) (by omega)
    rw [show k + 2 = k + 1 + 1 from rfl, hv₂, hv₁, mul_div_mul_comm, ← ofReal_div,
      arg_ofReal_mul (div_pos hc₂ hc₁) _]
    have hne : w k ≠ w (k + 1 + 1) := by
      by_cases hk2 : k + 1 + 1 ≤ m
      · intro h
        have := winj k (by omega) (k + 1 + 1) hk2 h
        omega
      · rw [show k + 1 + 1 = m + 1 by omega, hwe, hwv k (by omega), show k = m - 1 by omega]
        exact hback.symm
    rcases arg_turn_of_adj (wadj k (by omega)) (wadj (k + 1) (by omega)) hne with h | h <;>
      rw [h] <;> intro h' <;> linarith [pi_pos]
  · intro i j hij hj
    have h1 : w i ≠ w j := fun h => by have := winj i (by omega) j (by omega) h; omega
    have h2 : w (i + 1) ≠ w j := fun h => by
      have := winj (i + 1) (by omega) j (by omega) h; omega
    by_cases hd : w i ≠ w (j + 1) ∧ w (i + 1) ≠ w (j + 1)
    · exact Disjoint.mono (hsub i (by omega)) (hsub j (by omega))
        (disjoint_segment_of_adj (wadj i (by omega)) (wadj j (by omega)) h1 hd.1 h2 hd.2)
    have hjm : j = m := by
      by_contra hjm
      apply hd
      constructor <;> intro h
      · have := winj i (by omega) (j + 1) (by omega) h; omega
      · have := winj (i + 1) (by omega) (j + 1) (by omega) h; omega
    subst hjm
    rw [zk j (by omega) le_rfl, zm, hwe]
    have adj2 : hexagonalLattice.Adj e (w j) := hwe ▸ (wadj j le_rfl).symm
    rcases not_and_or.1 hd with h | h <;> rw [not_not] at h
    · refine Disjoint.mono_left ((hsub i (by omega)).trans ?_)
        (half_disj (o := w (i + 1)) ?_ adj2 ?_)
      · rw [h, hwe, segment_symm]
      · have := (wadj i (by omega)).symm; rwa [h, hwe] at this
      · intro h'; have := winj (i + 1) (by omega) j le_rfl h'; omega
    · refine Disjoint.mono_left ((hsub i (by omega)).trans ?_)
        (half_disj (o := w i) ?_ adj2 ?_)
      · rw [h, hwe]
      · have := wadj i (by omega); rwa [h, hwe] at this
      · intro h'; have := winj i (by omega) j le_rfl h'; omega

/-- A cycle of the lattice is a simple polygon. -/
theorem loop_isSimpleLoop {w : ℕ → ℤ × ℤ} {n : ℕ} (hn : 3 ≤ n)
    (hadj : ∀ k < n, hexagonalLattice.Adj (w k) (w ((k + 1) % n)))
    (hinj : Set.InjOn w (Set.Iio n)) :
    IsSimpleLoop (fun k => hexPos (w (k % n))) n := by
  have hn0 : 0 < n := by omega
  have hmod1 : ∀ k, (k % n + 1) % n = (k + 1) % n := by
    intro k; rw [Nat.add_mod (k % n), Nat.mod_mod, ← Nat.add_mod]
  have adj' : ∀ k, hexagonalLattice.Adj (w (k % n)) (w ((k + 1) % n)) := by
    intro k; rw [← hmod1]; exact hadj _ (Nat.mod_lt _ hn0)
  have hmodinj : ∀ a b, w (a % n) = w (b % n) → a % n = b % n := fun a b h =>
    hinj (Nat.mod_lt _ hn0) (Nat.mod_lt _ hn0) h
  refine ⟨hn, fun k => by simp only [Nat.add_mod_right], ?_, ?_, ?_⟩
  · intro k _
    show hexPos (w ((k + 1) % n)) ≠ hexPos (w (k % n))
    exact fun h => hexPos_sub_ne (adj' k) (by rw [h, sub_self])
  · intro k hk
    show arg ((hexPos (w ((k + 2) % n)) - hexPos (w ((k + 1) % n))) /
      (hexPos (w ((k + 1) % n)) - hexPos (w (k % n)))) ≠ π
    have hne : w (k % n) ≠ w ((k + 2) % n) := by
      intro h
      have := hmodinj _ _ h
      rw [Nat.mod_eq_of_lt hk] at this
      rcases lt_or_ge (k + 2) n with h2 | h2
      · rw [Nat.mod_eq_of_lt h2] at this; omega
      · rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at this; omega
    have adj'' : hexagonalLattice.Adj (w ((k + 1) % n)) (w ((k + 2) % n)) := adj' (k + 1)
    rcases arg_turn_of_adj (adj' k) adj'' hne with h | h <;> rw [h] <;> intro h' <;>
      linarith [pi_pos]
  · intro i j hij hj hi0
    show Disjoint (segment ℝ (hexPos (w (i % n))) (hexPos (w ((i + 1) % n))))
      (segment ℝ (hexPos (w (j % n))) (hexPos (w ((j + 1) % n))))
    have ei : i % n = i := Nat.mod_eq_of_lt (by omega)
    have ei1 : (i + 1) % n = i + 1 := Nat.mod_eq_of_lt (by omega)
    have ej : j % n = j := Nat.mod_eq_of_lt hj
    have ej1 : (j + 1) % n = j + 1 ∨ ((j + 1) % n = 0 ∧ i ≠ 0) := by
      rcases lt_or_eq_of_le (show j + 1 ≤ n by omega) with h | h
      · exact Or.inl (Nat.mod_eq_of_lt h)
      · right; rw [h, Nat.mod_self]; exact ⟨rfl, fun hi => hi0 hi (by omega)⟩
    have dist : ∀ a b, a % n ≠ b % n → w (a % n) ≠ w (b % n) := fun a b hab h =>
      hab (hmodinj a b h)
    apply disjoint_segment_of_adj (adj' i) (adj' j) <;> apply dist <;>
      rcases ej1 with h | ⟨h, h'⟩ <;> simp only [ei, ei1, ej, h] <;> omega

end HexWind

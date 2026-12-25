module

public import HexWind.Defs
public import HexWind.Arg

/-!
# Hopf's formula for polygonal paths

The turning of a simple polygonal path equals the angle swept by the secants from its first point
plus the angle swept by the secants to its last point (Hopf's proof of the Umlaufsatz, done on the
grid of pairs of vertices). For a closed polygon both sweeps are taken from one vertex.
-/

@[expose] public section

open Complex Real

namespace HexWind

/-- The polygonal path through `z 0, …, z N` is simple: consecutive points differ, the path never
reverses at a vertex, and segments that are not consecutive are disjoint. -/
structure IsSimplePath (z : ℕ → ℂ) (N : ℕ) : Prop where
  ne : ∀ k < N, z (k + 1) ≠ z k
  noBack : ∀ k, k + 2 ≤ N → arg ((z (k + 2) - z (k + 1)) / (z (k + 1) - z k)) ≠ π
  disj : ∀ i j, i + 2 ≤ j → j < N →
    Disjoint (segment ℝ (z i) (z (i + 1))) (segment ℝ (z j) (z (j + 1)))

/-- The closed polygon through `z 0, …, z (N - 1)`, given by a function of period `N`, is simple:
consecutive points differ, it never reverses at a vertex, and segments that are not consecutive
(cyclically) are disjoint. -/
structure IsSimpleLoop (z : ℕ → ℂ) (N : ℕ) : Prop where
  three : 3 ≤ N
  periodic : ∀ k, z (k + N) = z k
  ne : ∀ k < N, z (k + 1) ≠ z k
  noBack : ∀ k < N, arg ((z (k + 2) - z (k + 1)) / (z (k + 1) - z k)) ≠ π
  disj : ∀ i j, i + 2 ≤ j → j < N → (i = 0 → j ≠ N - 1) →
    Disjoint (segment ℝ (z i) (z (i + 1))) (segment ℝ (z j) (z (j + 1)))


section Helpers

/-- Two disjoint segments `[p, p']` and `[q, q']`: going from `q - p` to `q' - p'` around the
square of differences in either order gives the same angle. -/
private theorem arg_cell {p p' q q' : ℂ} (h : Disjoint (segment ℝ p p') (segment ℝ q q')) :
    arg ((q' - p) / (q - p)) + arg ((q' - p') / (q' - p)) =
      arg ((q - p') / (q - p)) + arg ((q' - p') / (q - p')) := by
  obtain ⟨c, hc⟩ := exists_inHalfPlane_sub_of_disjoint h
  exact arg_div_add_arg_div_eq (hc _ (left_mem_segment ℝ _ _) _ (left_mem_segment ℝ _ _))
    (hc _ (left_mem_segment ℝ _ _) _ (right_mem_segment ℝ _ _))
    (hc _ (right_mem_segment ℝ _ _) _ (right_mem_segment ℝ _ _))
    (hc _ (right_mem_segment ℝ _ _) _ (left_mem_segment ℝ _ _))

/-- A nonzero `w` off the negative real axis and `1` lie in one open half-plane. -/
private theorem inHalfPlane_one_and {w : ℂ} (hw : w ≠ 0) (hpi : arg w ≠ π) :
    InHalfPlane ((‖w‖ : ℂ) + w) 1 ∧ InHalfPlane ((‖w‖ : ℂ) + w) w := by
  have hpos : 0 < ‖w‖ + w.re := by
    by_cases him : w.im = 0
    · have : 0 < w.re := by
        rcases lt_trichotomy w.re 0 with h | h | h
        · exact absurd (arg_eq_pi_iff.2 ⟨h, him⟩) hpi
        · exact absurd (Complex.ext h him) hw
        · exact h
      linarith [norm_nonneg w]
    · have := abs_re_lt_norm.2 him
      linarith [neg_abs_le w.re]
  have hure : ((‖w‖ : ℂ) + w).re = ‖w‖ + w.re := by simp
  have huim : ((‖w‖ : ℂ) + w).im = w.im := by simp
  have hu0 : (‖w‖ : ℂ) + w ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hure
    linarith
  have hnu : 0 < normSq ((‖w‖ : ℂ) + w) := normSq_pos.2 hu0
  constructor
  · unfold InHalfPlane
    rw [Complex.div_re, hure, huim, ← add_div]
    apply div_pos _ hnu
    simp only [Complex.one_re, Complex.one_im]
    linarith
  · unfold InHalfPlane
    rw [Complex.div_re, hure, huim, ← add_div]
    apply div_pos _ hnu
    have h2 : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by rw [Complex.sq_norm, normSq_apply]
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
    nlinarith

/-- Two nonzero vectors that do not point in opposite directions lie in one open half-plane. -/
private theorem exists_inHalfPlane_pair {a c : ℂ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hac : arg (c / a) ≠ π) :
    ∃ h : ℂ, InHalfPlane h a ∧ InHalfPlane h c := by
  obtain ⟨h1, h2⟩ := inHalfPlane_one_and (div_ne_zero hc ha) hac
  refine ⟨a * ((‖c / a‖ : ℂ) + c / a), ?_, ?_⟩
  · unfold InHalfPlane at h1 ⊢
    rwa [div_mul_eq_div_div, div_self ha]
  · unfold InHalfPlane at h2 ⊢
    rwa [div_mul_eq_div_div]

/-- The angle at the middle vertex of a triangle `p, q, r` splits along the side `[p, r]`. -/
private theorem arg_triangle {p q r : ℂ} (h1 : q - p ≠ 0) (h2 : r - q ≠ 0)
    (h3 : arg ((r - q) / (q - p)) ≠ π) :
    arg ((r - p) / (q - p)) + arg ((r - q) / (r - p)) = arg ((r - q) / (q - p)) := by
  obtain ⟨h, ha, hc⟩ := exists_inHalfPlane_pair h1 h2 h3
  have hb : InHalfPlane h (r - p) := by
    have := ha.add hc
    rwa [show q - p + (r - q) = r - p by ring] at this
  exact arg_div_add_arg_div ha hb hc

private theorem arg_sub_div_sub_comm (a b c d : ℂ) :
    arg ((a - b) / (c - d)) = arg ((b - a) / (d - c)) := by
  rw [← neg_sub b a, ← neg_sub d c, neg_div_neg_eq]

private theorem IsSimplePath.mono {z : ℕ → ℂ} {N : ℕ} (hs : IsSimplePath z (N + 1)) :
    IsSimplePath z N :=
  ⟨fun k hk => hs.ne k (by omega), fun k hk => hs.noBack k (by omega),
    fun i j hij hj => hs.disj i j hij (by omega)⟩

/-- Hopf's formula for a path with `n + 1` segments. -/
private theorem hopf_aux (z : ℕ → ℂ) (n : ℕ) (hs : IsSimplePath z (n + 1)) :
    turning z (n + 1) =
      ∑ l ∈ Finset.range n, arg ((z (l + 2) - z 0) / (z (l + 1) - z 0)) +
        ∑ k ∈ Finset.range n, arg ((z (n + 1) - z (k + 1)) / (z (n + 1) - z k)) := by
  induction n with
  | zero => simp [turning]
  | succ n ih =>
    have ih := ih hs.mono
    show turning z (n + 2) =
      ∑ l ∈ Finset.range (n + 1), arg ((z (l + 2) - z 0) / (z (l + 1) - z 0)) +
        ∑ k ∈ Finset.range (n + 1), arg ((z (n + 2) - z (k + 1)) / (z (n + 2) - z k))
    have hturn : turning z (n + 2) = turning z (n + 1) +
        arg ((z (n + 2) - z (n + 1)) / (z (n + 1) - z n)) :=
      Finset.sum_range_succ (fun k => arg ((z (k + 2) - z (k + 1)) / (z (k + 1) - z k))) n
    have key : ∀ i ∈ Finset.range n,
        arg ((z (n + 2) - z (i + 1)) / (z (n + 2) - z i)) -
          arg ((z (n + 1) - z (i + 1)) / (z (n + 1) - z i)) =
        arg ((z (n + 2) - z (i + 1)) / (z (n + 1) - z (i + 1))) -
          arg ((z (n + 2) - z i) / (z (n + 1) - z i)) := by
      intro i hi
      have hi := Finset.mem_range.1 hi
      have := arg_cell (hs.disj i (n + 1) (by omega) (by omega))
      have h' : arg ((z (n + 2) - z i) / (z (n + 1) - z i)) +
          arg ((z (n + 2) - z (i + 1)) / (z (n + 2) - z i)) =
          arg ((z (n + 1) - z (i + 1)) / (z (n + 1) - z i)) +
          arg ((z (n + 2) - z (i + 1)) / (z (n + 1) - z (i + 1))) := this
      linarith
    have hcol := (Finset.sum_congr rfl key).trans
      (Finset.sum_range_sub (fun i => arg ((z (n + 2) - z i) / (z (n + 1) - z i))) n)
    rw [Finset.sum_sub_distrib] at hcol
    have htri : arg ((z (n + 2) - z n) / (z (n + 1) - z n)) +
        arg ((z (n + 2) - z (n + 1)) / (z (n + 2) - z n)) =
        arg ((z (n + 2) - z (n + 1)) / (z (n + 1) - z n)) :=
      arg_triangle (sub_ne_zero.2 (hs.ne n (by omega))) (sub_ne_zero.2 (hs.ne (n + 1) (by omega)))
        (hs.noBack n (by omega))
    rw [hturn, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

private theorem abs_sub_lt_pi_of {a b : ℝ} (ha : |a| ≤ π / 2) (hb : |b| < π / 2) : |a - b| < π := by
  rw [abs_le] at ha
  rw [abs_lt] at hb ⊢
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

private theorem abs_sub_lt_pi_of' {a b : ℝ} (ha : |a| < π / 2) (hb : |b| ≤ π / 2) :
    |a - b| < π := by
  rw [abs_lt] at ha ⊢
  rw [abs_le] at hb
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

private theorem sum_range_shift_periodic (f : ℕ → ℝ) {N : ℕ} (hf : ∀ j, f (j + N) = f j) (s : ℕ) :
    ∑ k ∈ Finset.range N, f (k + s) = ∑ k ∈ Finset.range N, f k := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have h1 : ∑ k ∈ Finset.range (N + 1), f (k + s) =
        ∑ k ∈ Finset.range N, f (k + s) + f (N + s) := Finset.sum_range_succ _ _
    have h2 : ∑ k ∈ Finset.range (N + 1), f (k + s) =
        ∑ k ∈ Finset.range N, f (k + 1 + s) + f (0 + s) := Finset.sum_range_succ' _ _
    have h3 : f (N + s) = f (0 + s) := by rw [zero_add, add_comm]; exact hf s
    have h4 : ∑ k ∈ Finset.range N, f (k + (s + 1)) = ∑ k ∈ Finset.range N, f (k + 1 + s) :=
      Finset.sum_congr rfl fun k _ => by rw [show k + (s + 1) = k + 1 + s by omega]
    rw [h4]
    linarith

private theorem IsSimpleLoop.shift_one {z : ℕ → ℂ} {N : ℕ} (hs : IsSimpleLoop z N) :
    IsSimpleLoop (fun k => z (k + 1)) N := by
  have hN := hs.three
  have hz0 : z N = z 0 := by simpa using hs.periodic 0
  have hz1 : z (N + 1) = z 1 := by rw [add_comm]; exact hs.periodic 1
  have hz2 : z (N + 2) = z 2 := by rw [add_comm]; exact hs.periodic 2
  refine ⟨hN, fun k => ?_, fun k hk => ?_, fun k hk => ?_, fun i j hij hj hi0 => ?_⟩
  · show z (k + N + 1) = z (k + 1)
    rw [show k + N + 1 = k + 1 + N by omega]
    exact hs.periodic _
  · show z (k + 1 + 1) ≠ z (k + 1)
    rcases Nat.lt_or_ge (k + 1) N with h | h
    · exact hs.ne (k + 1) h
    · have hk' : k + 1 = N := by omega
      rw [hk', hz1, hz0]
      exact hs.ne 0 (by omega)
  · show arg ((z (k + 1 + 2) - z (k + 1 + 1)) / (z (k + 1 + 1) - z (k + 1))) ≠ π
    rcases Nat.lt_or_ge (k + 1) N with h | h
    · exact hs.noBack (k + 1) h
    · have hk' : k + 1 = N := by omega
      rw [hk', hz2, hz1, hz0]
      exact hs.noBack 0 (by omega)
  · show Disjoint (segment ℝ (z (i + 1)) (z (i + 1 + 1))) (segment ℝ (z (j + 1)) (z (j + 1 + 1)))
    rcases Nat.lt_or_ge (j + 1) N with h | h
    · exact hs.disj (i + 1) (j + 1) (by omega) h (fun h' => absurd h' (by omega))
    · have hk' : j + 1 = N := by omega
      have hi : i ≠ 0 := fun h' => hi0 h' (by omega)
      rw [hk', hz1, hz0]
      exact (hs.disj 0 (i + 1) (by omega) (by omega) (fun _ => by omega)).symm

private theorem IsSimpleLoop.eq_mod {z : ℕ → ℂ} {N : ℕ} (hs : IsSimpleLoop z N) (k : ℕ) :
    z k = z (k % N) := by
  have h : ∀ a q, z (a + N * q) = z a := by
    intro a q
    induction q with
    | zero => simp
    | succ q ih => rw [mul_add, mul_one, ← add_assoc, hs.periodic, ih]
  have := h (k % N) (k / N)
  rwa [Nat.mod_add_div] at this

private theorem arg_div_I_bounds {v : ℂ} (hv : 0 < v.im ∨ (v.im = 0 ∧ 0 < v.re)) :
    |arg (v / I)| ≤ π / 2 ∧ arg (v / I) < π / 2 := by
  have hre : (v / I).re = v.im := by simp [Complex.div_I]
  have him : (v / I).im = -v.re := by simp [Complex.div_I]
  have h1 : |arg (v / I)| ≤ π / 2 := by
    rw [abs_arg_le_pi_div_two_iff, hre]
    rcases hv with h | h
    · exact h.le
    · exact h.1.ge
  refine ⟨h1, lt_of_le_of_ne (abs_le.1 h1).2 fun h => ?_⟩
  rw [arg_eq_pi_div_two_iff, hre, him] at h
  rcases hv with h' | h'
  · linarith [h.1]
  · linarith [h.2, h'.2]

/-- Moving the centre from `c` to `c'` (auxiliary form of `sum_arg_sub_center`). -/
private theorem sum_arg_sub_center_aux (z : ℕ → ℂ) (n : ℕ) {c c' : ℂ}
    (h : ∀ k < n, Disjoint (segment ℝ c c') (segment ℝ (z k) (z (k + 1)))) :
    ∑ k ∈ Finset.range n, arg ((z (k + 1) - c') / (z k - c')) -
        ∑ k ∈ Finset.range n, arg ((z (k + 1) - c) / (z k - c)) =
      arg ((z n - c') / (z n - c)) - arg ((z 0 - c') / (z 0 - c)) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl fun k hk => ?_).trans
    (Finset.sum_range_sub (fun k => arg ((z k - c') / (z k - c))) n)
  have := arg_cell (h k (Finset.mem_range.1 hk))
  show _ = arg ((z (k + 1) - c') / (z (k + 1) - c)) - arg ((z k - c') / (z k - c))
  linarith

private theorem IsSimplePath.last_ne_first {z : ℕ → ℂ} {N : ℕ} (hs : IsSimplePath z N)
    (hN : 2 ≤ N) : z N ≠ z 0 := by
  intro heq
  rcases Nat.lt_or_ge N 3 with h | h
  · obtain rfl : N = 2 := by omega
    have h1 := hs.noBack 0 (by omega)
    have h0 : z 1 - z 0 ≠ 0 := sub_ne_zero.2 (hs.ne 0 (by omega))
    apply h1
    show arg ((z 2 - z 1) / (z 1 - z 0)) = π
    rw [heq, ← neg_sub, neg_div, div_self h0, arg_neg_one]
  · have hd := hs.disj 0 (N - 1) (by omega) (by omega)
    refine Set.disjoint_left.1 hd (left_mem_segment ℝ (z 0) (z (0 + 1))) ?_
    rw [show N - 1 + 1 = N by omega, ← heq]
    exact right_mem_segment ℝ _ _

end Helpers

/-- Hopf's formula for an open simple path. -/
theorem turning_eq_hopf {z : ℕ → ℂ} {N : ℕ} (hs : IsSimplePath z N) :
    turning z N =
      ∑ l ∈ Finset.range (N - 1), arg ((z (l + 2) - z 0) / (z (l + 1) - z 0)) +
        ∑ k ∈ Finset.range (N - 1), arg ((z N - z (k + 1)) / (z N - z k)) := by
  rcases N with _ | n
  · simp [turning]
  · simpa only [Nat.add_sub_cancel] using hopf_aux z n hs

/-- Hopf's formula for a closed simple polygon, with both sweeps taken from the vertex `z 0`. -/
theorem loopTurning_eq_hopf {z : ℕ → ℂ} {N : ℕ} (hs : IsSimpleLoop z N) :
    loopTurning z N =
      2 * ∑ l ∈ Finset.range (N - 2), arg ((z (l + 2) - z 0) / (z (l + 1) - z 0)) +
        2 * arg ((z 1 - z 0) / (z 0 - z (N - 1))) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by have := hs.three; omega⟩
  rw [show m + 3 - 2 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega]
  have hz3 : z (m + 3) = z 0 := by have := hs.periodic 0; rwa [zero_add] at this
  have hz4 : z (m + 4) = z 1 := by
    have := hs.periodic 1
    rwa [show 1 + (m + 3) = m + 4 by omega] at this
  have hp : IsSimplePath z (m + 2) := ⟨fun k hk => hs.ne k (by omega),
    fun k hk => hs.noBack k (by omega),
    fun i j hij hj => hs.disj i j hij (by omega) (fun _ => by omega)⟩
  have hH : turning z (m + 2) =
      ∑ l ∈ Finset.range (m + 1), arg ((z (l + 2) - z 0) / (z (l + 1) - z 0)) +
        ∑ k ∈ Finset.range (m + 1), arg ((z (m + 2) - z (k + 1)) / (z (m + 2) - z k)) :=
    turning_eq_hopf hp
  have e1 : loopTurning z (m + 3) =
      ∑ k ∈ Finset.range (m + 2), arg ((z (k + 2) - z (k + 1)) / (z (k + 1) - z k)) +
        arg ((z (m + 4) - z (m + 3)) / (z (m + 3) - z (m + 2))) :=
    Finset.sum_range_succ (fun k => arg ((z (k + 2) - z (k + 1)) / (z (k + 1) - z k))) (m + 2)
  have e2 : ∑ k ∈ Finset.range (m + 2), arg ((z (k + 2) - z (k + 1)) / (z (k + 1) - z k)) =
      turning z (m + 2) + arg ((z (m + 3) - z (m + 2)) / (z (m + 2) - z (m + 1))) :=
    Finset.sum_range_succ (fun k => arg ((z (k + 2) - z (k + 1)) / (z (k + 1) - z k))) (m + 1)
  have hG : ∑ k ∈ Finset.range (m + 1), arg ((z (m + 2) - z (k + 1)) / (z (m + 2) - z k)) =
      ∑ k ∈ Finset.range m, arg ((z (k + 2) - z (m + 2)) / (z (k + 1) - z (m + 2))) +
        arg ((z 1 - z (m + 2)) / (z 0 - z (m + 2))) := by
    rw [Finset.sum_range_succ']
    congr 1
    · exact Finset.sum_congr rfl fun k _ => arg_sub_div_sub_comm _ _ _ _
    · exact arg_sub_div_sub_comm _ _ _ _
  have hFs : ∑ l ∈ Finset.range (m + 1), arg ((z (l + 2) - z 0) / (z (l + 1) - z 0)) =
      ∑ k ∈ Finset.range m, arg ((z (k + 2) - z 0) / (z (k + 1) - z 0)) +
        arg ((z (m + 2) - z 0) / (z (m + 1) - z 0)) := Finset.sum_range_succ _ _
  have hC : ∑ k ∈ Finset.range m, arg ((z (k + 2) - z 0) / (z (k + 1) - z 0)) -
      ∑ k ∈ Finset.range m, arg ((z (k + 2) - z (m + 2)) / (z (k + 1) - z (m + 2))) =
      arg ((z (m + 1) - z 0) / (z (m + 1) - z (m + 2))) -
        arg ((z 1 - z 0) / (z 1 - z (m + 2))) :=
    sum_arg_sub_center_aux (fun k => z (k + 1)) m (fun k hk => by
      have hd := hs.disj (k + 1) (m + 2) (by omega) (by omega) (fun h => absurd h (by omega))
      rw [show m + 2 + 1 = m + 3 by omega, hz3] at hd
      exact hd.symm)
  have h1 : z 0 - z (m + 2) ≠ 0 := by
    refine sub_ne_zero.2 ?_
    rw [← hz3]
    exact hs.ne (m + 2) (by omega)
  have h3 : arg ((z (m + 4) - z (m + 3)) / (z (m + 3) - z (m + 2))) ≠ π :=
    hs.noBack (m + 2) (by omega)
  rw [hz4, hz3] at h3
  have h3' : arg ((z (m + 3) - z (m + 2)) / (z (m + 2) - z (m + 1))) ≠ π :=
    hs.noBack (m + 1) (by omega)
  rw [hz3] at h3'
  have htri0 := arg_triangle h1 (sub_ne_zero.2 (hs.ne 0 (by omega))) h3
  have htri1 := arg_triangle (sub_ne_zero.2 (hs.ne (m + 1) (by omega))) h1 h3'
  have c1 := arg_sub_div_sub_comm (z 0) (z (m + 1)) (z (m + 2)) (z (m + 1))
  have c2 := arg_sub_div_sub_comm (z 0) (z (m + 2)) (z 0) (z (m + 1))
  rw [e1, e2, hH, hz4, hz3]
  linarith

/-- Moving the centre along a segment that meets none of the segments of the path changes the
angle swept by the path only through its two ends. -/
theorem sum_arg_sub_center (z : ℕ → ℂ) (n : ℕ) {c c' : ℂ}
    (h : ∀ k < n, Disjoint (segment ℝ c c') (segment ℝ (z k) (z (k + 1)))) :
    ∑ k ∈ Finset.range n, arg ((z (k + 1) - c') / (z k - c')) -
        ∑ k ∈ Finset.range n, arg ((z (k + 1) - c) / (z k - c)) =
      arg ((z n - c') / (z n - c)) - arg ((z 0 - c') / (z 0 - c)) := by
  exact sum_arg_sub_center_aux z n h

/-- The turning of a simple path whose first point lies on one side of all later points and whose
last point lies on one side of all earlier points; the last point may lie on the boundary line of
the first half-plane and vice versa. -/
theorem turning_eq_of_extremal {z : ℕ → ℂ} {N : ℕ} (hs : IsSimplePath z N) (hN : 1 ≤ N)
    {h₀ h₁ : ℂ}
    (hstart : ∀ l, 1 ≤ l → l < N → InHalfPlane h₀ (z l - z 0))
    (hend : ∀ k, 1 ≤ k → k < N → InHalfPlane h₁ (z N - z k))
    (h₀N : 0 ≤ ((z N - z 0) / h₀).re) (h₁N : 0 ≤ ((z N - z 0) / h₁).re) :
    turning z N =
      arg ((z N - z (N - 1)) / h₁) - arg ((z 1 - z 0) / h₀) +
        (arg ((z N - z 0) / h₀) - arg ((z N - z 0) / h₁)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rcases n with _ | n
  · show turning z 1 = arg ((z 1 - z 0) / h₁) - arg ((z 1 - z 0) / h₀) +
      (arg ((z 1 - z 0) / h₀) - arg ((z 1 - z 0) / h₁))
    rw [show turning z 1 = 0 by simp [turning]]
    ring
  show turning z (n + 2) = arg ((z (n + 2) - z (n + 1)) / h₁) - arg ((z 1 - z 0) / h₀) +
    (arg ((z (n + 2) - z 0) / h₀) - arg ((z (n + 2) - z 0) / h₁))
  have hH : turning z (n + 2) =
      ∑ l ∈ Finset.range (n + 1), arg ((z (l + 2) - z 0) / (z (l + 1) - z 0)) +
        ∑ k ∈ Finset.range (n + 1), arg ((z (n + 2) - z (k + 1)) / (z (n + 2) - z k)) :=
    turning_eq_hopf hs
  have hNe : z (n + 2) ≠ z 0 := IsSimplePath.last_ne_first hs (by omega)
  have h0ne : h₀ ≠ 0 := (hstart 1 le_rfl (by omega)).dir_ne_zero
  have h1ne : h₁ ≠ 0 := (hend 1 le_rfl (by omega)).dir_ne_zero
  have hS1 : ∑ l ∈ Finset.range (n + 1), arg ((z (l + 2) - z 0) / (z (l + 1) - z 0)) =
      arg ((z (n + 2) - z 0) / h₀) - arg ((z 1 - z 0) / h₀) :=
    sum_arg_div_eq_of_abs_lt (fun l => z (l + 1) - z 0) h0ne
      (fun k hk => by
        rcases Nat.lt_or_ge k (n + 1) with h | h
        · exact (hstart (k + 1) (by omega) (by omega)).ne_zero
        · obtain rfl : k = n + 1 := by omega
          exact sub_ne_zero.2 hNe)
      (fun k hk => by
        have h2 := (hstart (k + 1) (by omega) (by omega)).abs_arg_lt
        refine abs_sub_lt_pi_of ?_ h2
        rcases Nat.lt_or_ge (k + 1) (n + 1) with h | h
        · exact (hstart (k + 1 + 1) (by omega) (by omega)).abs_arg_lt.le
        · obtain rfl : k = n := by omega
          exact abs_arg_le_pi_div_two_iff.2 h₀N)
  have hS2 : ∑ k ∈ Finset.range (n + 1), arg ((z (n + 2) - z (k + 1)) / (z (n + 2) - z k)) =
      arg ((z (n + 2) - z (n + 1)) / h₁) - arg ((z (n + 2) - z 0) / h₁) :=
    sum_arg_div_eq_of_abs_lt (fun k => z (n + 2) - z k) h1ne
      (fun k hk => by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h
          exact sub_ne_zero.2 hNe
        · exact (hend k h (by omega)).ne_zero)
      (fun k hk => by
        have h2 := (hend (k + 1) (by omega) (by omega)).abs_arg_lt
        refine abs_sub_lt_pi_of' h2 ?_
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h
          exact abs_arg_le_pi_div_two_iff.2 h₁N
        · exact (hend k h (by omega)).abs_arg_lt.le)
  rw [hH, hS1, hS2]
  ring

/-- The turning of a closed polygon does not depend on where it starts. -/
theorem loopTurning_shift {z : ℕ → ℂ} {N : ℕ} (hper : ∀ k, z (k + N) = z k) (s : ℕ) :
    loopTurning (fun k => z (k + s)) N = loopTurning z N := by
  have hf : ∀ j, (fun j => arg ((z (j + 2) - z (j + 1)) / (z (j + 1) - z j))) (j + N) =
      (fun j => arg ((z (j + 2) - z (j + 1)) / (z (j + 1) - z j))) j := by
    intro j
    show arg ((z (j + N + 2) - z (j + N + 1)) / (z (j + N + 1) - z (j + N))) =
      arg ((z (j + 2) - z (j + 1)) / (z (j + 1) - z j))
    rw [show j + N + 2 = j + 2 + N by omega, show j + N + 1 = j + 1 + N by omega, hper, hper,
      hper]
  calc loopTurning (fun k => z (k + s)) N
      = ∑ k ∈ Finset.range N,
          arg ((z (k + s + 2) - z (k + s + 1)) / (z (k + s + 1) - z (k + s))) := by
        unfold loopTurning
        refine Finset.sum_congr rfl fun k _ => ?_
        show arg ((z (k + 2 + s) - z (k + 1 + s)) / (z (k + 1 + s) - z (k + s))) = _
        rw [show k + 2 + s = k + s + 2 by omega, show k + 1 + s = k + s + 1 by omega]
    _ = loopTurning z N :=
        sum_range_shift_periodic (fun j => arg ((z (j + 2) - z (j + 1)) / (z (j + 1) - z j)))
          hf s

theorem IsSimpleLoop.shift {z : ℕ → ℂ} {N : ℕ} (hs : IsSimpleLoop z N) (s : ℕ) :
    IsSimpleLoop (fun k => z (k + s)) N := by
  induction s with
  | zero => exact hs
  | succ s ih =>
    have e : (fun k => z (k + (s + 1))) = fun k => (fun k => z (k + s)) (k + 1) :=
      funext fun k => by
        show z (k + (s + 1)) = z (k + 1 + s)
        rw [show k + 1 + s = k + (s + 1) by omega]
    rw [e]
    exact IsSimpleLoop.shift_one ih

/-- The Umlaufsatz when `z 0` is the lowest vertex (least imaginary part, then least real
part). -/
private theorem umlauf_of_lowest {z : ℕ → ℂ} {N : ℕ} (hs : IsSimpleLoop z N)
    (hlow : ∀ l < N, (z 0).im < (z l).im ∨ ((z 0).im = (z l).im ∧ (z 0).re ≤ (z l).re)) :
    loopTurning z N = 2 * π ∨ loopTurning z N = -(2 * π) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by have := hs.three; omega⟩
  have hz3 : z (m + 3) = z 0 := by have := hs.periodic 0; rwa [zero_add] at this
  have hH := loopTurning_eq_hopf hs
  rw [show m + 3 - 2 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega] at hH
  have hdist : ∀ l, 1 ≤ l → l ≤ m + 2 → z l ≠ z 0 := by
    intro l hl1 hl2 heq
    rcases Nat.lt_or_ge l 2 with h | h
    · obtain rfl : l = 1 := by omega
      exact hs.ne 0 (by omega) heq
    rcases Nat.lt_or_ge l (m + 2) with h' | h'
    · have hd := hs.disj 0 l (by omega) (by omega) (fun _ => by omega)
      refine Set.disjoint_left.1 hd (left_mem_segment ℝ (z 0) (z (0 + 1))) ?_
      rw [← heq]
      exact left_mem_segment ℝ _ _
    · obtain rfl : l = m + 2 := by omega
      have := hs.ne (m + 2) (by omega)
      rw [show m + 2 + 1 = m + 3 by omega, hz3] at this
      exact this heq.symm
  have hstrict : ∀ l, 1 ≤ l → l ≤ m + 2 →
      0 < (z l - z 0).im ∨ ((z l - z 0).im = 0 ∧ 0 < (z l - z 0).re) := by
    intro l hl1 hl2
    simp only [Complex.sub_im, Complex.sub_re]
    rcases hlow l (by omega) with h | ⟨h1, h2⟩
    · left; linarith
    · right
      refine ⟨by linarith, ?_⟩
      rcases lt_or_eq_of_le h2 with h | h
      · linarith
      · exact absurd (Complex.ext h.symm h1.symm) (hdist l hl1 hl2)
  have hne : ∀ k ≤ m + 1, z (k + 1) - z 0 ≠ 0 := fun k hk =>
    sub_ne_zero.2 (hdist (k + 1) (by omega) (by omega))
  have hF : ∑ l ∈ Finset.range (m + 1), arg ((z (l + 2) - z 0) / (z (l + 1) - z 0)) =
      arg ((z (m + 2) - z 0) / I) - arg ((z 1 - z 0) / I) :=
    sum_arg_div_eq_of_abs_lt (fun l => z (l + 1) - z 0) I_ne_zero hne (fun k hk => by
      show |arg ((z (k + 2) - z 0) / I) - arg ((z (k + 1) - z 0) / I)| < π
      have h1 := arg_div_I_bounds (hstrict (k + 2) (by omega) (by omega))
      have h2 := arg_div_I_bounds (hstrict (k + 1) (by omega) (by omega))
      have h1' := abs_le.1 h1.1
      have h2' := abs_le.1 h2.1
      rw [abs_lt]
      constructor <;> linarith [h1'.1, h2'.1, h1.2, h2.2])
  have hα0 : z 1 - z 0 ≠ 0 := hne 0 (by omega)
  have hβ0 : z (m + 2) - z 0 ≠ 0 := hne (m + 1) le_rfl
  have hb1 := arg_div_I_bounds (hstrict 1 le_rfl (by omega))
  have hb2 := arg_div_I_bounds (hstrict (m + 2) (by omega) le_rfl)
  have hang : (arg ((z 1 - z 0) / (z 0 - z (m + 2))) : Real.Angle) =
      ((arg ((z 1 - z 0) / I) - arg ((z (m + 2) - z 0) / I) - π : ℝ) : Real.Angle) := by
    rw [show z 0 - z (m + 2) = -(z (m + 2) - z 0) by ring,
      arg_div_coe_angle hα0 (neg_ne_zero.2 hβ0), arg_neg_coe_angle hβ0,
      Real.Angle.coe_sub, Real.Angle.coe_sub, arg_div_coe_angle hα0 I_ne_zero,
      arg_div_coe_angle hβ0 I_ne_zero]
    abel
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  have hl := neg_pi_lt_arg ((z 1 - z 0) / (z 0 - z (m + 2)))
  have hu := arg_le_pi ((z 1 - z 0) / (z 0 - z (m + 2)))
  have hb1' := abs_le.1 hb1.1
  have hb2' := abs_le.1 hb2.1
  have hk1 : -1 < k := by
    have : (-1 : ℝ) < k := by nlinarith [pi_pos, hb1'.1, hb2'.1, hb1.2, hb2.2]
    exact_mod_cast this
  have hk2 : k < 2 := by
    have : (k : ℝ) < 2 := by nlinarith [pi_pos, hb1'.1, hb2'.1, hb1.2, hb2.2]
    exact_mod_cast this
  have hk' : k = 0 ∨ k = 1 := by omega
  rcases hk' with rfl | rfl
  · right
    simp only [Int.cast_zero, mul_zero] at hk
    rw [hH]
    linarith
  · left
    simp only [Int.cast_one, mul_one] at hk
    rw [hH]
    linarith

/-- The Umlaufsatz for simple polygons. -/
theorem loopTurning_eq_two_pi_or {z : ℕ → ℂ} {N : ℕ} (hs : IsSimpleLoop z N) :
    loopTurning z N = 2 * π ∨ loopTurning z N = -(2 * π) := by
  have hN := hs.three
  obtain ⟨s, hsN, hsmin⟩ : ∃ s < N, ∀ l < N, (z s).im < (z l).im ∨
      ((z s).im = (z l).im ∧ (z s).re ≤ (z l).re) := by
    obtain ⟨a, ha, hamin⟩ := (Finset.range N).exists_min_image (fun l => (z l).im)
      ⟨0, Finset.mem_range.2 (by omega)⟩
    obtain ⟨s, hs1, hsmin⟩ :=
      ((Finset.range N).filter (fun l => (z l).im = (z a).im)).exists_min_image
        (fun l => (z l).re) ⟨a, Finset.mem_filter.2 ⟨ha, rfl⟩⟩
    rw [Finset.mem_filter, Finset.mem_range] at hs1
    refine ⟨s, hs1.1, fun l hl => ?_⟩
    have h1 : (z a).im ≤ (z l).im := hamin l (Finset.mem_range.2 hl)
    rcases h1.lt_or_eq with h | h
    · left
      rw [hs1.2]
      exact h
    · right
      exact ⟨hs1.2.trans h, hsmin l (Finset.mem_filter.2 ⟨Finset.mem_range.2 hl, h.symm⟩)⟩
  have hlow : ∀ l < N, ((fun k => z (k + s)) 0).im < ((fun k => z (k + s)) l).im ∨
      (((fun k => z (k + s)) 0).im = ((fun k => z (k + s)) l).im ∧
        ((fun k => z (k + s)) 0).re ≤ ((fun k => z (k + s)) l).re) := by
    intro l hl
    have e0 : (fun k => z (k + s)) 0 = z s := by simp
    have el : (fun k => z (k + s)) l = z ((l + s) % N) := IsSimpleLoop.eq_mod hs _
    rw [e0, el]
    exact hsmin _ (Nat.mod_lt _ (by omega))
  rw [← loopTurning_shift hs.periodic s]
  exact umlauf_of_lowest (hs.shift s) hlow

end HexWind

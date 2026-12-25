module

public import HexWind.Honeycomb
public import HexWind.WindingAux

/-!
# Windings of self-avoiding walks in the honeycomb

The walks start at the midpoint `a` of a vertical edge from row `-1` to row `0` and stay in rows
`≥ 0`. The turning of a walk that leaves through the top of a strip is `0`, through the bottom
`±π`; a walk that returns next to one of its earlier vertices turns by `±4π/3` more than its
prefix (the input to the pair cancellation of Duminil-Copin and Smirnov).
-/

@[expose] public section

open Complex Real SelfAvoidingWalk

namespace HexWind

/-- Extending a walk by one vertex adds the turn at that vertex. -/
theorem turning_midPath_succ (v : ℕ → ℤ × ℤ) (m : ℕ) (e : ℤ × ℤ) :
    turning (midPath v (m + 1) e) (m + 2) =
      turning (midPath v m (v (m + 1))) (m + 1) +
        arg ((hexPos e - hexPos (v (m + 1))) / (hexPos (v (m + 1)) - hexPos (v m))) := by
  have hag : ∀ l ≤ m, midPath v (m + 1) e l = midPath v m (v (m + 1)) l := by
    intro l hl
    by_cases h0 : l = 0
    · rw [h0, midPath_zero, midPath_zero]
    · rw [midPath_of_le _ h0 (by omega), midPath_of_le _ h0 hl]
  unfold turning
  rw [show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega, Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [hag k (by omega), hag (k + 1) (by omega)]
    by_cases hk2 : k + 2 ≤ m
    · rw [hag (k + 2) hk2]
    · rw [show k + 2 = m + 1 by omega, show k + 1 = m by omega,
        midPath_of_le e (by omega : m + 1 ≠ 0) le_rfl,
        midPath_of_lt (v (m + 1)) (by omega : m < m + 1),
        midPath_of_le (v (m + 1)) (by omega : m ≠ 0) le_rfl,
        show midpoint ℝ (hexPos (v m)) (hexPos (v (m + 1))) - hexPos (v m) =
          (hexPos (v (m + 1)) - hexPos (v m)) / 2 by rw [midpoint_eq_half]; ring,
        arg_div_two_div]
  · rw [midPath_of_lt e (by omega : m + 1 < m + 2),
      midPath_of_le e (by omega : m + 1 ≠ 0) le_rfl,
      show midpoint ℝ (hexPos (v (m + 1))) (hexPos e) - hexPos (v (m + 1)) =
        (hexPos e - hexPos (v (m + 1))) / 2 by rw [midpoint_eq_half]; ring]
    by_cases hm : m = 0
    · have h0 : midPath v (m + 1) e m = midpoint ℝ (hexPos (v m)) (hexPos (v (m + 1))) := by
        rw [hm]; exact midPath_zero v (0 + 1) e
      rw [h0, show hexPos (v (m + 1)) - midpoint ℝ (hexPos (v m)) (hexPos (v (m + 1))) =
        (hexPos (v (m + 1)) - hexPos (v m)) / 2 by rw [midpoint_eq_half]; ring,
        arg_div_two_div_two]
    · rw [midPath_of_le e hm (by omega), arg_div_two_div]

/-- A cycle of the honeycomb turns once around, one way or the other. -/
theorem loopTurning_hex {w : ℕ → ℤ × ℤ} {n : ℕ} (hn : 3 ≤ n)
    (hadj : ∀ k < n, hexagonalLattice.Adj (w k) (w ((k + 1) % n)))
    (hinj : Set.InjOn w (Set.Iio n)) :
    loopTurning (fun k => hexPos (w (k % n))) n = 2 * π ∨
      loopTurning (fun k => hexPos (w (k % n))) n = -(2 * π) :=
  loopTurning_eq_two_pi_or (loop_isSimpleLoop hn hadj hinj)

/-- A walk in the strip of rows `0, …, T` that leaves through the top has turning `0`. -/
theorem turning_exit_top {v : ℕ → ℤ × ℤ} {m : ℕ} {T : ℤ} {e : ℤ × ℤ} (hm : 1 ≤ m)
    (hadj : ∀ k < m, hexagonalLattice.Adj (v k) (v (k + 1))) (hinj : Set.InjOn v (Set.Icc 0 m))
    (h0 : (v 0).2 = -1) (hrows : ∀ k, 1 ≤ k → k ≤ m → 0 ≤ (v k).2 ∧ (v k).2 ≤ T)
    (he : hexagonalLattice.Adj (v m) e) (heT : e.2 = T + 1) :
    turning (midPath v m e) (m + 1) = 0 := by
  have hv1 := hrows 1 le_rfl hm
  have hadj0 : hexagonalLattice.Adj (v 0) (v 1) := hadj 0 (by omega)
  obtain ⟨-, hP1, hP0⟩ := up_edge hadj0 (by omega)
  have hP0' : (hexPos (v 0)).im = -3 / 2 := by rw [hP0, h0]; norm_num
  have hvm := hrows m hm le_rfl
  obtain ⟨he2, hPe, hPm⟩ := up_edge he (by omega)
  have hTr : ((v m).2 : ℝ) = T := by exact_mod_cast (show (v m).2 = T by omega)
  have hT0 : (0 : ℝ) ≤ T := by exact_mod_cast (le_trans hv1.1 hv1.2)
  have hback : e ≠ v (m - 1) := by
    intro h
    rcases Nat.eq_zero_or_pos (m - 1) with h1 | h1
    · rw [h1] at h; rw [h] at heT; omega
    · have := (hrows (m - 1) h1 (by omega)).2; rw [← h] at this; omega
  have hs := midPath_isSimplePath hm hadj hinj he hback
  have hz0 : midPath v m e 0 = hexPos (v 0) + I / 2 := by
    rw [midPath_zero, hP1, midpoint_eq_half]; ring
  have hzl : ∀ l, 1 ≤ l → l ≤ m → midPath v m e l = hexPos (v l) :=
    fun l h1 h2 => midPath_of_le e (by omega) h2
  have hzN : midPath v m e (m + 1) = hexPos (v m) + I / 2 := by
    rw [midPath_of_lt e (by omega : m < m + 1), hPe, midpoint_eq_half]; ring
  have hstart : ∀ l, 1 ≤ l → l < m + 1 →
      InHalfPlane I (midPath v m e l - midPath v m e 0) := by
    intro l h1 h2
    rw [hzl l h1 (by omega), hz0, inHalfPlane_I_iff]
    have := hexPos_im_ge_of_row (hrows l h1 (by omega)).1
    simp
    linarith
  have hend : ∀ k, 1 ≤ k → k < m + 1 →
      InHalfPlane I (midPath v m e (m + 1) - midPath v m e k) := by
    intro k h1 h2
    rw [hzl k h1 (by omega), hzN, inHalfPlane_I_iff]
    have h3 := hexPos_im_le (v k)
    have h4 : ((v k).2 : ℝ) ≤ T := by exact_mod_cast (hrows k h1 (by omega)).2
    simp
    linarith
  have hN : 0 ≤ ((midPath v m e (m + 1) - midPath v m e 0) / I).re := by
    rw [div_I_re, hzN, hz0]
    simp
    linarith
  have ha1 : arg ((hexPos (v m) + I / 2 - hexPos (v m)) / I) = 0 :=
    arg_div_I_eq_zero (r := 1 / 2) (by norm_num) (by push_cast; ring)
  have ha2 : arg ((hexPos (v 0) + I - (hexPos (v 0) + I / 2)) / I) = 0 :=
    arg_div_I_eq_zero (r := 1 / 2) (by norm_num) (by push_cast; ring)
  rw [turning_eq_of_extremal hs (by omega) hstart hend hN hN, show m + 1 - 1 = m by omega, hzN,
    hzl m hm le_rfl, hzl 1 le_rfl hm, hz0, hP1, ha1, ha2]
  ring

/-- A walk in rows `≥ 0` that leaves through the bottom has turning `-π` if it ends to the right
of its start and `π` if it ends to the left. -/
theorem turning_exit_bottom {v : ℕ → ℤ × ℤ} {m : ℕ} {e : ℤ × ℤ} (hm : 1 ≤ m)
    (hadj : ∀ k < m, hexagonalLattice.Adj (v k) (v (k + 1))) (hinj : Set.InjOn v (Set.Icc 0 m))
    (h0 : (v 0).2 = -1) (hrows : ∀ k, 1 ≤ k → k ≤ m → 0 ≤ (v k).2)
    (he : hexagonalLattice.Adj (v m) e) (he0 : e.2 = -1) (hne : e ≠ v 0) :
    turning (midPath v m e) (m + 1) = if (v 0).1 < e.1 then -π else π := by
  have hv1 := hrows 1 le_rfl hm
  have hadj0 : hexagonalLattice.Adj (v 0) (v 1) := hadj 0 (by omega)
  obtain ⟨-, hP1, hP0⟩ := up_edge hadj0 (by omega)
  have hP0' : (hexPos (v 0)).im = -3 / 2 := by rw [hP0, h0]; norm_num
  have hvm := hrows m hm le_rfl
  obtain ⟨-, hPm, hPe⟩ := up_edge he.symm (by omega)
  have hPe' : (hexPos e).im = -3 / 2 := by rw [hPe, he0]; norm_num
  have hback : e ≠ v (m - 1) := by
    intro h
    rcases Nat.eq_zero_or_pos (m - 1) with h1 | h1
    · rw [h1] at h; exact hne h
    · have := hrows (m - 1) h1 (by omega); rw [← h, he0] at this; omega
  have hs := midPath_isSimplePath hm hadj hinj he hback
  have hz0 : midPath v m e 0 = hexPos (v 0) + I / 2 := by
    rw [midPath_zero, hP1, midpoint_eq_half]; ring
  have hzl : ∀ l, 1 ≤ l → l ≤ m → midPath v m e l = hexPos (v l) :=
    fun l h1 h2 => midPath_of_le e (by omega) h2
  have hzN : midPath v m e (m + 1) = hexPos e + I / 2 := by
    rw [midPath_of_lt e (by omega : m < m + 1), hPm, midpoint_eq_half]; ring
  have hstart : ∀ l, 1 ≤ l → l < m + 1 →
      InHalfPlane I (midPath v m e l - midPath v m e 0) := by
    intro l h1 h2
    rw [hzl l h1 (by omega), hz0, inHalfPlane_I_iff]
    have := hexPos_im_ge_of_row (hrows l h1 (by omega))
    simp
    linarith
  have hend : ∀ k, 1 ≤ k → k < m + 1 →
      InHalfPlane (-I) (midPath v m e (m + 1) - midPath v m e k) := by
    intro k h1 h2
    rw [hzl k h1 (by omega), hzN, inHalfPlane_neg_I_iff]
    have := hexPos_im_ge_of_row (hrows k h1 (by omega))
    simp
    linarith
  have hδ : midPath v m e (m + 1) - midPath v m e 0 =
      ((Real.sqrt 3 / 2 * ((e.1 : ℝ) - (v 0).1) : ℝ) : ℂ) := by
    rw [hzN, hz0]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, hexPos_re, Complex.ofReal_re]
      simp
      ring
    · simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im]
      simp
      linarith
  have hN0 : 0 ≤ ((midPath v m e (m + 1) - midPath v m e 0) / I).re := by
    rw [div_I_re, hδ]; simp
  have hN1 : 0 ≤ ((midPath v m e (m + 1) - midPath v m e 0) / -I).re := by
    rw [div_neg_I_re, hδ]; simp
  have hx : e.1 ≠ (v 0).1 := by
    intro h; apply hne; exact Prod.ext h (by rw [he0, h0])
  have h3 : 0 < Real.sqrt 3 / 2 := by positivity
  have hδ0 : Real.sqrt 3 / 2 * ((e.1 : ℝ) - (v 0).1) ≠ 0 :=
    mul_ne_zero h3.ne' (sub_ne_zero.mpr (by exact_mod_cast hx))
  have ha1 : arg ((hexPos e + I / 2 - (hexPos e + I)) / -I) = 0 :=
    arg_div_neg_I_eq_zero (r := 1 / 2) (by norm_num) (by push_cast; ring)
  have ha2 : arg ((hexPos (v 0) + I - (hexPos (v 0) + I / 2)) / I) = 0 :=
    arg_div_I_eq_zero (r := 1 / 2) (by norm_num) (by push_cast; ring)
  rw [turning_eq_of_extremal hs (by omega) hstart hend hN0 hN1, hδ, arg_ofReal_div_I_sub hδ0,
    show m + 1 - 1 = m by omega, hzN, hzl m hm le_rfl, hzl 1 le_rfl hm, hz0, hP1, hPm, ha1, ha2,
    sub_self, zero_add]
  have hiff : 0 < Real.sqrt 3 / 2 * ((e.1 : ℝ) - (v 0).1) ↔ (v 0).1 < e.1 := by
    rw [mul_pos_iff_of_pos_left h3, sub_pos]; exact Int.cast_lt
  by_cases hc : (v 0).1 < e.1
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]

/-- The return lemma. A walk in rows `≥ 0` reaches `v j` through the midpoint `p` of the edge from
`v (j - 1)`, goes on and comes back to a neighbour `v m` of `v j`. Ending at the midpoint of the
edge from `v m` to `v j` instead of at `p` adds four times the turn from the edge `v (j - 1) v j` to
the edge `v j v m`, that is `±4π/3`. -/
theorem turning_return {v : ℕ → ℤ × ℤ} {m j : ℕ} (hj : 1 ≤ j) (hjm : j + 2 ≤ m)
    (hadj : ∀ k < m, hexagonalLattice.Adj (v k) (v (k + 1))) (hinj : Set.InjOn v (Set.Icc 0 m))
    (h0 : (v 0).2 = -1) (hrows : ∀ k, 1 ≤ k → k ≤ m → 0 ≤ (v k).2)
    (hclose : hexagonalLattice.Adj (v m) (v j)) :
    turning (midPath v m (v j)) (m + 1) - turning (midPath v (j - 1) (v j)) j =
      4 * arg ((hexPos (v m) - hexPos (v j)) / (hexPos (v j) - hexPos (v (j - 1)))) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, m = i + t + 3 := ⟨m - (i + 3), by omega⟩
  rw [Nat.add_sub_cancel]
  have hv : ∀ a b, a ≤ i + t + 3 → b ≤ i + t + 3 → v a = v b → a = b := fun a b ha hb h =>
    hinj (Set.mem_Icc.mpr ⟨Nat.zero_le a, ha⟩) (Set.mem_Icc.mpr ⟨Nat.zero_le b, hb⟩) h
  have hne : ∀ a b, a ≤ i + t + 3 → b ≤ i + t + 3 → a ≠ b → v a ≠ v b :=
    fun a b ha hb hab h => hab (hv a b ha hb h)
  -- The difference of the two turnings: the angles at `v (i + 1), …, v m`.
  have hstep : ∀ s, turning (midPath v (i + s) (v (i + s + 1))) (i + s + 1) =
      turning (midPath v i (v (i + 1))) (i + 1) + ∑ l ∈ Finset.range s,
        arg ((hexPos (v (i + l + 2)) - hexPos (v (i + l + 1))) /
          (hexPos (v (i + l + 1)) - hexPos (v (i + l)))) := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Finset.sum_range_succ, ← add_assoc (turning (midPath v i (v (i + 1))) (i + 1)), ← ih]
      exact turning_midPath_succ v (i + s) (v (i + s + 2))
  have h1 : turning (midPath v (i + t + 3) (v (i + 1))) (i + t + 3 + 1) =
      turning (midPath v (i + t + 2) (v (i + t + 3))) (i + t + 3) +
        arg ((hexPos (v (i + 1)) - hexPos (v (i + t + 3))) /
          (hexPos (v (i + t + 3)) - hexPos (v (i + t + 2)))) :=
    turning_midPath_succ v (i + t + 2) (v (i + 1))
  have h2 : turning (midPath v (i + t + 2) (v (i + t + 3))) (i + t + 3) =
      turning (midPath v i (v (i + 1))) (i + 1) + ∑ l ∈ Finset.range (t + 2),
        arg ((hexPos (v (i + l + 2)) - hexPos (v (i + l + 1))) /
          (hexPos (v (i + l + 1)) - hexPos (v (i + l)))) := hstep (t + 2)
  rw [Finset.sum_range_succ'] at h2
  simp only [add_zero] at h2
  -- The cycle `v (i + 1), …, v m`.
  have hadjL : ∀ k < t + 3,
      hexagonalLattice.Adj (v (i + 1 + k)) (v (i + 1 + (k + 1) % (t + 3))) := by
    intro k hk
    rcases Nat.lt_or_ge k (t + 2) with h | h
    · rw [Nat.mod_eq_of_lt (by omega : k + 1 < t + 3)]
      exact hadj (i + 1 + k) (by omega)
    · obtain rfl : k = t + 2 := by omega
      rw [show t + 2 + 1 = t + 3 by ring, Nat.mod_self, add_zero,
        show i + 1 + (t + 2) = i + t + 3 by ring]
      exact hclose
  have hinjL : Set.InjOn (fun k => v (i + 1 + k)) (Set.Iio (t + 3)) := by
    intro a ha b hb h
    have ha' := Set.mem_Iio.mp ha
    have hb' := Set.mem_Iio.mp hb
    have := hv (i + 1 + a) (i + 1 + b) (by omega) (by omega) h
    omega
  have hloop : IsSimpleLoop (fun k => hexPos (v (i + 1 + k % (t + 3)))) (t + 3) :=
    loop_isSimpleLoop (w := fun k => v (i + 1 + k)) (by omega) hadjL hinjL
  set L : ℕ → ℂ := fun k => hexPos (v (i + 1 + k % (t + 3))) with hL
  have hLk : ∀ k < t + 3, L k = hexPos (v (i + 1 + k)) := by
    intro k hk; rw [hL]; dsimp only; rw [Nat.mod_eq_of_lt hk]
  have hL0 : L 0 = hexPos (v (i + 1)) := hLk 0 (by omega)
  have hL1 : L 1 = hexPos (v (i + 2)) := hLk 1 (by omega)
  have hLn : L (t + 3) = hexPos (v (i + 1)) := by
    rw [hL]; dsimp only; rw [Nat.mod_self, add_zero]
  have hL4 : L (t + 4) = hexPos (v (i + 2)) := by
    rw [hL]; dsimp only
    rw [show t + 4 = 1 + (t + 3) by ring, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : 1 < t + 3)]
  have hLper : L (t + 3) = L 0 := by rw [hLn, hL0]
  have hLT : loopTurning L (t + 3) =
      ∑ l ∈ Finset.range (t + 1),
        arg ((hexPos (v (i + (l + 1) + 2)) - hexPos (v (i + (l + 1) + 1))) /
          (hexPos (v (i + (l + 1) + 1)) - hexPos (v (i + (l + 1))))) +
      arg ((hexPos (v (i + 1)) - hexPos (v (i + t + 3))) /
        (hexPos (v (i + t + 3)) - hexPos (v (i + t + 2)))) +
      arg ((hexPos (v (i + 2)) - hexPos (v (i + 1))) /
        (hexPos (v (i + 1)) - hexPos (v (i + t + 3)))) := by
    unfold loopTurning
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    congr 1
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [hLk (k + 2) (by omega), hLk (k + 1) (by omega), hLk k (by omega),
        show i + 1 + (k + 2) = i + (k + 1) + 2 by ring,
        show i + 1 + (k + 1) = i + (k + 1) + 1 by ring, show i + 1 + k = i + (k + 1) by ring]
    · show arg ((L (t + 3) - L (t + 2)) / (L (t + 2) - L (t + 1))) = _
      rw [hLn, hLk (t + 2) (by omega), hLk (t + 1) (by omega),
        show i + 1 + (t + 2) = i + t + 3 by ring, show i + 1 + (t + 1) = i + t + 2 by ring]
    · show arg ((L (t + 4) - L (t + 3)) / (L (t + 3) - L (t + 2))) = _
      rw [hL4, hLn, hLk (t + 2) (by omega), show i + 1 + (t + 2) = i + t + 3 by ring]
  -- Hopf's formula for the cycle, from the vertex `v (i + 1)`.
  have hH := loopTurning_eq_hopf hloop
  rw [show t + 3 - 2 = t + 1 by omega, show t + 3 - 1 = t + 2 by omega, hL0, hL1,
    hLk (t + 2) (by omega), show i + 1 + (t + 2) = i + t + 3 by ring] at hH
  have hΦV : ∑ l ∈ Finset.range (t + 1),
      arg ((L (l + 2) - hexPos (v (i + 1))) / (L (l + 1) - hexPos (v (i + 1)))) =
      ∑ k ∈ Finset.range (t + 1), arg ((hexPos (v (i + 2 + (k + 1))) - hexPos (v (i + 1))) /
        (hexPos (v (i + 2 + k)) - hexPos (v (i + 1)))) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [hLk (k + 2) (by omega), hLk (k + 1) (by omega),
      show i + 1 + (k + 2) = i + 2 + (k + 1) by ring, show i + 1 + (k + 1) = i + 2 + k by ring]
  rw [hΦV] at hH
  -- Moving the centre from `v (i + 1)` to the midpoint `p` of the edge to `v i`.
  have hdisjS : ∀ k < t + 1,
      Disjoint (segment ℝ (hexPos (v (i + 1))) (midpoint ℝ (hexPos (v i)) (hexPos (v (i + 1)))))
        (segment ℝ (hexPos (v (i + 2 + k))) (hexPos (v (i + 2 + (k + 1))))) := by
    intro k hk
    have hsub : segment ℝ (hexPos (v (i + 1))) (midpoint ℝ (hexPos (v i)) (hexPos (v (i + 1))))
        ⊆ segment ℝ (hexPos (v i)) (hexPos (v (i + 1))) :=
      (convex_segment _ _).segment_subset (right_mem_segment _ _ _) (midpoint_mem_segment _ _)
    exact (disjoint_segment_of_adj (hadj i (by omega)) (hadj (i + 2 + k) (by omega))
      (hne _ _ (by omega) (by omega) (by omega)) (hne _ _ (by omega) (by omega) (by omega))
      (hne _ _ (by omega) (by omega) (by omega))
      (hne _ _ (by omega) (by omega) (by omega))).mono_left hsub
  have hS := sum_arg_sub_center (fun k => hexPos (v (i + 2 + k))) (t + 1) hdisjS
  beta_reduce at hS
  rw [show i + 2 + (t + 1) = i + t + 3 by ring, add_zero] at hS
  -- The cycle does not wind around the start `a` of the walk, nor around `p`.
  have hv1 := hrows 1 le_rfl (by omega)
  have hadj0 : hexagonalLattice.Adj (v 0) (v 1) := hadj 0 (by omega)
  obtain ⟨-, hP1, hP0⟩ := up_edge hadj0 (by omega)
  have hP0' : (hexPos (v 0)).im = -3 / 2 := by rw [hP0, h0]; norm_num
  have ha : midPath v i (v (i + 1)) 0 = hexPos (v 0) + I / 2 := by
    rw [midPath_zero, hP1, midpoint_eq_half]; ring
  have hWa : windSum L (t + 3) (midPath v i (v (i + 1)) 0) = 0 := by
    apply windSum_eq_zero hLper (h := I)
    intro k hk
    rw [ha, inHalfPlane_I_iff, hL]
    dsimp only
    have hlt := Nat.mod_lt k (show t + 3 > 0 by omega)
    have := hexPos_im_ge_of_row (hrows (i + 1 + k % (t + 3)) (by omega) (by omega))
    simp
    linarith
  have hdisjP : ∀ r < i + 1, ∀ k < t + 3,
      Disjoint (segment ℝ (midPath v i (v (i + 1)) r) (midPath v i (v (i + 1)) (r + 1)))
        (segment ℝ (L k) (L (k + 1))) := by
    intro r hr k hk
    obtain ⟨b, hb, hLb, hadjk⟩ : ∃ b, b < t + 3 ∧ L (k + 1) = hexPos (v (i + 1 + b)) ∧
        hexagonalLattice.Adj (v (i + 1 + k)) (v (i + 1 + b)) :=
      ⟨(k + 1) % (t + 3), Nat.mod_lt _ (by omega), by rw [hL], hadjL k hk⟩
    rw [hLk k hk, hLb]
    rcases Nat.lt_or_ge r i with hri | hri
    · have hq1 : midPath v i (v (i + 1)) (r + 1) = hexPos (v (r + 1)) :=
        midPath_of_le _ (by omega) (by omega)
      have hq0 : midPath v i (v (i + 1)) r ∈ segment ℝ (hexPos (v r)) (hexPos (v (r + 1))) := by
        rcases Nat.eq_zero_or_pos r with h | h
        · rw [h, midPath_zero]; exact midpoint_mem_segment _ _
        · rw [midPath_of_le _ (by omega) (by omega)]; exact left_mem_segment _ _ _
      rw [hq1]
      have hsub := (convex_segment (hexPos (v r)) (hexPos (v (r + 1)))).segment_subset hq0
        (right_mem_segment _ _ _)
      exact (disjoint_segment_of_adj (hadj r (by omega)) hadjk
        (hne _ _ (by omega) (by omega) (by omega)) (hne _ _ (by omega) (by omega) (by omega))
        (hne _ _ (by omega) (by omega) (by omega))
        (hne _ _ (by omega) (by omega) (by omega))).mono_left hsub
    · rw [show r = i by omega]
      have hq1 : midPath v i (v (i + 1)) (i + 1) =
          midpoint ℝ (hexPos (v i)) (hexPos (v (i + 1))) :=
        midPath_of_lt _ (by omega : i < i + 1)
      have hq0 : midPath v i (v (i + 1)) i ∈
          segment ℝ (hexPos (v i)) (midpoint ℝ (hexPos (v i)) (hexPos (v (i + 1)))) := by
        rcases Nat.eq_zero_or_pos i with h | h
        · rw [h, midPath_zero]; exact right_mem_segment _ _ _
        · rw [midPath_of_le _ (by omega) le_rfl]; exact left_mem_segment _ _ _
      rw [hq1]
      have hsub := (convex_segment _ _).segment_subset hq0 (right_mem_segment _ _ _)
      exact (disjoint_half_segment (hadj i (by omega)) hadjk
        (hne _ _ (by omega) (by omega) (by omega))
        (hne _ _ (by omega) (by omega) (by omega))).mono_left hsub
  have hWp := windSum_path hLper (midPath v i (v (i + 1))) (i + 1) hdisjP
  rw [midPath_of_lt (v (i + 1)) (by omega : i < i + 1), hWa] at hWp
  set p : ℂ := midpoint ℝ (hexPos (v i)) (hexPos (v (i + 1))) with hp
  have hWsplit : windSum L (t + 3) p =
      ∑ k ∈ Finset.range (t + 1),
        arg ((hexPos (v (i + 2 + (k + 1))) - p) / (hexPos (v (i + 2 + k)) - p)) +
      arg ((hexPos (v (i + 2)) - p) / (hexPos (v (i + 1)) - p)) +
      arg ((hexPos (v (i + 1)) - p) / (hexPos (v (i + t + 3)) - p)) := by
    unfold windSum
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have e1 : ∑ k ∈ Finset.range (t + 1), arg ((L (k + 1 + 1) - p) / (L (k + 1) - p)) =
        ∑ k ∈ Finset.range (t + 1),
          arg ((hexPos (v (i + 2 + (k + 1))) - p) / (hexPos (v (i + 2 + k)) - p)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [hLk (k + 1 + 1) (by omega), hLk (k + 1) (by omega),
        show i + 1 + (k + 1 + 1) = i + 2 + (k + 1) by ring,
        show i + 1 + (k + 1) = i + 2 + k by ring]
    have e2 : arg ((L (0 + 1) - p) / (L 0 - p)) =
        arg ((hexPos (v (i + 2)) - p) / (hexPos (v (i + 1)) - p)) := by
      rw [zero_add, hL1, hL0]
    have e3 : arg ((L (t + 2 + 1) - p) / (L (t + 2) - p)) =
        arg ((hexPos (v (i + 1)) - p) / (hexPos (v (i + t + 3)) - p)) := by
      rw [show t + 2 + 1 = t + 3 by ring, hLn, hLk (t + 2) (by omega),
        show i + 1 + (t + 2) = i + t + 3 by ring]
    rw [e1, e2, e3]
  -- The local computation at `v (i + 1)`.
  have hadj1 : hexagonalLattice.Adj (v (i + 1)) (v i) := (hadj i (by omega)).symm
  have hadj2 : hexagonalLattice.Adj (v (i + 1)) (v (i + 2)) := hadj (i + 1) (by omega)
  have hadj3 : hexagonalLattice.Adj (v (i + 1)) (v (i + t + 3)) := hclose.symm
  have key := local_return (norm_hexPos_sub_of_adj hadj1) (norm_hexPos_sub_of_adj hadj2)
    (norm_hexPos_sub_of_adj hadj3)
    (hexPos_add_add_of_adj hadj1 hadj2 hadj3 (hne _ _ (by omega) (by omega) (by omega))
      (hne _ _ (by omega) (by omega) (by omega)) (hne _ _ (by omega) (by omega) (by omega)))
    (arg_turn_of_adj (hadj i (by omega)) hadj2 (hne _ _ (by omega) (by omega) (by omega)))
    (arg_turn_of_adj (hadj i (by omega)) hadj3 (hne _ _ (by omega) (by omega) (by omega)))
    (arg_turn_of_adj hclose hadj2 (hne _ _ (by omega) (by omega) (by omega)))
    (loopTurning_eq_two_pi_or hloop) hH (by linarith)
  linarith

end HexWind

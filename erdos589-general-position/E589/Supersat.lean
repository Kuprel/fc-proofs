/-
Copyright 2026 Brett Kuprel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import E589.Defs

/-!
# Supersaturation

A set of `N ≥ 12 * m ^ 2` points of the grid contains at least `N ^ 4 / (4000 * m ^ 6)` ordered
triples of different points on a line.

For every direction `v` with positive coordinates of size at most `A = N / (12 * m ^ 2)`, the grid
is covered by at most `3 * A * m ^ 2` lines of direction `v`, and by convexity the points of `X`
on these lines form many triples. The triples of different primitive directions are different, and
there are at least `A ^ 3 / 4` such directions.
-/

@[expose] public section

open Finset

namespace Erdos589

section Coprime

private lemma sum_inv_sq_le (A : ℕ) :
    ∑ j ∈ Icc 2 (A + 2), (1 : ℝ) / (j : ℝ) ^ 2 ≤ 3 / 4 - 1 / ((A : ℝ) + 2) := by
  induction A with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, Finset.sum_Icc_succ_top (by omega)]
    have h : (1 : ℝ) / (((n + 2 + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      nlinarith
    push_cast at h ⊢
    have e : (n : ℝ) + 1 + 2 = n + 3 := by ring
    rw [e]
    linarith

/-- The pairs of coprime numbers in `{1, ..., A}`. -/
private def coprimePairs (A : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 A ×ˢ Icc 1 A).filter fun p => p.1.Coprime p.2

/-- At least a quarter of the pairs of numbers in `{1, ..., A}` are coprime. -/
private lemma card_coprimePairs (A : ℕ) : (A : ℝ) ^ 2 ≤ 4 * #(coprimePairs A) := by
  have hsub : (Icc 1 A ×ˢ Icc 1 A).filter (fun p => ¬ p.1.Coprime p.2) ⊆
      (Icc 2 A).biUnion fun j =>
        ((Icc 1 (A / j)) ×ˢ (Icc 1 (A / j))).image fun p => (j * p.1, j * p.2) := by
    rintro ⟨a, b⟩ hp
    simp only [mem_filter, mem_product, mem_Icc] at hp
    obtain ⟨⟨⟨ha, haA⟩, hb, hbA⟩, hg⟩ := hp
    have hg0 : 0 < a.gcd b := Nat.gcd_pos_of_pos_left _ ha
    have hg2 : 2 ≤ a.gcd b := by
      have : a.gcd b ≠ 1 := hg
      omega
    have hda := Nat.gcd_dvd_left a b
    have hdb := Nat.gcd_dvd_right a b
    simp only [mem_biUnion, mem_image, mem_product, mem_Icc, Prod.exists, Prod.mk.injEq]
    refine ⟨a.gcd b, ⟨hg2, (Nat.le_of_dvd ha hda).trans haA⟩, a / a.gcd b, b / a.gcd b,
      ⟨⟨Nat.div_pos (Nat.le_of_dvd ha hda) hg0, Nat.div_le_div_right haA⟩,
        Nat.div_pos (Nat.le_of_dvd hb hdb) hg0, Nat.div_le_div_right hbA⟩,
      Nat.mul_div_cancel' hda, Nat.mul_div_cancel' hdb⟩
  have hle : (#((Icc 1 A ×ˢ Icc 1 A).filter (fun p => ¬ p.1.Coprime p.2)) : ℝ) ≤
      ∑ j ∈ Icc 2 A, (A : ℝ) ^ 2 * (1 / (j : ℝ) ^ 2) := by
    refine (Nat.cast_le.2 ((card_le_card hsub).trans card_biUnion_le)).trans ?_
    rw [Nat.cast_sum]
    refine sum_le_sum fun j _ => ?_
    refine (Nat.cast_le.2 card_image_le).trans ?_
    rw [card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul]
    have h : ((A / j : ℕ) : ℝ) ≤ (A : ℝ) / j := Nat.cast_div_le
    calc ((A / j : ℕ) : ℝ) * ((A / j : ℕ) : ℝ) ≤ ((A : ℝ) / j) * ((A : ℝ) / j) :=
          mul_le_mul h h (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hsum : ∑ j ∈ Icc 2 A, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 3 / 4 := by
    rcases Nat.lt_or_ge A 2 with h | h
    · rw [Icc_eq_empty (by omega)]
      norm_num
    · obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le' h
      have h1 := sum_inv_sq_le B
      have h2 : (0 : ℝ) ≤ 1 / ((B : ℝ) + 2) := by positivity
      linarith
  rw [← mul_sum] at hle
  have htot := card_filter_add_card_filter_not (s := Icc 1 A ×ˢ Icc 1 A)
    (fun p : ℕ × ℕ => p.1.Coprime p.2)
  rw [card_product, Nat.card_Icc, Nat.add_sub_cancel] at htot
  have htot' : (#(coprimePairs A) : ℝ) +
      #((Icc 1 A ×ˢ Icc 1 A).filter (fun p => ¬ p.1.Coprime p.2)) = (A : ℝ) * A := by
    exact_mod_cast htot
  nlinarith [mul_le_mul_of_nonneg_left hsum (sq_nonneg (A : ℝ))]

end Coprime

section Convex

/-- `N` points on at most `L ≤ N / 4` lines form many triples: the convexity estimate. -/
private lemma cube_le_sum {ι : Type*} (T : Finset ι) (n : ι → ℕ) {N L : ℝ} (hL : 0 < L)
    (hT : (#T : ℝ) ≤ L) (hN : 4 * L ≤ N) (hs : ∑ t ∈ T, (n t : ℝ) = N) :
    N ^ 3 ≤ 4 * L ^ 2 * ∑ t ∈ T, ((n t : ℝ) ^ 3 - 3 * (n t : ℝ) ^ 2) := by
  have h1 : ∑ t ∈ T, ((3 * N ^ 2 * L - 6 * N * L ^ 2) * (n t : ℝ) - (2 * N ^ 3 - 3 * N ^ 2 * L)) ≤
      ∑ t ∈ T, L ^ 3 * ((n t : ℝ) ^ 3 - 3 * (n t : ℝ) ^ 2) := by
    refine sum_le_sum fun t _ => ?_
    have h0 : 0 ≤ L * (n t : ℝ) + 2 * N - 3 * L := by
      have : 0 ≤ L * (n t : ℝ) := by positivity
      linarith
    have := mul_nonneg (sq_nonneg (L * (n t : ℝ) - N)) h0
    linarith [this, show (L * (n t : ℝ) - N) ^ 2 * (L * (n t : ℝ) + 2 * N - 3 * L) =
      L ^ 3 * ((n t : ℝ) ^ 3 - 3 * (n t : ℝ) ^ 2) -
        ((3 * N ^ 2 * L - 6 * N * L ^ 2) * (n t : ℝ) - (2 * N ^ 3 - 3 * N ^ 2 * L)) by ring]
  rw [sum_sub_distrib, ← mul_sum, hs, sum_const, nsmul_eq_mul, ← mul_sum] at h1
  set S := ∑ t ∈ T, ((n t : ℝ) ^ 3 - 3 * (n t : ℝ) ^ 2)
  have h2 : (#T : ℝ) * (2 * N ^ 3 - 3 * N ^ 2 * L) ≤ L * (2 * N ^ 3 - 3 * N ^ 2 * L) := by
    refine mul_le_mul_of_nonneg_right hT ?_
    have : 0 ≤ N ^ 2 * (2 * N - 3 * L) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have h3 : 0 ≤ N ^ 2 * L * (N - 4 * L) :=
    mul_nonneg (by positivity) (by linarith)
  have h4 : L * N ^ 3 ≤ L * (4 * L ^ 2 * S) := by linarith
  exact le_of_mul_le_mul_left h4 hL

/-- A set of `n` elements has at least `n ^ 3 - 3 * n ^ 2` ordered triples of different elements. -/
private lemma card_distinct {V : Type*} [DecidableEq V] (F : Finset V) :
    (#F : ℝ) ^ 3 - 3 * (#F : ℝ) ^ 2 ≤
      #((F ×ˢ F ×ˢ F).filter fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2) := by
  have hsub : F ×ˢ F ×ˢ F ⊆
      ((F ×ˢ F ×ˢ F).filter fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2) ∪
      ((F ×ˢ F).image (fun p => (p.1, p.1, p.2)) ∪ ((F ×ˢ F).image (fun p => (p.1, p.2, p.1)) ∪
        (F ×ˢ F).image (fun p => (p.1, p.2, p.2)))) := by
    rintro ⟨a, b, c⟩ h
    simp only [mem_product] at h
    simp only [mem_union, mem_filter, mem_product, mem_image, Prod.exists, Prod.mk.injEq]
    by_cases hab : a = b
    · exact Or.inr (Or.inl ⟨a, c, ⟨h.1, h.2.2⟩, rfl, hab, rfl⟩)
    by_cases hac : a = c
    · exact Or.inr (Or.inr (Or.inl ⟨a, b, ⟨h.1, h.2.1⟩, rfl, rfl, hac⟩))
    by_cases hbc : b = c
    · exact Or.inr (Or.inr (Or.inr ⟨a, b, ⟨h.1, h.2.1⟩, rfl, rfl, hbc⟩))
    exact Or.inl ⟨h, hab, hac, hbc⟩
  have h := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add card_image_le
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)))) _))
  simp only [card_product] at h
  have h' : (#F : ℝ) * (#F * #F) ≤
      #((F ×ˢ F ×ˢ F).filter fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2) +
        (#F * #F + (#F * #F + #F * #F)) := by
    exact_mod_cast h
  linarith

end Convex

section Foot

/-- The number of steps `v` from `x` back to the first point with nonnegative coordinates. -/
private def steps (v x : Pt) : ℤ := min (x.1 / v.1) (min (x.2.1 / v.2.1) (x.2.2 / v.2.2))

/-- The first point with nonnegative coordinates on the line through `x` with direction `v`. -/
private def foot (v x : Pt) : Pt :=
  (x.1 - steps v x * v.1, x.2.1 - steps v x * v.2.1, x.2.2 - steps v x * v.2.2)

/-- The points of the grid with a coordinate less than `A`. -/
private def slabs (A m : ℕ) : Finset Pt :=
  (Ico 0 (A : ℤ) ×ˢ Ico 0 (m : ℤ) ×ˢ Ico 0 (m : ℤ)) ∪
    ((Ico 0 (m : ℤ) ×ˢ Ico 0 (A : ℤ) ×ˢ Ico 0 (m : ℤ)) ∪
      (Ico 0 (m : ℤ) ×ˢ Ico 0 (m : ℤ) ×ˢ Ico 0 (A : ℤ)))

private lemma card_slabs (A m : ℕ) : #(slabs A m) ≤ 3 * A * m ^ 2 := by
  refine (card_union_le _ _).trans ((Nat.add_le_add_left (card_union_le _ _) _).trans ?_)
  simp only [card_product, Int.card_Ico, sub_zero, Int.toNat_natCast]
  exact le_of_eq (by ring)

private lemma foot_mem {A m : ℕ} {v x : Pt} (h1 : 0 < v.1) (h2 : 0 < v.2.1) (h3 : 0 < v.2.2)
    (h1' : v.1 ≤ A) (h2' : v.2.1 ≤ A) (h3' : v.2.2 ≤ A) (hx : x ∈ grid m) :
    foot v x ∈ slabs A m := by
  obtain ⟨p, q, r⟩ := v
  obtain ⟨a, b, c⟩ := x
  simp only [grid, mem_product, mem_Ico] at hx h1 h2 h3 h1' h2' h3'
  obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, hc, hc'⟩ := hx
  have e1 : steps (p, q, r) (a, b, c) ≤ a / p := min_le_left _ _
  have e2 : steps (p, q, r) (a, b, c) ≤ b / q := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : steps (p, q, r) (a, b, c) ≤ c / r := (min_le_right _ _).trans (min_le_right _ _)
  have e0 : 0 ≤ steps (p, q, r) (a, b, c) :=
    le_min (Int.ediv_nonneg ha h1.le) (le_min (Int.ediv_nonneg hb h2.le)
      (Int.ediv_nonneg hc h3.le))
  have e4 : steps (p, q, r) (a, b, c) = a / p ∨ steps (p, q, r) (a, b, c) = b / q ∨
      steps (p, q, r) (a, b, c) = c / r := by
    rcases min_choice (a / p) (min (b / q) (c / r)) with h | h
    · exact Or.inl h
    · rcases min_choice (b / q) (c / r) with h' | h'
      · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr (h.trans h'))
  simp only [slabs, foot, mem_union, mem_product, mem_Ico]
  generalize steps (p, q, r) (a, b, c) = k at *
  rw [Int.le_ediv_iff_mul_le h1] at e1
  rw [Int.le_ediv_iff_mul_le h2] at e2
  rw [Int.le_ediv_iff_mul_le h3] at e3
  have f1 : 0 ≤ k * p := mul_nonneg e0 h1.le
  have f2 : 0 ≤ k * q := mul_nonneg e0 h2.le
  have f3 : 0 ≤ k * r := mul_nonneg e0 h3.le
  rcases e4 with h | h | h
  · have := Int.lt_ediv_add_one_mul_self a h1
    rw [← h, add_mul, one_mul] at this
    left
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · have := Int.lt_ediv_add_one_mul_self b h2
    rw [← h, add_mul, one_mul] at this
    right; left
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · have := Int.lt_ediv_add_one_mul_self c h3
    rw [← h, add_mul, one_mul] at this
    right; right
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

private lemma exists_of_foot_eq {v x y : Pt} (h : foot v x = foot v y) :
    ∃ k : ℤ, y.1 - x.1 = k * v.1 ∧ y.2.1 - x.2.1 = k * v.2.1 ∧ y.2.2 - x.2.2 = k * v.2.2 := by
  simp only [foot, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨steps v y - steps v x, by linarith, by linarith, by linarith⟩

end Foot

section Direction

/-- The ordered triples of different points of `X` on a line of direction `v`. -/
private def dirTriples (X : Finset Pt) (v : Pt) : Finset (Pt × Pt × Pt) :=
  (X ×ˢ X ×ˢ X).filter fun p => (foot v p.1 = foot v p.2.1 ∧ foot v p.1 = foot v p.2.2) ∧
    p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2

private lemma dirTriples_subset (X : Finset Pt) (v : Pt) :
    dirTriples X v ⊆ triples Line3 X := by
  rintro ⟨x, y, z⟩ h
  simp only [dirTriples, mem_filter] at h
  obtain ⟨hX, ⟨h1, h2⟩, hxy, hxz, hyz⟩ := h
  refine mem_filter.2 ⟨hX, hxy, hxz, hyz, ?_⟩
  obtain ⟨k, k1, k2, k3⟩ := exists_of_foot_eq h1
  obtain ⟨l, l1, l2, l3⟩ := exists_of_foot_eq h2
  simp only [Col, k1, k2, k3, l1, l2, l3]
  exact ⟨by ring, by ring, by ring⟩

/-- Every direction with coordinates in `{1, ..., A}` gives many triples. -/
private lemma card_dirTriples {A m : ℕ} (hm : 1 ≤ m) (hA : 1 ≤ A) {X : Finset Pt}
    (hX : X ⊆ grid m) (hN : 12 * A * m ^ 2 ≤ #X) {v : Pt} (h1 : 0 < v.1) (h2 : 0 < v.2.1)
    (h3 : 0 < v.2.2) (h1' : v.1 ≤ A) (h2' : v.2.1 ≤ A) (h3' : v.2.2 ≤ A) :
    (#X : ℝ) ^ 3 ≤ 36 * (A : ℝ) ^ 2 * (m : ℝ) ^ 4 * #(dirTriples X v) := by
  have hmap : ∀ x ∈ X, foot v x ∈ slabs A m := fun x hx =>
    foot_mem h1 h2 h3 h1' h2' h3' (hX hx)
  have hs : ∑ t ∈ slabs A m, (#(X.filter fun x => foot v x = t) : ℝ) = #X := by
    exact_mod_cast (card_eq_sum_card_fiberwise hmap).symm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hT : (#(slabs A m) : ℝ) ≤ 3 * A * (m : ℝ) ^ 2 := by exact_mod_cast card_slabs A m
  have hN' : 4 * (3 * A * (m : ℝ) ^ 2) ≤ #X := by
    have : (12 * A * (m : ℝ) ^ 2) ≤ #X := by exact_mod_cast hN
    linarith
  have hc := cube_le_sum (slabs A m) (fun t => #(X.filter fun x => foot v x = t))
    (by positivity) hT hN' hs
  have hd : ∑ t ∈ slabs A m, ((#(X.filter fun x => foot v x = t) : ℝ) ^ 3 -
      3 * (#(X.filter fun x => foot v x = t) : ℝ) ^ 2) ≤
      (#(dirTriples X v) : ℝ) := by
    have hmap2 : ∀ p ∈ dirTriples X v, foot v p.1 ∈ slabs A m := fun p hp =>
      hmap _ (mem_product.1 (mem_filter.1 hp).1).1
    rw [card_eq_sum_card_fiberwise hmap2, Nat.cast_sum]
    refine sum_le_sum fun t _ => (card_distinct _).trans (Nat.cast_le.2 (card_le_card ?_))
    rintro ⟨x, y, z⟩ h
    simp only [mem_filter, mem_product] at h
    obtain ⟨⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, hz, hz'⟩, hne⟩ := h
    simp only [dirTriples, mem_filter, mem_product]
    exact ⟨⟨⟨hx, hy, hz⟩, ⟨hx'.trans hy'.symm, hx'.trans hz'.symm⟩, hne⟩, hx'⟩
  refine hc.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans (le_of_eq ?_))
  ring

/-- The point with coordinates `a`, `b`, `c` for the element `((a, b), c)`. -/
private def dir (w : (ℕ × ℕ) × ℕ) : Pt := ((w.1.1 : ℤ), (w.1.2 : ℤ), (w.2 : ℤ))

/-- Different primitive directions have different triples. -/
private lemma dir_eq {X : Finset Pt} {w w' : (ℕ × ℕ) × ℕ} (hw : w.1.1.Coprime w.1.2)
    (hw' : w'.1.1.Coprime w'.1.2) (h1 : 0 < w.1.1) (h1' : 0 < w'.1.1)
    {p : Pt × Pt × Pt} (hp : p ∈ dirTriples X (dir w)) (hp' : p ∈ dirTriples X (dir w')) :
    w = w' := by
  obtain ⟨x, y, z⟩ := p
  obtain ⟨⟨a, b⟩, c⟩ := w
  obtain ⟨⟨a', b'⟩, c'⟩ := w'
  simp only [dirTriples, mem_filter] at hp hp'
  obtain ⟨k, k1, k2, k3⟩ := exists_of_foot_eq hp.2.1.1
  obtain ⟨l, l1, l2, l3⟩ := exists_of_foot_eq hp'.2.1.1
  have hxy := hp.2.2.1
  simp only [dir] at *
  have hk : k ≠ 0 := by
    rintro rfl
    apply hxy
    simp only [zero_mul] at k1 k2 k3
    exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))
  have hl : l ≠ 0 := by
    rintro rfl
    apply hxy
    simp only [zero_mul] at l1 l2 l3
    exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))
  have e1 : k * a = l * (a' : ℤ) := k1.symm.trans l1
  have e2 : k * b = l * (b' : ℤ) := k2.symm.trans l2
  have e3 : k * c = l * (c' : ℤ) := k3.symm.trans l3
  have hz : (a : ℤ) * b' = a' * b := by
    apply mul_left_cancel₀ (mul_ne_zero hk hl)
    linear_combination (l * (b' : ℤ)) * e1 - (l * (a' : ℤ)) * e2
  have hn : a * b' = a' * b := by exact_mod_cast hz
  have d1 : a ∣ a' := hw.dvd_of_dvd_mul_right (Dvd.intro _ hn)
  have d2 : a' ∣ a := hw'.dvd_of_dvd_mul_right (Dvd.intro _ hn.symm)
  have ha : a = a' := Nat.dvd_antisymm d1 d2
  subst ha
  have hb : b' = b := Nat.eq_of_mul_eq_mul_left h1 hn
  have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast h1.ne'
  have hkl : k = l := mul_right_cancel₀ ha0 e1
  subst hkl
  have hc : c = c' := by exact_mod_cast mul_left_cancel₀ hk e3
  rw [hb, hc]

end Direction

/-- Large sets of grid points contain many triples on a line. -/
theorem supersaturation {m : ℕ} (hm : 1 ≤ m) {X : Finset Pt} (hX : X ⊆ grid m)
    (hc : 12 * m ^ 2 ≤ #X) : #X ^ 4 ≤ 4000 * m ^ 6 * #(triples Line3 X) := by
  have hm2 : 0 < 12 * m ^ 2 := by positivity
  obtain ⟨A, hAdef⟩ : ∃ A, A = #X / (12 * m ^ 2) := ⟨_, rfl⟩
  have hA : 1 ≤ A := hAdef ▸ Nat.div_pos hc hm2
  have hN : 12 * A * m ^ 2 ≤ #X := by
    have := Nat.div_mul_le_self #X (12 * m ^ 2)
    rw [← hAdef] at this
    linarith
  have hN2 : #X ≤ 24 * A * m ^ 2 := by
    have := Nat.lt_div_mul_add (a := #X) hm2
    rw [← hAdef] at this
    nlinarith [Nat.mul_le_mul_right (12 * m ^ 2) hA]
  have hmem : ∀ w ∈ coprimePairs A ×ˢ Icc 1 A, w.1.1.Coprime w.1.2 ∧ (0 < w.1.1 ∧ w.1.1 ≤ A) ∧
      (0 < w.1.2 ∧ w.1.2 ≤ A) ∧ 0 < w.2 ∧ w.2 ≤ A := by
    intro w hw
    simp only [coprimePairs, mem_product, mem_filter, mem_Icc] at hw
    exact ⟨hw.1.2, hw.1.1.1, hw.1.1.2, hw.2⟩
  have hdisj : ((coprimePairs A ×ˢ Icc 1 A : Finset ((ℕ × ℕ) × ℕ)) :
      Set ((ℕ × ℕ) × ℕ)).PairwiseDisjoint fun w => dirTriples X (dir w) := by
    intro w hw w' hw' hne
    refine disjoint_left.2 fun p hp hp' => hne ?_
    have a1 := hmem w hw
    have a2 := hmem w' hw'
    exact dir_eq a1.1 a2.1 a1.2.1.1 a2.2.1.1 hp hp'
  have hcard : ∑ w ∈ coprimePairs A ×ˢ Icc 1 A, #(dirTriples X (dir w)) ≤
      #(triples Line3 X) := by
    rw [← card_biUnion hdisj]
    exact card_le_card (biUnion_subset.2 fun w _ => dirTriples_subset X _)
  have hcard' : ∑ w ∈ coprimePairs A ×ˢ Icc 1 A, (#(dirTriples X (dir w)) : ℝ) ≤
      #(triples Line3 X) := by exact_mod_cast hcard
  have hsum : ∑ _w ∈ coprimePairs A ×ˢ Icc 1 A, (#X : ℝ) ^ 3 ≤
      ∑ w ∈ coprimePairs A ×ˢ Icc 1 A,
        36 * (A : ℝ) ^ 2 * (m : ℝ) ^ 4 * #(dirTriples X (dir w)) := by
    refine sum_le_sum fun w hw => ?_
    obtain ⟨-, ⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := hmem w hw
    exact card_dirTriples hm hA hX hN (Int.natCast_pos.2 a1) (Int.natCast_pos.2 b1)
      (Int.natCast_pos.2 c1) (Int.ofNat_le.2 a2) (Int.ofNat_le.2 b2) (Int.ofNat_le.2 c2)
  rw [sum_const, nsmul_eq_mul, card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul,
    ← mul_sum] at hsum
  have hcop := card_coprimePairs A
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hN2' : (#X : ℝ) ≤ 24 * A * (m : ℝ) ^ 2 := by exact_mod_cast hN2
  have hfin : (#X : ℝ) ^ 4 ≤ 4000 * (m : ℝ) ^ 6 * #(triples Line3 X) := by
    set t : ℝ := (#(triples Line3 X) : ℝ) with ht
    have ht0 : 0 ≤ t := Nat.cast_nonneg _
    set N : ℝ := (#X : ℝ)
    have hN0 : 0 ≤ N := Nat.cast_nonneg _
    have s1 : (A : ℝ) ^ 2 * (A * N ^ 3) ≤ (A : ℝ) ^ 2 * (144 * (m : ℝ) ^ 4 * t) := by
      calc (A : ℝ) ^ 2 * (A * N ^ 3) ≤ 4 * #(coprimePairs A) * (A * N ^ 3) :=
            mul_le_mul_of_nonneg_right hcop (by positivity)
        _ = 4 * (#(coprimePairs A) * A * N ^ 3) := by ring
        _ ≤ 4 * (36 * (A : ℝ) ^ 2 * (m : ℝ) ^ 4 * t) := by
            refine mul_le_mul_of_nonneg_left (hsum.trans ?_) (by norm_num)
            exact mul_le_mul_of_nonneg_left hcard' (by positivity)
        _ = _ := by ring
    have s2 := le_of_mul_le_mul_left s1 (by positivity)
    calc N ^ 4 = N * N ^ 3 := by ring
      _ ≤ 24 * A * (m : ℝ) ^ 2 * N ^ 3 := mul_le_mul_of_nonneg_right hN2' (by positivity)
      _ = 24 * (m : ℝ) ^ 2 * (A * N ^ 3) := by ring
      _ ≤ 24 * (m : ℝ) ^ 2 * (144 * (m : ℝ) ^ 4 * t) :=
          mul_le_mul_of_nonneg_left s2 (by positivity)
      _ = 3456 * ((m : ℝ) ^ 6 * t) := by ring
      _ ≤ 4000 * ((m : ℝ) ^ 6 * t) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  exact_mod_cast hfin

end Erdos589

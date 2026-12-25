/-
Copyright 2026 Brett Kuprel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import E589.Defs

/-!
# From the grid to the plane

A linear map from space to the plane that is generic for the finitely many points of `P` keeps
different points different and maps three points to a line only if they are on a line.
-/

@[expose] public section

open Finset EuclideanGeometry

namespace Erdos589

/-- Three points of the plane are on a line if and only if a determinant vanishes. -/
private lemma collinear_iff_det (p q r : ℝ²) :
    Collinear ℝ ({p, q, r} : Set ℝ²) ↔
      (q 0 - p 0) * (r 1 - p 1) = (r 0 - p 0) * (q 1 - p 1) := by
  rw [collinear_iff_of_mem (p₀ := p) (by simp)]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨s, hs⟩ := hv q (by simp)
    obtain ⟨t, ht⟩ := hv r (by simp)
    subst hs ht
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · intro h
    by_cases hqp : q = p
    · refine ⟨r - p, ?_⟩
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [hqp]⟩
      · exact ⟨1, by simp⟩
    · have key : ∃ t : ℝ, r = t • (q - p) +ᵥ p := by
        by_cases h0 : q 0 - p 0 = 0
        · have h1 : q 1 - p 1 ≠ 0 := by
            intro h1
            apply hqp
            ext i
            fin_cases i
            · simpa using sub_eq_zero.mp h0
            · simpa using sub_eq_zero.mp h1
          refine ⟨(r 1 - p 1) / (q 1 - p 1), ?_⟩
          have h2 : r 0 - p 0 = 0 := by
            rw [h0, zero_mul] at h
            exact (mul_eq_zero.mp h.symm).resolve_right h1
          ext i
          fin_cases i
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
              smul_eq_mul, Fin.zero_eta, h0]
            linarith
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
              smul_eq_mul, Fin.mk_one]
            rw [div_mul_cancel₀ _ h1]
            ring
        · refine ⟨(r 0 - p 0) / (q 0 - p 0), ?_⟩
          ext i
          fin_cases i
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
              smul_eq_mul, Fin.zero_eta]
            rw [div_mul_cancel₀ _ h0]
            ring
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
              smul_eq_mul, Fin.mk_one]
            rw [div_mul_eq_mul_div, ← h, mul_div_cancel_left₀ _ h0]
            ring
      refine ⟨q - p, ?_⟩
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact key

/-- The projection `(x, y, z) ↦ (x + K z, y + K² z)` from space to the plane. -/
private noncomputable def proj (K : ℤ) (p : Pt) : ℝ² :=
  !₂[((p.1 + K * p.2.2 : ℤ) : ℝ), ((p.2.1 + K ^ 2 * p.2.2 : ℤ) : ℝ)]

/-- If `x + K y = 0` and `|x| < K`, then `x = y = 0`. -/
private lemma eq_zero_of_add_mul {K x y : ℤ} (h : x + K * y = 0) (hx : |x| < K) :
    x = 0 ∧ y = 0 := by
  have hK : 0 < K := (abs_nonneg x).trans_lt hx
  have hx0 : x = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-y, by linarith⟩ hx
  subst hx0
  refine ⟨rfl, ?_⟩
  have h' : K * y = 0 := by linarith
  exact (mul_eq_zero.mp h').resolve_left hK.ne'

/-- The sum of the absolute values of the first coordinate of `b - a` and of the coordinates of
the cross product of `b - a` and `c - a`. -/
private def size (a b c : Pt) : ℤ :=
  |b.1 - a.1| +
  |(b.1 - a.1) * (c.2.1 - a.2.1) - (c.1 - a.1) * (b.2.1 - a.2.1)| +
  |(b.1 - a.1) * (c.2.2 - a.2.2) - (c.1 - a.1) * (b.2.2 - a.2.2)| +
  |(b.2.2 - a.2.2) * (c.2.1 - a.2.1) - (c.2.2 - a.2.2) * (b.2.1 - a.2.1)|

private lemma size_nonneg (a b c : Pt) : 0 ≤ size a b c := by
  unfold size; positivity

/-- The projection separates two points if `K` is large. -/
private lemma proj_inj {K : ℤ} {a b : Pt} (hK : size a b b < K) (h : proj K a = proj K b) :
    a = b := by
  have h0 := congrArg (fun p : ℝ² => p 0) h
  have h1 := congrArg (fun p : ℝ² => p 1) h
  simp only [proj, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_inj] at h0 h1
  have hx : |b.1 - a.1| < K := by
    refine lt_of_le_of_lt ?_ hK
    unfold size
    rw [add_assoc, add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨e1, e3⟩ := eq_zero_of_add_mul (K := K) (x := b.1 - a.1) (y := b.2.2 - a.2.2)
    (by linarith) hx
  have e3' : a.2.2 = b.2.2 := by linarith
  rw [e3'] at h1
  exact Prod.ext (by linarith) (Prod.ext (by linarith) e3')

/-- The projection keeps the relation `Col` in both directions if `K` is large. -/
private lemma collinear_proj {K : ℤ} {a b c : Pt} (hK : size a b c < K) :
    Collinear ℝ ({proj K a, proj K b, proj K c} : Set ℝ²) ↔ Col a b c := by
  rw [collinear_iff_det]
  simp only [proj, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Int.cast_sub, ← Int.cast_sub, ← Int.cast_sub, ← Int.cast_sub, ← Int.cast_mul,
    ← Int.cast_mul, Int.cast_inj]
  unfold size at hK
  have n0 := abs_nonneg (b.1 - a.1)
  have n1 := abs_nonneg ((b.1 - a.1) * (c.2.1 - a.2.1) - (c.1 - a.1) * (b.2.1 - a.2.1))
  have n2 := abs_nonneg ((b.1 - a.1) * (c.2.2 - a.2.2) - (c.1 - a.1) * (b.2.2 - a.2.2))
  have n3 := abs_nonneg ((b.2.2 - a.2.2) * (c.2.1 - a.2.1) - (c.2.2 - a.2.2) * (b.2.1 - a.2.1))
  constructor
  · intro h
    obtain ⟨e1, e2⟩ := eq_zero_of_add_mul (K := K)
      (x := (b.1 - a.1) * (c.2.1 - a.2.1) - (c.1 - a.1) * (b.2.1 - a.2.1))
      (y := ((b.2.2 - a.2.2) * (c.2.1 - a.2.1) - (c.2.2 - a.2.2) * (b.2.1 - a.2.1)) +
        K * ((b.1 - a.1) * (c.2.2 - a.2.2) - (c.1 - a.1) * (b.2.2 - a.2.2)))
      (by linear_combination h) (by linarith)
    obtain ⟨e3, e4⟩ := eq_zero_of_add_mul e2 (by linarith)
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    linear_combination h1 + K ^ 2 * h2 - K * h3

/-- Some `K` is large enough for all triples of points of `P`. -/
private lemma exists_large (P : Finset Pt) :
    ∃ K : ℤ, ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, size a b c < K := by
  refine ⟨∑ p ∈ P ×ˢ P ×ˢ P, size p.1 p.2.1 p.2.2 + 1, fun a ha b hb c hc => ?_⟩
  have := Finset.single_le_sum (s := P ×ˢ P ×ˢ P) (f := fun p => size p.1 p.2.1 p.2.2)
    (fun p _ => size_nonneg _ _ _) (a := (a, b, c)) (by simp [ha, hb, hc])
  exact Int.lt_add_one_of_le this

/-- A set of grid points without four on a line gives a set of points in the plane without four on a
line, with the same bound for its subsets without three on a line. -/
theorem exists_plane_set {n B : ℕ} (P : Finset Pt) (hn : n ≤ #P)
    (h4 : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, ¬ Line4 a b c d)
    (hB : ∀ T ⊆ P, Indep Line3 T → #T ≤ B) :
    ∃ S : Finset ℝ², #S = n ∧ NonCollinearFor 4 (S : Set ℝ²) ∧
      ∀ T ⊆ S, NonCollinearFor 3 (T : Set ℝ²) → #T ≤ B := by
  classical
  obtain ⟨Q, hQP, hQn⟩ := Finset.exists_subset_card_eq hn
  obtain ⟨K, hK⟩ := exists_large P
  have inj : ∀ a ∈ P, ∀ b ∈ P, proj K a = proj K b → a = b := fun a ha b hb h =>
    proj_inj (hK a ha b hb b hb) h
  refine ⟨Q.image (proj K), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, hQn]
    exact fun a ha b hb h => inj a (hQP ha) b (hQP hb) h
  · intro A hA hfin hcard hcol
    obtain ⟨p, A', hp, rfl, hA'⟩ := Set.eq_insert_of_ncard_eq_succ (n := 3) hcard
    obtain ⟨q, r, s, hqr, hqs, hrs, rfl⟩ := Set.ncard_eq_three.mp hA'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp
    have mem : ∀ x ∈ ({p, q, r, s} : Set ℝ²), ∃ a ∈ P, proj K a = x := by
      intro x hx
      obtain ⟨a, ha, h⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hA hx))
      exact ⟨a, hQP ha, h⟩
    obtain ⟨a, ha, rfl⟩ := mem p (by simp)
    obtain ⟨b, hb, rfl⟩ := mem q (by simp)
    obtain ⟨c, hc, rfl⟩ := mem r (by simp)
    obtain ⟨d, hd, rfl⟩ := mem s (by simp)
    refine h4 a ha b hb c hc d hd ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl; exact hp.1 rfl
    · rintro rfl; exact hp.2.1 rfl
    · rintro rfl; exact hp.2.2 rfl
    · rintro rfl; exact hqr rfl
    · rintro rfl; exact hqs rfl
    · rintro rfl; exact hrs rfl
    · refine (collinear_proj (hK a ha b hb c hc)).mp (hcol.subset ?_)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    · refine (collinear_proj (hK a ha b hb d hd)).mp (hcol.subset ?_)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
  · intro T hT hT3
    have hsub : Q.filter (fun p => proj K p ∈ T) ⊆ P := (Finset.filter_subset _ _).trans hQP
    have himg : (Q.filter fun p => proj K p ∈ T).image (proj K) = T := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨a, ⟨-, h⟩, rfl⟩
        exact h
      · intro hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hT hx)
        exact ⟨a, ⟨ha, hx⟩, rfl⟩
    rw [← himg]
    refine Finset.card_image_le.trans (hB _ hsub ?_)
    rintro a ha b hb c hc ⟨hab, hac, hbc, hcol⟩
    have ha' := hsub ha
    have hb' := hsub hb
    have hc' := hsub hc
    refine hT3 {proj K a, proj K b, proj K c} ?_ (Set.toFinite _) ?_
      ((collinear_proj (hK a ha' b hb' c hc')).mpr hcol)
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact (Finset.mem_filter.mp ha).2
      · exact (Finset.mem_filter.mp hb).2
      · exact (Finset.mem_filter.mp hc).2
    · exact Set.ncard_eq_three.mpr ⟨_, _, _, fun h => hab (inj a ha' b hb' h),
        fun h => hac (inj a ha' c hc' h), fun h => hbc (inj b hb' c hc' h), rfl⟩

/-- One set of `n` points bounds `g n`. -/
theorem g_le_of_exists {n B : ℕ}
    (h : ∃ S : Finset ℝ², #S = n ∧ NonCollinearFor 4 (S : Set ℝ²) ∧
      ∀ T ⊆ S, NonCollinearFor 3 (T : Set ℝ²) → #T ≤ B) : g n ≤ B := by
  obtain ⟨S, hS, hS4, hSB⟩ := h
  refine csSup_le' ?_
  rintro m ⟨-, hm⟩
  obtain ⟨T, hTS, rfl, hT⟩ := hm S hS hS4
  exact hSB T hTS hT

end Erdos589

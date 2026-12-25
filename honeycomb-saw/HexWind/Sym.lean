module

public import HexWind.Defs

/-!
# Symmetries of the lattice

Translations by vectors with an even coordinate sum, the glide reflection `(x, y) ↦ (x + 1, -y)` and
the point reflection `(x, y) ↦ (1 - x, -y)` are automorphisms of the brick-wall lattice. `ht v` is
twice the height of `hexPos v`; translations shift it and both reflections reverse it.
-/

@[expose] public section

open Complex Real SelfAvoidingWalk

namespace HexWind

/-- Twice the height of `hexPos v`: `3 y` if `x + y` is even and `3 y - 1` otherwise. -/
def ht (v : ℤ × ℤ) : ℤ := 3 * v.2 - if Even (v.1 + v.2) then 0 else 1

/-- The glide reflection `(x, y) ↦ (x + 1, -y)`. -/
def glide (v : ℤ × ℤ) : ℤ × ℤ := (v.1 + 1, -v.2)

/-- The point reflection `(x, y) ↦ (1 - x, -y)`; it exchanges `(0, 0)` and `(1, 0)`. -/
def pref (v : ℤ × ℤ) : ℤ × ℤ := (1 - v.1, -v.2)

theorem adj_add_iff {a b t : ℤ × ℤ} (h : Even (t.1 + t.2)) :
    hexagonalLattice.Adj (a + t) (b + t) ↔ hexagonalLattice.Adj a b := by
  obtain ⟨x, y⟩ := a
  obtain ⟨x', y'⟩ := b
  obtain ⟨p, q⟩ := t
  rw [Int.even_iff] at h
  show ((|x + p - (x' + p)| = 1 ∧ y + q = y' + q) ∨
      (x + p = x' + p ∧ |y + q - (y' + q)| = 1 ∧ Even (x + p + min (y + q) (y' + q)))) ↔
    ((|x - x'| = 1 ∧ y = y') ∨ (x = x' ∧ |y - y'| = 1 ∧ Even (x + min y y')))
  simp only [Int.even_iff, abs_eq (zero_le_one' ℤ), min_def]
  split_ifs <;> omega

theorem adj_glide_iff {a b : ℤ × ℤ} :
    hexagonalLattice.Adj (glide a) (glide b) ↔ hexagonalLattice.Adj a b := by
  obtain ⟨x, y⟩ := a
  obtain ⟨x', y'⟩ := b
  show ((|x + 1 - (x' + 1)| = 1 ∧ -y = -y') ∨
      (x + 1 = x' + 1 ∧ |-y - -y'| = 1 ∧ Even (x + 1 + min (-y) (-y')))) ↔
    ((|x - x'| = 1 ∧ y = y') ∨ (x = x' ∧ |y - y'| = 1 ∧ Even (x + min y y')))
  simp only [Int.even_iff, abs_eq (zero_le_one' ℤ), min_def]
  split_ifs <;> omega

theorem adj_pref_iff {a b : ℤ × ℤ} :
    hexagonalLattice.Adj (pref a) (pref b) ↔ hexagonalLattice.Adj a b := by
  obtain ⟨x, y⟩ := a
  obtain ⟨x', y'⟩ := b
  show ((|1 - x - (1 - x')| = 1 ∧ -y = -y') ∨
      (1 - x = 1 - x' ∧ |-y - -y'| = 1 ∧ Even (1 - x + min (-y) (-y')))) ↔
    ((|x - x'| = 1 ∧ y = y') ∨ (x = x' ∧ |y - y'| = 1 ∧ Even (x + min y y')))
  simp only [Int.even_iff, abs_eq (zero_le_one' ℤ), min_def]
  split_ifs <;> omega

theorem ht_add {a t : ℤ × ℤ} (h : Even (t.1 + t.2)) : ht (a + t) = ht a + 3 * t.2 := by
  obtain ⟨x, y⟩ := a
  obtain ⟨p, q⟩ := t
  rw [Int.even_iff] at h
  simp only [ht, Prod.mk_add_mk, Int.even_iff]
  split_ifs <;> omega

theorem ht_glide (a : ℤ × ℤ) : ht (glide a) = -ht a - 1 := by
  obtain ⟨x, y⟩ := a
  simp only [ht, glide, Int.even_iff]
  split_ifs <;> omega

theorem ht_pref (a : ℤ × ℤ) : ht (pref a) = -ht a - 1 := by
  obtain ⟨x, y⟩ := a
  simp only [ht, pref, Int.even_iff]
  split_ifs <;> omega

theorem hexPos_add {a t : ℤ × ℤ} (h : Even (t.1 + t.2)) :
    hexPos (a + t) = hexPos a + ⟨Real.sqrt 3 / 2 * t.1, 3 / 2 * t.2⟩ := by
  obtain ⟨x, y⟩ := a
  obtain ⟨p, q⟩ := t
  have hpar : Even (x + p + (y + q)) ↔ Even (x + y) := by
    simp only [Int.even_iff] at h ⊢; omega
  apply Complex.ext <;>
    simp only [hexPos, Prod.mk_add_mk, Complex.add_re, Complex.add_im, hpar] <;> push_cast <;> ring

/-- The height of `hexPos v` is `ht v / 2`. -/
theorem hexPos_im_eq_ht (v : ℤ × ℤ) : (hexPos v).im = (ht v : ℝ) / 2 := by
  simp only [hexPos, ht]
  split_ifs <;> push_cast <;> ring

/-- Adjacent vertices have heights that differ by `1` (horizontal edges) or `2` (vertical ones). -/
theorem ht_sub_of_adj {a b : ℤ × ℤ} (h : hexagonalLattice.Adj a b) :
    1 ≤ |ht a - ht b| ∧ |ht a - ht b| ≤ 2 := by
  obtain ⟨x, y⟩ := a
  obtain ⟨x', y'⟩ := b
  have h' : (|x - x'| = 1 ∧ y = y') ∨ (x = x' ∧ |y - y'| = 1 ∧ Even (x + min y y')) := h
  simp only [Int.even_iff, abs_eq (zero_le_one' ℤ), min_def] at h'
  simp only [ht, Int.even_iff, le_abs, abs_le]
  split_ifs at h' ⊢ <;> omega

end HexWind

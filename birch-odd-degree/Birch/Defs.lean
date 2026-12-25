module

public import Mathlib

/-!
# Diagonal forms: definitions

For integers `a 0, …, a (s-1)` and a degree `d` we count zeros of the diagonal form
`∑ i, a i * t i ^ d` in boxes, integers `t` for which the form is small and divisible by `M`, and
zeros modulo `M`.
-/

@[expose] public section

open Finset

namespace Birch

/-- `e x = exp (2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * x * Complex.I)

/-- The exponential sum `∑_{|t| ≤ P} e(α t ^ d)`. -/
noncomputable def S (d P : ℕ) (α : ℝ) : ℂ :=
  ∑ t ∈ Finset.Icc (-(P : ℤ)) P, e (α * (t : ℝ) ^ d)

/-- The integer vectors `t` with `|t i| ≤ P` for all `i`. -/
def box (s P : ℕ) : Finset (Fin s → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(P : ℤ)) P

/-- The value `∑ i, a i * t i ^ d` of the diagonal form with coefficients `a`. -/
def diag {s : ℕ} (a : Fin s → ℤ) (d : ℕ) (t : Fin s → ℤ) : ℤ :=
  ∑ i, a i * t i ^ d

/-- The number of zeros of the diagonal form in the box of size `P`. -/
def zeros {s : ℕ} (a : Fin s → ℤ) (d P : ℕ) : ℕ :=
  #{t ∈ box s P | diag a d t = 0}

/-- The number of `t` in the box of size `P` such that the value of the form is a multiple of `M`
and at most `H` in absolute value. -/
def nearZeros {s : ℕ} (a : Fin s → ℤ) (d M H P : ℕ) : ℕ :=
  #{t ∈ box s P | (M : ℤ) ∣ diag a d t ∧ |diag a d t| ≤ H}

/-- The number of zeros of the diagonal form modulo `M`. -/
noncomputable def localCount {s : ℕ} (a : Fin s → ℤ) (d M : ℕ) : ℕ :=
  Nat.card {r : Fin s → ZMod M // ∑ i, (a i : ZMod M) * r i ^ d = 0}

end Birch

/-
Copyright 2026 The Formal Conjectures Authors, Brett Kuprel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Points in general position: definitions

`EuclideanGeometry.NonCollinearFor` and `Erdos589.g` are copied from Google DeepMind's
formal-conjectures repository (`FormalConjecturesForMathlib/Geometry/2d.lean` and
`FormalConjectures/ErdosProblems/589.lean`). The other definitions belong to the proof: points of
the three-dimensional integer grid, three and four different points on a line, and the triples and
independent sets of a ternary relation.
-/

@[expose] public section

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace EuclideanGeometry

variable {V P : Type*}

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- We say a subset `S` of points is non-collinear for $n$ points
if it contains no $n$ points that lie on the same line. -/
def NonCollinearFor (n : ℕ) (S : Set P) : Prop :=
  ∀ (A : Set P), A ⊆ S → A.Finite → A.ncard = n → ¬ Collinear ℝ A

end EuclideanGeometry

open EuclideanGeometry

namespace Erdos589

/-- The largest $m \leq n$ such that every set of $n$ points in $\mathbb{R}^2$ with no
four points on a line contains a subset of $m$ points with no three points on a line. -/
noncomputable def g (n : ℕ) : ℕ :=
  sSup {m | m ≤ n ∧ ∀ S : Finset ℝ², S.card = n → NonCollinearFor 4 (S : Set ℝ²) →
    ∃ T ⊆ S, T.card = m ∧ NonCollinearFor 3 (T : Set ℝ²)}

/-- A point of space with integer coordinates. -/
abbrev Pt := ℤ × ℤ × ℤ

/-- The points `a`, `b`, `c` lie on a line: the cross product of `b - a` and `c - a` is zero. -/
def Col (a b c : Pt) : Prop :=
  (b.1 - a.1) * (c.2.1 - a.2.1) = (c.1 - a.1) * (b.2.1 - a.2.1) ∧
  (b.1 - a.1) * (c.2.2 - a.2.2) = (c.1 - a.1) * (b.2.2 - a.2.2) ∧
  (b.2.1 - a.2.1) * (c.2.2 - a.2.2) = (c.2.1 - a.2.1) * (b.2.2 - a.2.2)

instance (a b c : Pt) : Decidable (Col a b c) := by unfold Col; infer_instance

/-- Three different points on a line. -/
def Line3 (a b c : Pt) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Col a b c

instance (a b c : Pt) : Decidable (Line3 a b c) := by unfold Line3; infer_instance

/-- Four different points on a line. -/
def Line4 (a b c d : Pt) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ Col a b c ∧ Col a b d

instance (a b c d : Pt) : Decidable (Line4 a b c d) := by unfold Line4; infer_instance

/-- The points with coordinates in `{0, ..., m - 1}`. -/
def grid (m : ℕ) : Finset Pt :=
  Finset.Ico 0 (m : ℤ) ×ˢ Finset.Ico 0 (m : ℤ) ×ˢ Finset.Ico 0 (m : ℤ)

/-- The ordered triples of elements of `X` in the relation `R`. -/
def triples {V : Type*} (R : V → V → V → Prop) [∀ x y z, Decidable (R x y z)] (X : Finset V) :
    Finset (V × V × V) :=
  (X ×ˢ X ×ˢ X).filter fun p => R p.1 p.2.1 p.2.2

/-- The set `I` contains no three elements in the relation `R`. -/
def Indep {V : Type*} (R : V → V → V → Prop) (I : Finset V) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, ¬ R x y z

end Erdos589

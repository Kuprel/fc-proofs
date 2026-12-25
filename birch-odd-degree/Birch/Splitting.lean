module

public import Mathlib

/-!
# Systems of forms and splitting off variables

A form of degree `d` on a rational vector space is a `d`-linear map evaluated on the diagonal.
`SmallForms k` says that a form of degree `k` on a space of large dimension vanishes on a subspace
of given dimension; the subspace is given by an injective linear map from `Fin m → ℚ`. The
statement is extended to finite systems of vector-valued forms. If it holds in all odd degrees
below the odd number `d`, then a form of degree `d` on a space of large dimension is diagonal on
the span of `k` linearly independent vectors.
-/

@[expose] public section

open Module

namespace Birch

/-- Every form of degree `k` on a rational vector space of large dimension vanishes on a subspace
of dimension `m`. -/
def SmallForms (k : ℕ) : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
    N ≤ finrank ℚ V → ∀ T : (Fin k → V) →ₘₗ[ℚ] ℚ,
      ∃ f : (Fin m → ℚ) →ₗ[ℚ] V, Function.Injective f ∧ ∀ w, T (fun _ => f w) = 0

/-- A finite system of forms whose degrees satisfy `SmallForms` vanishes on a common subspace. -/
theorem exists_common_of_finset {ι : Type} (s : Finset ι) (k : ι → ℕ)
    (hk : ∀ i ∈ s, SmallForms (k i)) (m : ℕ) :
    ∃ N : ℕ, ∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
      N ≤ finrank ℚ V → ∀ T : (i : ι) → (Fin (k i) → V) →ₘₗ[ℚ] ℚ,
        ∃ f : (Fin m → ℚ) →ₗ[ℚ] V, Function.Injective f ∧
          ∀ i ∈ s, ∀ w, T i (fun _ => f w) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨m, fun V _ _ _ hV T => ?_⟩
    obtain ⟨f, hf⟩ := (finrank_le_iff_exists_linearMap (R := ℚ) (M := Fin m → ℚ) (M' := V)).1
      (by simpa using hV)
    exact ⟨f, hf, by simp⟩
  | insert a s ha ih =>
    obtain ⟨N, hN⟩ := ih fun i hi => hk i (Finset.mem_insert_of_mem hi)
    obtain ⟨N', hN'⟩ := hk a (Finset.mem_insert_self a s) N
    refine ⟨N', fun V _ _ _ hV T => ?_⟩
    obtain ⟨f, hf, hf0⟩ := hN' V hV (T a)
    obtain ⟨g, hg, hg0⟩ := hN (Fin N → ℚ) (by simp) fun i => (T i).compLinearMap fun _ => f
    refine ⟨f ∘ₗ g, by simpa using hf.comp hg, fun i hi w => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hf0 (g w)
    · exact hg0 i hi w

/-- A finite system of vector-valued forms whose degrees satisfy `SmallForms` vanishes on a common
subspace. -/
theorem exists_common_of_finite {ι : Type} [Finite ι] (k : ι → ℕ) (hk : ∀ i, SmallForms (k i))
    (E : ι → Type) [∀ i, AddCommGroup (E i)] [∀ i, Module ℚ (E i)]
    [∀ i, FiniteDimensional ℚ (E i)] (m : ℕ) :
    ∃ N : ℕ, ∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
      N ≤ finrank ℚ V → ∀ T : (i : ι) → (Fin (k i) → V) →ₘₗ[ℚ] E i,
        ∃ f : (Fin m → ℚ) →ₗ[ℚ] V, Function.Injective f ∧
          ∀ i, ∀ w, T i (fun _ => f w) = 0 := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨N, hN⟩ := exists_common_of_finset
    (Finset.univ : Finset (Σ i, Fin (finrank ℚ (E i)))) (fun p => k p.1) (fun p _ => hk p.1) m
  refine ⟨N, fun V _ _ _ hV T => ?_⟩
  obtain ⟨f, hf, h0⟩ := hN V hV fun p =>
    ((finBasis ℚ (E p.1)).coord p.2).compMultilinearMap (T p.1)
  refine ⟨f, hf, fun i w => (finBasis ℚ (E i)).ext_elem fun j => ?_⟩
  simpa using h0 ⟨i, j⟩ (Finset.mem_univ _) w

/-- A multilinear map is homogeneous in the places of `s`. -/
theorem map_piecewise_smul_const {V : Type} [AddCommGroup V] [Module ℚ V] {d : ℕ}
    (T : (Fin d → V) →ₘₗ[ℚ] ℚ) (s : Finset (Fin d)) (t : ℚ) (x y : V) :
    T (s.piecewise (fun _ => t • x) fun _ => y) =
      t ^ s.card * T (s.piecewise (fun _ => x) fun _ => y) := by
  have h := T.map_piecewise_smul (fun _ => t) (s.piecewise (fun _ => x) fun _ => y) s
  have h' : s.piecewise (fun i => t • s.piecewise (fun _ => x) (fun _ => y) i)
      (s.piecewise (fun _ => x) fun _ => y) = s.piecewise (fun _ => t • x) fun _ => y := by
    ext i
    by_cases hi : i ∈ s <;> simp [hi]
  simpa [h'] using h

/-- One variable splits off: if `SmallForms` holds in all odd degrees below the odd number `d`,
then for a form of degree `d` on a space of large dimension there are a vector `x` and an
independent subspace of dimension `M` without mixed terms. -/
theorem exists_split {d : ℕ} (hd : Odd d) (hsmall : ∀ k < d, Odd k → SmallForms k) (M : ℕ) :
    ∃ N : ℕ, ∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
      N ≤ finrank ℚ V → ∀ T : (Fin d → V) →ₘₗ[ℚ] ℚ,
        ∃ (x : V) (g : (Fin M → ℚ) →ₗ[ℚ] V),
          (∀ (t : ℚ) (y : Fin M → ℚ), t • x + g y = 0 → t = 0 ∧ y = 0) ∧
          ∀ (t : ℚ) (y : Fin M → ℚ),
            T (fun _ => t • x + g y) = t ^ d * T (fun _ => x) + T (fun _ => g y) := by
  classical
  let ι : Type := {s : Finset (Fin d) // Odd s.card ∧ s.card < d}
  have hι : ∀ i : ι, SmallForms i.1.card := fun i => hsmall _ i.2.2 i.2.1
  obtain ⟨N₀, hN₀⟩ := exists_common_of_finite (fun i : ι => i.1.card) hι (fun _ => ℚ) M
  obtain ⟨N₁, hN₁⟩ := exists_common_of_finite (fun i : ι => i.1.card) hι
    (fun i => (Fin (i.1ᶜ).card → (Fin N₀ → ℚ)) →ₘₗ[ℚ] ℚ) 1
  refine ⟨N₀ + N₁, fun V _ _ _ hV T => ?_⟩
  obtain ⟨Φ, hΦ⟩ := (finrank_le_iff_exists_linearMap (R := ℚ)
    (M := (Fin N₀ → ℚ) × (Fin N₁ → ℚ)) (M' := V)).1 (by simpa using hV)
  let a : (Fin N₀ → ℚ) →ₗ[ℚ] V := Φ ∘ₗ LinearMap.inl ℚ _ _
  let b : (Fin N₁ → ℚ) →ₗ[ℚ] V := Φ ∘ₗ LinearMap.inr ℚ _ _
  have hab : ∀ u v, a u + b v = 0 → u = 0 ∧ v = 0 := by
    intro u v h
    have h1 : Φ (u, v) = 0 := by
      rw [← h]
      simp [a, b, ← map_add]
    have h2 := (map_eq_zero_iff Φ hΦ).1 h1
    simpa using h2
  obtain ⟨h, hh, h0⟩ := hN₁ (Fin N₁ → ℚ) (by simp) fun i =>
    ((MultilinearMap.compLinearMapₗ fun _ => a).compMultilinearMap
      (MultilinearMap.curryFinFinset (RingHom.id ℚ) ℚ V (S := ℚ) (s := i.1) rfl rfl T)
      ).compLinearMap fun _ => b
  let x₀ : Fin N₁ → ℚ := h fun _ => 1
  have hx₀ : x₀ ≠ 0 := fun hx => one_ne_zero (congrFun ((map_eq_zero_iff h hh).1 hx) 0)
  have hodd : ∀ i : ι, ∀ y : Fin N₀ → ℚ,
      T (i.1.piecewise (fun _ => b x₀) fun _ => a y) = 0 := by
    intro i y
    have h1 := congrArg (fun F => F fun _ => y) (h0 i fun _ => 1)
    rw [← MultilinearMap.curryFinFinset_apply_const (S := ℚ) rfl rfl]
    simpa using h1
  obtain ⟨g, hg, hg0⟩ := hN₀ (Fin N₀ → ℚ) (by simp) fun i =>
    (({ toFun := fun F => F fun _ => b x₀
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } :
        ((Fin (i.1ᶜ).card → V) →ₘₗ[ℚ] ℚ) →ₗ[ℚ] ℚ).compMultilinearMap
      (MultilinearMap.curryFinFinset (RingHom.id ℚ) ℚ V (S := ℚ) (s := i.1) rfl rfl T)
      ).compLinearMap fun _ => a
  have heven : ∀ i : ι, ∀ y : Fin M → ℚ,
      T (i.1.piecewise (fun _ => a (g y)) fun _ => b x₀) = 0 := by
    intro i y
    rw [← MultilinearMap.curryFinFinset_apply_const (S := ℚ) rfl rfl]
    exact hg0 i y
  refine ⟨b x₀, a ∘ₗ g, fun t y hty => ?_, fun t y => ?_⟩
  · have h1 := hab (g y) (t • x₀) (by rw [map_smul, add_comm]; exact hty)
    exact ⟨(smul_eq_zero.1 h1.2).resolve_right hx₀, (map_eq_zero_iff g hg).1 h1.1⟩
  · have hexp := T.map_add_univ (fun _ => t • b x₀) fun _ => a (g y)
    have hne : (Finset.univ : Finset (Fin d)) ≠ ∅ := by
      rw [Finset.ne_empty_iff_nonempty, ← Finset.card_pos]
      simpa using hd.pos
    rw [Finset.sum_eq_add (Finset.univ : Finset (Fin d)) ∅ hne ?_ (by simp) (by simp)] at hexp
    · rw [map_piecewise_smul_const] at hexp
      simpa [Pi.add_def] using hexp
    · rintro s - ⟨hs1, hs2⟩
      have hlt : s.card < d := by
        simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.2 hs1)
      have hpos : 0 < s.card := Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 hs2)
      rw [map_piecewise_smul_const]
      refine mul_eq_zero_of_right _ ?_
      rcases Nat.even_or_odd s.card with he | ho
      · have hc : (sᶜ).card = d - s.card := by simp [Finset.card_compl]
        have hso : Odd (sᶜ).card := by
          rw [hc]
          exact Nat.Odd.sub_even hlt.le hd he
        have h1 := heven ⟨sᶜ, hso, by omega⟩ y
        rwa [Finset.piecewise_compl] at h1
      · exact hodd ⟨s, ho, hlt⟩ (g y)

/-- If `SmallForms` holds in all odd degrees below the odd number `d`, then a form of degree `d` on
a space of large dimension is diagonal in `k` linearly independent vectors. -/
theorem exists_diagonal {d : ℕ} (hd : Odd d) (hsmall : ∀ k < d, Odd k → SmallForms k) (k : ℕ) :
    ∃ N : ℕ, ∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
      N ≤ finrank ℚ V → ∀ T : (Fin d → V) →ₘₗ[ℚ] ℚ,
        ∃ x : Fin k → V, (∀ t : Fin k → ℚ, ∑ i, t i • x i = 0 → t = 0) ∧
          ∀ t : Fin k → ℚ, T (fun _ => ∑ i, t i • x i) = ∑ i, t i ^ d * T (fun _ => x i) := by
  induction k with
  | zero =>
    refine ⟨0, fun V _ _ _ _ T => ⟨Fin.elim0, fun t _ => Subsingleton.elim _ _, fun t => ?_⟩⟩
    have : Nonempty (Fin d) := ⟨⟨0, hd.pos⟩⟩
    have h := T.map_zero
    simp only [Pi.zero_def] at h
    simp [h]
  | succ k ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨N, hN⟩ := exists_split hd hsmall M
    refine ⟨N, fun V _ _ _ hV T => ?_⟩
    obtain ⟨x, g, hind, hT⟩ := hN V hV T
    obtain ⟨z, hz, hTz⟩ := hM (Fin M → ℚ) (by simp) (T.compLinearMap fun _ => g)
    have hsum : ∀ t : Fin (k + 1) → ℚ, ∑ i, t i • (Fin.cons x (fun i => g (z i)) :
        Fin (k + 1) → V) i = t 0 • x + g (∑ i, t (Fin.succ i) • z i) := by
      intro t
      simp [Fin.sum_univ_succ]
    refine ⟨Fin.cons x fun i => g (z i), fun t ht => ?_, fun t => ?_⟩
    · rw [hsum] at ht
      obtain ⟨h0, h1⟩ := hind _ _ ht
      have h2 := hz _ h1
      ext i
      refine Fin.cases h0 (fun j => congrFun h2 j) i
    · rw [hsum, hT, Fin.sum_univ_succ]
      have h1 := hTz fun i => t i.succ
      simp only [MultilinearMap.compLinearMap_apply] at h1
      rw [h1]
      simp

end Birch

module

public import Birch.Defs

/-!
# A lower bound for the number of near zeros

Every zero of the diagonal form modulo `M` is lifted to many integer points where the form is small:
all coordinates but the first run through short progressions modulo `M`, and the first coordinate
runs through a progression next to the real zero determined by the others.
-/

@[expose] public section

open Finset

namespace Birch

/-- For odd `d` the equation `b x ^ d + c = 0` has a real root `x₀` with `|x₀| ≤ P / 2` if `c` is
small, and `b x ^ d + c` stays small on an interval of length proportional to `η P` from `x₀`. -/
theorem exists_interval (d : ℕ) (hd : Odd d) (b : ℝ) (hb : 1 ≤ |b|) (P : ℝ) (hP : 0 ≤ P)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (c : ℝ) (hc : |c| ≤ (P / 2) ^ d) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ≤ x₀ + 1 / (2 * d * |b|) * η * P →
      |x| ≤ P ∧ |b * x ^ d + c| ≤ η * P ^ d := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd.pos
  have hb0 : b ≠ 0 := by
    rintro rfl
    norm_num at hb
  have hcb : |-c / b| ≤ (P / 2) ^ d := by
    rw [abs_div, abs_neg]
    exact (div_le_self (abs_nonneg c) hb).trans hc
  have hmem : -c / b ∈ Set.Icc ((-(P / 2)) ^ d) ((P / 2) ^ d) := by
    rw [hd.neg_pow]
    exact abs_le.mp hcb
  obtain ⟨x₀, hx₀, hx₀d⟩ := intermediate_value_Icc (by linarith : -(P / 2) ≤ P / 2)
    (continuous_pow d).continuousOn hmem
  have hx₀d : x₀ ^ d = -c / b := hx₀d
  refine ⟨x₀, fun x h1 h2 => ?_⟩
  have hD : (2 : ℝ) ≤ 2 * d * |b| := by nlinarith
  have hηP : 0 ≤ η * P := by positivity
  have hr : 1 / (2 * d * |b|) * η * P ≤ P / 2 := by
    have h3 : 1 / (2 * d * |b|) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hD
    have h4 : η * P ≤ P := mul_le_of_le_one_left hP hη1
    nlinarith
  have hx : |x| ≤ P := abs_le.mpr ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
  refine ⟨hx, ?_⟩
  have hx₀P : |x₀| ≤ P := abs_le.mpr ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
  have e1 : b * x ^ d + c = b * (x ^ d - x₀ ^ d) := by
    rw [hx₀d]
    field_simp
    ring
  have h5 := abs_pow_sub_pow_le x x₀ d
  have h6 : max |x| |x₀| ^ (d - 1) ≤ P ^ (d - 1) :=
    pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg x)) (max_le hx hx₀P) _
  have h7 : |x - x₀| ≤ 1 / (2 * d * |b|) * η * P := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hPd : P ^ d = P * P ^ (d - 1) := (mul_pow_sub_one hd.pos.ne' P).symm
  have hbpos : 0 < |b| := by linarith
  calc |b * x ^ d + c| = |b| * |x ^ d - x₀ ^ d| := by rw [e1, abs_mul]
    _ ≤ |b| * (1 / (2 * d * |b|) * η * P * d * P ^ (d - 1)) := by
        gcongr
        exact h5.trans (by gcongr)
    _ = η * P ^ d / 2 := by
        rw [hPd]
        field_simp
    _ ≤ η * P ^ d := half_le_self (by positivity)

/-- If the form is at most `H` at all points whose last `k` coordinates `u` lie in `[0, M L₁)` and
whose first coordinate lies in an interval of length `M L₀` that depends on `u`, then every zero
modulo `M` gives `L₁ ^ k * L₀` near zeros. -/
theorem localCount_mul_le_nearZeros (d k M H P L₀ L₁ : ℕ) [NeZero M] (a : Fin (k + 1) → ℤ)
    (X : (Fin k → ℤ) → ℝ) (hL₁ : M * L₁ ≤ P)
    (hX : ∀ u : Fin k → ℤ, (∀ i, 0 ≤ u i ∧ u i ≤ M * L₁) → ∀ t : ℤ, X u ≤ t →
      (t : ℝ) ≤ X u + M * L₀ → |t| ≤ P ∧ |a 0 * t ^ d + ∑ i : Fin k, a i.succ * u i ^ d| ≤ H) :
    localCount a d M * (L₁ ^ k * L₀) ≤ nearZeros a d M H P := by
  classical
  have hM : 0 < M := Nat.pos_of_neZero M
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  let R := {r : Fin (k + 1) → ZMod M // ∑ i, (a i : ZMod M) * r i ^ d = 0}
  let U : R × (Fin k → Fin L₁) → Fin k → ℤ := fun p i =>
    ((p.1.1 i.succ).val : ℤ) + M * ((p.2 i : ℕ) : ℤ)
  let Z : R × (Fin k → Fin L₁) → ℤ := fun p =>
    ((p.1.1 0).val : ℤ) + M * ⌈(X (U p) - (p.1.1 0).val) / M⌉
  let F : (R × (Fin k → Fin L₁)) × Fin L₀ → Fin (k + 1) → ℤ := fun q =>
    Fin.cons (Z q.1 + M * ((q.2 : ℕ) : ℤ)) (U q.1)
  have hF0 : ∀ q, F q 0 = Z q.1 + M * ((q.2 : ℕ) : ℤ) := fun q => rfl
  have hFs : ∀ q i, F q (Fin.succ i) = U q.1 i := fun q i => rfl
  have hcast : ∀ q i, ((F q i : ℤ) : ZMod M) = q.1.1.1 i := by
    intro q i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [hF0]
      simp [Z]
    · rw [hFs]
      simp [U]
  have hU : ∀ p i, 0 ≤ U p i ∧ U p i ≤ M * L₁ := by
    intro p i
    have h1 : (p.1.1 i.succ).val < M := ZMod.val_lt _
    have h2 : ((p.2 i : ℕ)) + 1 ≤ L₁ := (p.2 i).2
    have h3 : (p.1.1 i.succ).val + M * (p.2 i : ℕ) ≤ M * L₁ := by nlinarith
    have h4 : ((p.1.1 i.succ).val : ℤ) + M * ((p.2 i : ℕ) : ℤ) ≤ M * L₁ := by exact_mod_cast h3
    exact ⟨by positivity, h4⟩
  have hinj : Function.Injective F := by
    intro q q' h
    have hr : q.1.1 = q'.1.1 := by
      apply Subtype.ext
      funext i
      rw [← hcast q i, ← hcast q' i, h]
    have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
    have hu : q.1.2 = q'.1.2 := by
      funext i
      have h1 := congrFun h i.succ
      rw [hFs, hFs] at h1
      simp only [U, hr] at h1
      have h2 := mul_left_cancel₀ hM' (add_left_cancel h1)
      exact Fin.ext (by exact_mod_cast h2)
    have hp : q.1 = q'.1 := Prod.ext hr hu
    have h1 := congrFun h 0
    rw [hF0, hF0, hp] at h1
    have h2 := mul_left_cancel₀ hM' (add_left_cancel h1)
    exact Prod.ext hp (Fin.ext (by exact_mod_cast h2))
  have hmem : ∀ q, F q ∈ {t ∈ box (k + 1) P | (M : ℤ) ∣ diag a d t ∧ |diag a d t| ≤ H} := by
    intro q
    have hle : X (U q.1) ≤ ((F q 0 : ℤ) : ℝ) ∧ ((F q 0 : ℤ) : ℝ) ≤ X (U q.1) + M * L₀ := by
      rw [hF0]
      simp only [Z]
      push_cast
      have h1 := Int.le_ceil ((X (U q.1) - (q.1.1.1 0).val) / M)
      have h2 := Int.ceil_lt_add_one ((X (U q.1) - (q.1.1.1 0).val) / M)
      rw [div_le_iff₀ hMR] at h1
      rw [← sub_lt_iff_lt_add, lt_div_iff₀ hMR] at h2
      have h3 : ((q.2 : ℕ) : ℝ) + 1 ≤ L₀ := by exact_mod_cast q.2.2
      have h4 : (0 : ℝ) ≤ (q.2 : ℕ) := by positivity
      constructor <;> nlinarith
    obtain ⟨h1, h2⟩ := hX (U q.1) (hU q.1) (F q 0) hle.1 hle.2
    have hdiag : diag a d (F q) = a 0 * F q 0 ^ d + ∑ i : Fin k, a i.succ * U q.1 i ^ d := by
      rw [diag, Fin.sum_univ_succ]
      rfl
    rw [Finset.mem_filter]
    refine ⟨?_, ?_, ?_⟩
    · rw [box, Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      refine Fin.cases ?_ (fun i => ?_) i
      · exact abs_le.mp h1
      · rw [hFs]
        have h3 := hU q.1 i
        have h4 : (M : ℤ) * L₁ ≤ P := by exact_mod_cast hL₁
        constructor <;> linarith
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, diag]
      push_cast
      simp only [hcast]
      exact q.1.1.2
    · rw [hdiag]
      exact h2
  have hcard := Finset.card_le_card_of_injOn (s := Finset.univ) F (fun q _ => hmem q)
    hinj.injOn
  calc localCount a d M * (L₁ ^ k * L₀)
      = Fintype.card ((R × (Fin k → Fin L₁)) × Fin L₀) := by
        simp only [localCount, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
          Fintype.card_fin, R, mul_assoc]
    _ ≤ nearZeros a d M H P := hcard

/-- `⌊x⌋₊ ≥ x / 2` for `x ≥ 1`. -/
theorem half_le_floor {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h1 := Nat.lt_floor_add_one x
  have h2 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast (Nat.one_le_floor_iff x).mpr hx
  linarith

/-- The bound for near zeros for a form in `k + 1` variables. -/
theorem exists_nearZeros_lower_succ (d : ℕ) (hd : Odd d) (k : ℕ) (a : Fin (k + 1) → ℤ)
    (ha : ∀ i, a i ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 1 ≤ M → ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ P₀ : ℕ, ∀ P ≥ P₀,
      c * localCount a d M * η * P ^ (k + 1) / M ^ (k + 1) ≤
        nearZeros a d M ⌊η * (P : ℝ) ^ d⌋₊ P := by
  set A : ℝ := ∑ i : Fin k, |(a i.succ : ℝ)| with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
  set κ : ℝ := 1 / (2 * (A + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by
    rw [hκ, div_le_one (by positivity)]
    linarith
  have hAκ : ∀ P : ℝ, 0 ≤ P → A * (κ * P) ^ d ≤ (P / 2) ^ d := by
    intro P hP
    have e1 : κ * P = P / 2 * (1 / (A + 1)) := by
      rw [hκ]
      field_simp
    have h1 : (1 / (A + 1)) ^ d ≤ 1 / (A + 1) :=
      pow_le_of_le_one (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
        hd.pos.ne'
    have h2 : A * (1 / (A + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    rw [e1, mul_pow]
    calc A * ((P / 2) ^ d * (1 / (A + 1)) ^ d) = (P / 2) ^ d * (A * (1 / (A + 1)) ^ d) := by ring
      _ ≤ (P / 2) ^ d * 1 := by
          gcongr
          exact (mul_le_mul_of_nonneg_left h1 hA0).trans h2
      _ = (P / 2) ^ d := mul_one _
  have hb : 1 ≤ |(a 0 : ℝ)| := by exact_mod_cast Int.one_le_abs (ha 0)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.pos
  set ρ : ℝ := 1 / (2 * d * |(a 0 : ℝ)|) with hρ
  have hρ0 : 0 < ρ := by positivity
  refine ⟨(κ / 2) ^ k * (ρ / 2), by positivity, fun M hM η hη hη1 => ?_⟩
  have : NeZero M := ⟨by omega⟩
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨⌈M / κ⌉₊ + ⌈M / (ρ * η)⌉₊, fun P hP => ?_⟩
  have hP1 : (M : ℝ) / κ ≤ P := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
  have hP2 : (M : ℝ) / (ρ * η) ≤ P := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
  rw [div_le_iff₀ (by positivity)] at hP1 hP2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  set L₁ : ℕ := ⌊κ * P / M⌋₊ with hL₁
  set L₀ : ℕ := ⌊ρ * η * P / M⌋₊ with hL₀
  have hl₁ : κ * P / M / 2 ≤ L₁ := half_le_floor ((one_le_div hMR).mpr (by linarith))
  have hl₀ : ρ * η * P / M / 2 ≤ L₀ := half_le_floor ((one_le_div hMR).mpr (by linarith))
  have hu₁ : (M : ℝ) * L₁ ≤ κ * P := by
    have := Nat.floor_le (show 0 ≤ κ * P / M by positivity)
    rw [le_div_iff₀ hMR] at this
    linarith
  have hu₀ : (M : ℝ) * L₀ ≤ ρ * η * P := by
    have := Nat.floor_le (show 0 ≤ ρ * η * P / M by positivity)
    rw [le_div_iff₀ hMR] at this
    linarith
  have hex : ∀ c : ℝ, ∃ x₀ : ℝ, |c| ≤ ((P : ℝ) / 2) ^ d → ∀ x : ℝ, x₀ ≤ x →
      x ≤ x₀ + ρ * η * P → |x| ≤ P ∧ |(a 0 : ℝ) * x ^ d + c| ≤ η * (P : ℝ) ^ d := by
    intro c
    by_cases hc : |c| ≤ ((P : ℝ) / 2) ^ d
    · obtain ⟨x₀, h⟩ := exists_interval d hd (a 0) hb P hP0 η hη hη1 c hc
      exact ⟨x₀, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose x₀ hx₀ using hex
  have hmain := localCount_mul_le_nearZeros d k M ⌊η * (P : ℝ) ^ d⌋₊ P L₀ L₁ a
    (fun u => x₀ (∑ i : Fin k, (a i.succ : ℝ) * (u i : ℝ) ^ d))
    (by
      have h : (M : ℝ) * L₁ ≤ P := hu₁.trans (mul_le_of_le_one_left hP0 hκ1)
      exact_mod_cast h)
    (by
      intro u hu t h1 h2
      have hc : |∑ i : Fin k, (a i.succ : ℝ) * (u i : ℝ) ^ d| ≤ ((P : ℝ) / 2) ^ d := by
        refine le_trans ?_ (hAκ P hP0)
        rw [hA, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul, abs_pow]
        have h3 : (0 : ℝ) ≤ u i := by exact_mod_cast (hu i).1
        have h4 : (u i : ℝ) ≤ M * L₁ := by exact_mod_cast (hu i).2
        have h5 : |(u i : ℝ)| ≤ κ * P := by
          rw [abs_of_nonneg h3]
          exact h4.trans hu₁
        gcongr
      obtain ⟨h3, h4⟩ := hx₀ _ hc t h1 (h2.trans (by gcongr))
      refine ⟨by exact_mod_cast h3, ?_⟩
      rw [Int.abs_eq_natAbs, Nat.cast_le]
      refine Nat.le_floor (le_trans (le_of_eq ?_) h4)
      rw [Nat.cast_natAbs]
      push_cast
      rfl)
  have hmain' : (localCount a d M : ℝ) * ((L₁ : ℝ) ^ k * L₀) ≤
      nearZeros a d M ⌊η * (P : ℝ) ^ d⌋₊ P := by exact_mod_cast hmain
  refine le_trans (le_trans (le_of_eq ?_) (show
    (localCount a d M : ℝ) * ((κ * P / M / 2) ^ k * (ρ * η * P / M / 2)) ≤ _ by gcongr)) hmain'
  rw [pow_succ, pow_succ, show κ * P / M / 2 = κ / 2 * P / M by ring,
    div_pow (κ / 2 * (P : ℝ)), mul_pow (κ / 2)]
  field_simp

end Birch

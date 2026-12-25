/-
Copyright 2026 Brett Kuprel. Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import OQP34B.Final
public import OQP34B.Dihedral
public import OQP34B.Multiplicity
public import OQP34B.Local

/-!
# Two binary settings: commuting operators give no more than tensor products

The two measurements of a party are two reflections. A state `ξ` of a strategy with commuting
operators is spread over finite paths, one path for each party: the point `k` of the product of the
paths carries the vector `W k ξ`, where `W k` is the product of the alternating words of length
`k i` in the reflections of party `i`. On the paths the reflections act as permutation matrices.
The new table differs from the old one only through the end points of the paths, and their share
goes to zero when the paths get longer. So the table is in the closure of $\mathcal C_q$, which is
$\mathcal C_q$.
-/

@[expose] public section

open scoped InnerProductSpace Topology

namespace OpenQuantumProblem34

namespace Commuting

open Dihedral Multiplicity

/-! ### Ordered products -/

/-- An ordered product of factors `f i * g i` is the product of the `f i` times the product of the
`g i`, if factors with different indices commute. -/
theorem prod_ofFn_mul {A : Type*} [Monoid A] : ∀ {n : ℕ} (f g : Fin n → A),
    (∀ i j, i ≠ j → Commute (f i) (g j)) →
    (List.ofFn fun i => f i * g i).prod = (List.ofFn f).prod * (List.ofFn g).prod
  | 0, _, _, _ => by simp
  | n + 1, f, g, h => by
    have ih := prod_ofFn_mul (fun i => f i.succ) (fun i => g i.succ)
      fun i j hij => h _ _ (Fin.succ_injective _ |>.ne hij)
    have hc : Commute (List.ofFn fun i => f i.succ).prod (g 0) := by
      refine Commute.list_prod_left _ _ fun y hy => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
      exact h _ _ (Fin.succ_ne_zero i)
    simp only [List.ofFn_succ, List.prod_cons]
    rw [ih, mul_assoc, mul_assoc, ← mul_assoc (g 0), ← hc.eq, mul_assoc]

/-- An ordered product of sums, multiplied out. -/
theorem prod_ofFn_sum {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} {J : Type*} [Fintype J]
    (c : Fin n → J → ℂ) (f : Fin n → J → A) :
    (List.ofFn fun i => ∑ l, c i l • f i l).prod =
      ∑ q : Fin n → J, (∏ i, c i (q i)) • (List.ofFn fun i => f i (q i)).prod := by
  have h := (MultilinearMap.mkPiAlgebraFin ℂ n A).map_sum fun i l => c i l • f i l
  simp only [MultilinearMap.mkPiAlgebraFin_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h' := (MultilinearMap.mkPiAlgebraFin ℂ n A).map_smul_univ (fun i => c i (q i))
    fun i => f i (q i)
  simpa only [MultilinearMap.mkPiAlgebraFin_apply, RingHom.id_apply] using h'

/-- An average of numbers in `[-1, 1]` is close to `t`, if most of the numbers are equal to `t`. -/
theorem abs_average_sub_le {J : Type*} [Fintype J] [Nonempty J] (f : J → ℝ) (t : ℝ)
    (hf : ∀ j, |f j| ≤ 1) (ht : |t| ≤ 1) (G : Finset J) (hG : ∀ j ∈ G, f j = t) :
    |(Fintype.card J : ℝ)⁻¹ * ∑ j, f j - t| ≤ 2 * (1 - (G.card : ℝ) / Fintype.card J) := by
  classical
  have hc : (0 : ℝ) < Fintype.card J := Nat.cast_pos.2 Fintype.card_pos
  have e : (Fintype.card J : ℝ)⁻¹ * ∑ j, f j - t =
      (Fintype.card J : ℝ)⁻¹ * ∑ j, (f j - t) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have h : |∑ j, (f j - t)| ≤ 2 * (Fintype.card J - G.card) := by
    calc |∑ j, (f j - t)| ≤ ∑ j, |f j - t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (2 - if j ∈ G then 2 else 0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs with hj
        · simp [hG j hj]
        · linarith [abs_sub (f j) t, hf j]
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hc)]
  calc _ ≤ (Fintype.card J : ℝ)⁻¹ * (2 * (Fintype.card J - G.card)) := by gcongr
    _ = _ := by field_simp

/-! ### One commuting strategy -/

section Strategy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The reflection of a two-outcome measurement. -/
def refl (E : Fin 2 → Fin 2 → H →L[ℂ] H) (x : Fin 2) : H →L[ℂ] H := E x 0 - E x 1

theorem refl_mem_unitary {E : Fin 2 → Fin 2 → H →L[ℂ] H} (h : IsProjectiveMeasurement E)
    (x : Fin 2) : refl E x ∈ unitary (H →L[ℂ] H) := by
  have h3 := h.2.2 x
  rw [Fin.sum_univ_two] at h3
  have e : refl E x = 2 * E x 0 - 1 := by
    rw [refl, ← h3, two_mul]
    abel
  rw [e]
  exact (h.1 x 0).two_mul_sub_one_mem_unitary

theorem refl_mul_self {E : Fin 2 → Fin 2 → H →L[ℂ] H} (h : IsProjectiveMeasurement E)
    (x : Fin 2) : refl E x * refl E x = 1 := by
  have h1 : star (refl E x) = refl E x := by
    rw [refl, star_sub, (h.1 x 0).isSelfAdjoint.star_eq, (h.1 x 1).isSelfAdjoint.star_eq]
  have h2 := Unitary.star_mul_self_of_mem (refl_mem_unitary h x)
  rwa [h1] at h2

/-- The projection of an outcome in terms of the reflection. -/
theorem half_refl {E : Fin 2 → Fin 2 → H →L[ℂ] H} (h : IsProjectiveMeasurement E) (x a : Fin 2) :
    (1 / 2 : ℂ) • (1 + sgn a • refl E x) = E x a := by
  have h3 := h.2.2 x
  rw [Fin.sum_univ_two] at h3
  rw [← h3, refl]
  fin_cases a <;> simp only [sgn, Fin.zero_eta, Fin.mk_one, ite_true, one_ne_zero, ite_false] <;>
    module

omit [CompleteSpace H] in
/-- An ordered product of operators of norm at most one has norm at most one. -/
theorem norm_prod_ofFn_le [Nontrivial H] {n : ℕ} (f : Fin n → H →L[ℂ] H) (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖(List.ofFn f).prod‖ ≤ 1 := by
  rw [← Submonoid.mem_unitClosedBall]
  refine Submonoid.list_prod_mem _ fun y hy => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
  exact Submonoid.mem_unitClosedBall.2 (hf i)

omit [CompleteSpace H] in
/-- A diagonal or off-diagonal matrix element of an operator of norm at most one. -/
theorem abs_re_inner_le (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) (u v : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |(⟪u, T v⟫_ℂ).re| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [hu, one_mul]
  exact (T.le_opNorm v).trans (by rw [hv, mul_one]; exact hT)

variable {n : ℕ} (E : Fin n → Fin 2 → Fin 2 → H →L[ℂ] H)

/-- The product of the alternating words of length `k i` in the reflections of party `i`. -/
def word (k : Fin n → ℕ) : H →L[ℂ] H := (List.ofFn fun i => walk (refl (E i)) (k i)).prod

/-- One row of the operators on the paths, applied to the words. -/
noncomputable def row (m : ℕ) (x a : Fin n → Fin 2) (k : Fin n → Fin (m + 2)) : H →L[ℂ] H :=
  (List.ofFn fun i => (1 / 2 : ℂ) • (walk (refl (E i)) (k i) +
    sgn (a i) • walk (refl (E i)) (partner m (x i) (k i)))).prod

variable {E}

theorem word_mem_unitary (hE : ∀ i, IsProjectiveMeasurement (E i)) (k : Fin n → ℕ) :
    word E k ∈ unitary (H →L[ℂ] H) := by
  refine Submonoid.list_prod_mem _ fun y hy => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
  exact walk_mem _ _ (refl_mem_unitary (hE i)) _

theorem norm_row_le [Nontrivial H] (hE : ∀ i, IsProjectiveMeasurement (E i)) (m : ℕ)
    (x a : Fin n → Fin 2) (k : Fin n → Fin (m + 2)) : ‖row E m x a k‖ ≤ 1 := by
  refine norm_prod_ofFn_le _ fun i => ?_
  have h (j : ℕ) : ‖walk (refl (E i)) j‖ ≤ 1 :=
    CStarRing.norm_le_one_of_mem_unitary (walk_mem _ _ (refl_mem_unitary (hE i)) j)
  have h1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [norm_smul, h1]
  have h2 := norm_add_le (walk (refl (E i)) (k i))
    (sgn (a i) • walk (refl (E i)) (partner m (x i) (k i)))
  rw [norm_smul, norm_sgn, one_mul] at h2
  linarith [h (k i), h (partner m (x i) (k i))]

omit [CompleteSpace H] in
/-- The row at `k`, written with the matrices of the permutations. -/
theorem row_eq_sum (m : ℕ) (x a : Fin n → Fin 2) (k : Fin n → Fin (m + 2)) :
    row E m x a k = ∑ q : Fin n → Fin (m + 2),
      (∏ i, meas m (x i) (a i) (k i) (q i)) • word E fun i => q i := by
  simp only [word]
  rw [row, ← prod_ofFn_sum (fun i l => meas m (x i) (a i) (k i) l)
    fun i l => walk (refl (E i)) (l : ℕ)]
  congr 2
  funext i
  exact (sum_meas_smul m (x i) (a i) (k i) fun l => walk (refl (E i)) (l : ℕ)).symm

/-- Away from the end points of the paths, the row is the word times the product of the given
projections. -/
theorem row_eq_mul (hE : ∀ i, IsProjectiveMeasurement (E i))
    (hc : ∀ i j, i ≠ j → ∀ x y a b, E i x a * E j y b = E j y b * E i x a) (m : ℕ)
    (x a : Fin n → Fin 2) (k : Fin n → Fin (m + 2)) (h0 : ∀ i, 0 < (k i).val)
    (h1 : ∀ i, (k i).val < m + 1) :
    row E m x a k = word E (fun i => k i) * (List.ofFn fun i => E i (x i) (a i)).prod := by
  rw [row, word, ← prod_ofFn_mul]
  · congr 2
    funext i
    rw [walk_partner _ m (x i) (refl_mul_self (hE i) _) (k i) (h0 i) (h1 i),
      ← half_refl (hE i) (x i) (a i), mul_smul_comm, mul_add, mul_one, mul_smul_comm]
  · intro i j hij
    exact walk_commute _ _ (fun y => (Commute.sub_left (hc i j hij _ _ _ _) (hc i j hij _ _ _ _))) _

omit [CompleteSpace H] in
/-- The table of the state `k ↦ W k ξ` on the paths, entry by entry. -/
theorem gramTable_word (m : ℕ) (ξ : H) (x a : Fin n → Fin 2) :
    gramTable (fun _ : Fin n => meas m) (fun k => word E (fun i => (k i).val) ξ) x a =
      ∑ k : Fin n → Fin (m + 2), (⟪word E (fun i => (k i).val) ξ, row E m x a k ξ⟫_ℂ).re := by
  rw [gramTable, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => congrArg Complex.re ?_
  rw [row_eq_sum, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  exact (inner_smul_right _ _ _).symm

/-- The normalised table on paths with `m + 2` points is close to the given table. -/
theorem abs_sub_le (hE : ∀ i, IsProjectiveMeasurement (E i))
    (hc : ∀ i j, i ≠ j → ∀ x y a b, E i x a * E j y b = E j y b * E i x a) (ξ : H) (hξ : ‖ξ‖ = 1)
    (m : ℕ) (x a : Fin n → Fin 2) :
    |((m + 2 : ℝ) ^ n)⁻¹ *
        gramTable (fun _ : Fin n => meas m) (fun k => word E (fun i => (k i).val) ξ) x a -
      bornTable E ξ x a| ≤ 2 * (1 - ((m : ℝ) / (m + 2)) ^ n) := by
  have : Nontrivial H := ⟨ξ, 0, fun h => by simp [h] at hξ⟩
  have hn (k : Fin n → ℕ) : ‖word E k ξ‖ = 1 := by
    rw [ContinuousLinearMap.norm_map_of_mem_unitary (word_mem_unitary hE k), hξ]
  have hcard : (Fintype.card (Fin n → Fin (m + 2)) : ℝ) = (m + 2 : ℝ) ^ n := by
    simp
  have h := abs_average_sub_le
    (fun k : Fin n → Fin (m + 2) => (⟪word E (fun i => (k i).val) ξ, row E m x a k ξ⟫_ℂ).re)
    (bornTable E ξ x a) (fun k => abs_re_inner_le _ (norm_row_le hE m x a k) _ _ (hn _) hξ)
    (abs_re_inner_le _ (norm_prod_ofFn_le _ fun i => ((hE i).1 _ _).norm_le) _ _ hξ hξ)
    (Fintype.piFinset fun _ => Finset.Ioo 0 (Fin.last (m + 1))) fun k hk => by
      rw [Fintype.mem_piFinset] at hk
      rw [row_eq_mul hE hc m x a k (fun i => (Finset.mem_Ioo.1 (hk i)).1)
        (fun i => (Finset.mem_Ioo.1 (hk i)).2), ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inner_map_map_of_mem_unitary (word_mem_unitary hE _)]
      rfl
  rw [gramTable_word]
  rw [hcard, Fintype.card_piFinset_const, Fin.card_Ioo] at h
  simpa [div_pow] using h

/-- The normalised table on the paths belongs to $\mathcal C_q$. -/
theorem path_mem_cq (hE : ∀ i, IsProjectiveMeasurement (E i)) (ξ : H) (hξ : ‖ξ‖ = 1) (m : ℕ) :
    ((m + 2 : ℝ) ^ n)⁻¹ •
        gramTable (fun _ : Fin n => meas m) (fun k => word E (fun i => (k i).val) ξ) ∈
      Cq (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2) := by
  have hs : ∑ k : Fin n → Fin (m + 2), ‖word E (fun i => (k i).val) ξ‖ ^ 2 = (m + 2 : ℝ) ^ n := by
    simp [ContinuousLinearMap.norm_map_of_mem_unitary (word_mem_unitary hE _), hξ]
  have hC : Convex ℝ (Cq (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2)) := by
    rw [cq_eq_iUnion_matTables]
    exact convex_iUnion_matTables n
  rw [← hs]
  refine smul_gramTable_mem _ (fun _ => isPM_meas m) _ (by rw [hs]; positivity) hC ?_
  rw [cq_eq_iUnion_matTables]
  exact Set.subset_iUnion₂_of_subset (fun _ => m + 2)
    (fun _ => Nat.le_add_left 1 (m + 1)) subset_rfl

end Strategy

end Commuting

/-- **Commuting operators.** For any number of parties with two binary settings each, projective
measurements with commuting operators on one Hilbert space of any dimension give exactly the tables
of finite-dimensional tensor-product strategies: $\mathcal C_{qc} = \mathcal C_q$. -/
theorem cqc_two_binary_settings_eq_cq (n : ℕ) :
    Cqc (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2) =
      Cq (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2) := by
  refine Set.Subset.antisymm ?_ (cq_subset_cqc n)
  rintro p ⟨H, _, _, _, E, ξ, hE, hc, hξ, rfl⟩
  refine (isClosed_cq n).mem_of_tendsto (b := Filter.atTop) ?_
    (Filter.Eventually.of_forall fun m : ℕ => Commuting.path_mem_cq hE ξ hξ m)
  refine tendsto_pi_nhds.2 fun x => tendsto_pi_nhds.2 fun a => ?_
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Filter.Tendsto (fun m : ℕ => 2 * (1 - ((m : ℝ) / (m + 2)) ^ n)) Filter.atTop
      (𝓝 0) := by
    have h := ((tendsto_natCast_div_add_atTop (2 : ℝ)).pow n).const_sub 1 |>.const_mul 2
    simpa using h
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun m => Commuting.abs_sub_le hE hc ξ hξ m x a) hlim

/-- **Bell inequalities.** For any number of parties with two binary settings each, every real
linear functional on tables has a largest value on $\mathcal C_{qc}$, and projective measurements on
a pure state of one qubit for each party attain it. -/
theorem exists_qubit_strategy_forall_le (n : ℕ)
    (f : Table (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2) →ₗ[ℝ] ℝ) :
    ∃ (E : Fin n → Fin 2 → Fin 2 →
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (ξ : JointSpace fun _ : Fin n => 2),
        (∀ i, IsProjectiveMeasurement (E i)) ∧ ‖ξ‖ = 1 ∧
        ∀ p ∈ Cqc (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2),
          f p ≤ f (bornTable (fun i x a => onParty i (E i x a)) ξ) := by
  have hhull : Cqc (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2) =
      convexHull ℝ (QubitTables n) := by
    rw [cqc_two_binary_settings_eq_cq, cq_eq_convexHull]
  have hne : (QubitTables n).Nonempty := by
    rw [← setOf_qubit_strategies_eq]
    refine ⟨_, fun _ _ a => if a = 0 then 1 else 0, EuclideanSpace.single (fun _ => 0) 1,
      fun _ => ⟨fun _ a => ?_, fun _ a b hab => ?_, fun _ => by simp⟩, by simp, rfl⟩
    · dsimp only
      split_ifs
      · exact .one _
      · exact .zero _
    · dsimp only
      split_ifs with h h'
      · exact absurd (h.trans h'.symm) hab
      all_goals simp
  obtain ⟨q, hq, hmax⟩ := (isCompact_qubitTables n).exists_isMaxOn hne
    f.continuous_of_finiteDimensional.continuousOn
  have hq' := hq
  rw [← setOf_qubit_strategies_eq] at hq'
  obtain ⟨E, ξ, hE, hξ, rfl⟩ := hq'
  refine ⟨E, ξ, hE, hξ, fun p hp => ?_⟩
  rw [hhull] at hp
  exact convexHull_min (fun r hr => hmax hr) (convex_halfSpace_le f.isLinear _) hp

end OpenQuantumProblem34

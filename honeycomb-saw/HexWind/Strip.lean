module

public import HexWind.StripCut

/-!
# Bridges and the divergence at `x_c`

A bridge of height `T` is a walk in the strip of the rows `0, …, T` that leaves through the top.
By the boundary identity every finite set of bridges has weighted count at most `1`.

The walks in the rows `y ≥ 0` have unbounded weighted counts at `x_c`. Suppose they were bounded by
`K`. As `L` grows, `A_T(L)` and `B_T(L)` increase and so `E_T(L)` decreases; the walks counted in
`E_T(L)` for different `L` are different, so `E_T(L) → 0`, and in the limit
`1 = B_T + cos(3π/8) A_T`. With `cut_bound` this gives `B_T ≤ B_{T+1} + c B_{T+1}²` with
`c = cos(3π/8) / x_c`. Since `B_0 ≥ x_c²`, induction gives `B_T ≥ min (B_0, 1/c) / (T + 1)`, and
bridges of different heights are different walks, so the harmonic series bounds the counts from
below, a contradiction.
-/

@[expose] public section

open Complex Real SelfAvoidingWalk Filter

open scoped Topology

namespace HexWind

private lemma cos38_pos : 0 < Real.cos (3 * π / 8) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [Real.pi_pos]

private lemma cos14_pos : 0 < Real.cos (π / 4) := by
  rw [Real.cos_pi_div_four]; positivity

private lemma wsum_nonneg (S : Finset (List (ℤ × ℤ))) : 0 ≤ ∑ w ∈ S, xc ^ nv w :=
  Finset.sum_nonneg fun _ _ => pow_nonneg xc_pos.le _

private lemma even_two_mul_add_two (n : ℕ) : Even (2 * n + 2) := ⟨n + 1, by ring⟩

private lemma bsum_le_one {T L : ℕ} (hL : Even L) (hL2 : 2 ≤ L) : bsum T L ≤ 1 := by
  have h := boundary_identity T L hL hL2
  have ha : 0 ≤ asum T L := wsum_nonneg _
  have he : 0 ≤ esum T L := wsum_nonneg _
  have h1 := mul_nonneg cos38_pos.le ha
  have h2 := mul_nonneg cos14_pos.le he
  linarith

private lemma asum_le {T L : ℕ} (hL : Even L) (hL2 : 2 ≤ L) :
    asum T L ≤ 1 / Real.cos (3 * π / 8) := by
  have h := boundary_identity T L hL hL2
  have h1 : 0 ≤ bsum T L := wsum_nonneg _
  have he : 0 ≤ esum T L := wsum_nonneg _
  have h2 := mul_nonneg cos14_pos.le he
  rw [le_div_iff₀ cos38_pos]
  linarith

private lemma walks_mono {T T' L L' : ℕ} (hT : T ≤ T') (hL : L ≤ L') :
    walks (trap T L) ⊆ walks (trap T' L') := by
  intro w hw
  refine mem_walks.2 ((mem_walks.1 hw).mono fun v hv => ?_)
  have hv' := mem_trap.1 (Finset.mem_coe.1 hv)
  rw [Finset.mem_coe, mem_trap]
  omega

private lemma isWalk_upper {T L : ℕ} {w : List (ℤ × ℤ)} (hw : w ∈ walks (trap T L)) :
    IsWalk {v : ℤ × ℤ | 0 ≤ v.2} w :=
  (mem_walks.1 hw).mono fun _ hv => (mem_trap.1 (Finset.mem_coe.1 hv)).1

/-- Every finite set of walks in a strip consists of walks in all large trapezoids. -/
private lemma exists_trap (T : ℕ) (S : Finset (List (ℤ × ℤ)))
    (hS : ∀ w ∈ S, IsWalk (strip T) w) :
    ∃ M : ℕ, ∀ n, M ≤ n → ∀ w ∈ S, IsWalk (trap T (2 * n + 2) : Set (ℤ × ℤ)) w := by
  refine ⟨(S.biUnion fun w => w.toFinset).sup fun v => v.1.natAbs + v.2.natAbs,
    fun n hn w hw => ?_⟩
  have h := hS w hw
  refine ⟨h.start, h.chain, h.noRev, h.nodup, fun v hv => ?_⟩
  have hvs := h.mem v hv
  have hvw : v ∈ w := List.mem_of_mem_tail (List.mem_of_mem_dropLast hv)
  have hle : v.1.natAbs + v.2.natAbs ≤
      (S.biUnion fun w => w.toFinset).sup fun v => v.1.natAbs + v.2.natAbs :=
    Finset.le_sup (f := fun v : ℤ × ℤ => v.1.natAbs + v.2.natAbs)
      (Finset.mem_biUnion.2 ⟨w, hw, List.mem_toFinset.2 hvw⟩)
  have h1 : 0 ≤ v.2 := hvs.1
  have h2 : v.2 ≤ T := hvs.2
  rw [Finset.mem_coe, mem_trap]
  omega

/-- Every finite set of bridges of height `T` has weighted count at most `1`. -/
theorem bridge_sum_le_one (T : ℕ) (S : Finset (List (ℤ × ℤ)))
    (hS : ∀ w ∈ S, IsWalk (strip T) w ∧ (endB w).2 = T + 1) : ∑ w ∈ S, xc ^ nv w ≤ 1 := by
  obtain ⟨M, hM⟩ := exists_trap T S (fun w hw => (hS w hw).1)
  have hsub : S ⊆ (walks (trap T (2 * M + 2))).filter (fun w => (endB w).2 = T + 1) := by
    intro w hw
    rw [Finset.mem_filter, mem_walks]
    exact ⟨hM M le_rfl w hw, (hS w hw).2⟩
  calc ∑ w ∈ S, xc ^ nv w ≤ bsum T (2 * M + 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg xc_pos.le _
    _ ≤ 1 := bsum_le_one (even_two_mul_add_two M) (by omega)

/-! ### The divergence -/

private noncomputable def eset (T L : ℕ) : Finset (List (ℤ × ℤ)) :=
  (walks (trap T L)).filter (fun w => 0 ≤ (endB w).2 ∧ (endB w).2 ≤ T ∧ endB w ∉ trap T L)

private noncomputable def bset (T L : ℕ) : Finset (List (ℤ × ℤ)) :=
  (walks (trap T L)).filter (fun w => (endB w).2 = T + 1)

private lemma bsum_mono (T : ℕ) : Monotone fun n : ℕ => bsum T (2 * n + 2) := by
  intro n n' h
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (walks_mono le_rfl (by omega)))
    fun _ _ _ => pow_nonneg xc_pos.le _

private lemma asum_mono (T : ℕ) : Monotone fun n : ℕ => asum T (2 * n + 2) := by
  intro n n' h
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (walks_mono le_rfl (by omega)))
    fun _ _ _ => pow_nonneg xc_pos.le _

private lemma esum_anti (T : ℕ) : Antitone fun n : ℕ => esum T (2 * n + 2) := by
  intro n n' h
  have e1 := boundary_identity T (2 * n + 2) (even_two_mul_add_two n) (by omega)
  have e2 := boundary_identity T (2 * n' + 2) (even_two_mul_add_two n') (by omega)
  have hb := bsum_mono T h
  have ha := mul_le_mul_of_nonneg_left (asum_mono T h) cos38_pos.le
  simp only at hb ha
  refine le_of_mul_le_mul_left ?_ cos14_pos
  linarith

/-- A walk that leaves a trapezoid sideways ends inside every wider trapezoid. -/
private lemma endB_mem_trap {T n n' : ℕ} {w : List (ℤ × ℤ)} (hw : w ∈ eset T (2 * n + 2))
    (hnn : n < n') : endB w ∈ trap T (2 * n' + 2) := by
  obtain ⟨hw1, h0, hT, hnot⟩ := Finset.mem_filter.1 hw
  have hwk := mem_walks.1 hw1
  have h2 := hwk.two_le_length
  by_cases hm : nv w = 0
  · exfalso
    apply hnot
    have hB : endB w = v₁ := by rw [endB_eq_wseq h2, hm, zero_add, hwk.wseq_one]
    rw [hB, mem_trap]
    simp only [v₁]
    omega
  · have hA : endA w ∈ trap T (2 * n + 2) := by
      rw [endA_eq_wseq h2]; exact hwk.wseq_mem (by omega) le_rfl
    have hadj : hexagonalLattice.Adj (endA w) (endB w) := by
      rw [endA_eq_wseq h2, endB_eq_wseq h2]; exact hwk.adj (by unfold nv; omega)
    rw [hexagonalLattice_adj_iff] at hadj
    rw [mem_trap] at hA ⊢
    rcases hadj with h | h | ⟨-, h⟩ | ⟨-, h⟩ <;> simp only [h] at h0 hT ⊢ <;> omega

section Contra

variable {K : ℝ}
  (hK : ∀ S : Finset (List (ℤ × ℤ)), (∀ w ∈ S, IsWalk {v : ℤ × ℤ | 0 ≤ v.2} w) →
    ∑ w ∈ S, xc ^ nv w < K)

include hK in
private lemma sum_biUnion_lt {ι : Type} [DecidableEq ι] (s : Finset ι)
    (F : ι → Finset (List (ℤ × ℤ))) (hF : ∀ i ∈ s, ∀ w ∈ F i, IsWalk {v : ℤ × ℤ | 0 ≤ v.2} w)
    (hdisj : (s : Set ι).PairwiseDisjoint F) : ∑ i ∈ s, ∑ w ∈ F i, xc ^ nv w < K := by
  rw [← Finset.sum_biUnion hdisj]
  apply hK
  intro w hw
  obtain ⟨i, hi, hw⟩ := Finset.mem_biUnion.1 hw
  exact hF i hi w hw

include hK in
private lemma esum_le (T n : ℕ) : esum T (2 * n + 2) ≤ K * (1 / ((n : ℝ) + 1)) := by
  have hlt : ∑ k ∈ Finset.range (n + 1), esum T (2 * k + 2) < K := by
    refine sum_biUnion_lt hK _ (fun k => eset T (2 * k + 2))
      (fun k _ w hw => isWalk_upper (Finset.mem_filter.1 hw).1) ?_
    intro k _ k' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w h1 h2
    rcases lt_or_gt_of_ne hne with h | h
    · exact (Finset.mem_filter.1 h2).2.2.2 (endB_mem_trap h1 h)
    · exact (Finset.mem_filter.1 h1).2.2.2 (endB_mem_trap h2 h)
  have hle : ∑ k ∈ Finset.range (n + 1), esum T (2 * n + 2) ≤
      ∑ k ∈ Finset.range (n + 1), esum T (2 * k + 2) :=
    Finset.sum_le_sum fun k hk => esum_anti T (by simpa [Nat.lt_succ_iff] using hk)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [mul_one_div, le_div_iff₀ hpos]
  push_cast at hle
  linarith

include hK in
private lemma esum_tendsto (T : ℕ) :
    Tendsto (fun n : ℕ => esum T (2 * n + 2)) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K
  rw [mul_zero] at h
  exact squeeze_zero (fun n => wsum_nonneg _) (esum_le hK T) h

end Contra

private lemma bddAbove_bsum (T : ℕ) : BddAbove (Set.range fun n : ℕ => bsum T (2 * n + 2)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact bsum_le_one (even_two_mul_add_two n) (by omega)

private lemma bddAbove_asum (T : ℕ) : BddAbove (Set.range fun n : ℕ => asum T (2 * n + 2)) := by
  refine ⟨1 / Real.cos (3 * π / 8), ?_⟩
  rintro _ ⟨n, rfl⟩
  exact asum_le (even_two_mul_add_two n) (by omega)

/-- The limit of the bridge counts of height `T`. -/
private noncomputable def Bs (T : ℕ) : ℝ := ⨆ n : ℕ, bsum T (2 * n + 2)

/-- The limit of the counts of the walks that leave through the bottom. -/
private noncomputable def As (T : ℕ) : ℝ := ⨆ n : ℕ, asum T (2 * n + 2)

private lemma bsum_le_Bs (T n : ℕ) : bsum T (2 * n + 2) ≤ Bs T :=
  le_ciSup (bddAbove_bsum T) n

private lemma Bs_nonneg (T : ℕ) : 0 ≤ Bs T :=
  le_trans (wsum_nonneg _) (bsum_le_Bs T 0)

private lemma bsum_tendsto (T : ℕ) :
    Tendsto (fun n : ℕ => bsum T (2 * n + 2)) atTop (𝓝 (Bs T)) :=
  tendsto_atTop_ciSup (bsum_mono T) (bddAbove_bsum T)

private lemma asum_tendsto (T : ℕ) :
    Tendsto (fun n : ℕ => asum T (2 * n + 2)) atTop (𝓝 (As T)) :=
  tendsto_atTop_ciSup (asum_mono T) (bddAbove_asum T)

/-- In the limit the boundary identity loses its side term. -/
private lemma Bs_add_As {K : ℝ}
    (hK : ∀ S : Finset (List (ℤ × ℤ)), (∀ w ∈ S, IsWalk {v : ℤ × ℤ | 0 ≤ v.2} w) →
      ∑ w ∈ S, xc ^ nv w < K) (T : ℕ) :
    Bs T + Real.cos (3 * π / 8) * As T = 1 := by
  have h1 := ((bsum_tendsto T).add ((asum_tendsto T).const_mul (Real.cos (3 * π / 8)))).add
    ((esum_tendsto hK T).const_mul (Real.cos (π / 4)))
  have h2 := h1.congr fun n => boundary_identity T (2 * n + 2) (even_two_mul_add_two n) (by omega)
  have := tendsto_nhds_unique h2 tendsto_const_nhds
  linarith

private lemma bridges_le_Bs (T : ℕ) (S : Finset (List (ℤ × ℤ)))
    (hS : ∀ w ∈ S, IsWalk (strip T) w ∧ (endB w).2 = T + 1) : ∑ w ∈ S, xc ^ nv w ≤ Bs T := by
  obtain ⟨M, hM⟩ := exists_trap T S (fun w hw => (hS w hw).1)
  have hsub : S ⊆ bset T (2 * M + 2) := by
    intro w hw
    rw [bset, Finset.mem_filter, mem_walks]
    exact ⟨hM M le_rfl w hw, (hS w hw).2⟩
  calc ∑ w ∈ S, xc ^ nv w ≤ bsum T (2 * M + 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg xc_pos.le _
    _ ≤ Bs T := bsum_le_Bs T M

private lemma Bs_succ {K : ℝ}
    (hK : ∀ S : Finset (List (ℤ × ℤ)), (∀ w ∈ S, IsWalk {v : ℤ × ℤ | 0 ≤ v.2} w) →
      ∑ w ∈ S, xc ^ nv w < K) (T : ℕ) :
    Bs T ≤ Bs (T + 1) + Real.cos (3 * π / 8) / xc * Bs (T + 1) ^ 2 := by
  have hcut : ∀ n : ℕ, asum (T + 1) (2 * n + 2) - asum T (2 * n + 2) ≤ Bs (T + 1) ^ 2 / xc :=
    fun n => cut_bound T _ (even_two_mul_add_two n) (by omega) (Bs (T + 1)) fun S hS =>
      bridges_le_Bs (T + 1) S fun w hw =>
        ⟨(hS w hw).1, by rw [(hS w hw).2]; push_cast; ring⟩
  have hA : As (T + 1) ≤ As T + Bs (T + 1) ^ 2 / xc := by
    refine ciSup_le fun n => ?_
    have h1 := hcut n
    have h2 : asum T (2 * n + 2) ≤ As T := le_ciSup (bddAbove_asum T) n
    linarith
  have hA' := mul_le_mul_of_nonneg_left hA cos38_pos.le
  have e1 := Bs_add_As hK T
  have e2 := Bs_add_As hK (T + 1)
  have e3 : Real.cos (3 * π / 8) * (As T + Bs (T + 1) ^ 2 / xc) =
      Real.cos (3 * π / 8) * As T + Real.cos (3 * π / 8) / xc * Bs (T + 1) ^ 2 := by ring
  linarith

/-- The bridge `[v₀, v₁, (2, 0), (2, 1)]`. -/
private lemma Bs_zero : xc ^ 2 ≤ Bs 0 := by
  have hw : IsWalk (trap 0 (2 * 0 + 2) : Set (ℤ × ℤ)) [v₀, v₁, (2, 0), (2, 1)] := by
    refine ⟨⟨[(2, 0), (2, 1)], rfl⟩, ?_, ?_, ?_, ?_⟩
    · simp [List.isChain_cons_cons, hexagonalLattice_adj_iff, v₀, v₁]
    · intro k hk
      have hk2 : k < 2 := by simp at hk; omega
      interval_cases k <;> simp [wseq, v₀, v₁]
    · simp [verts, v₁]
    · intro v hv
      simp only [verts, List.tail_cons, List.dropLast_cons_cons, List.dropLast_singleton,
        List.mem_cons, List.not_mem_nil, or_false] at hv
      rw [Finset.mem_coe, mem_trap]
      rcases hv with rfl | rfl <;> simp [v₁]
  have hmem : [v₀, v₁, (2, 0), (2, 1)] ∈ bset 0 (2 * 0 + 2) := by
    rw [bset, Finset.mem_filter, mem_walks]
    exact ⟨hw, by simp [endB, wseq]⟩
  have h := Finset.single_le_sum (f := fun w => xc ^ nv w)
    (fun _ _ => pow_nonneg xc_pos.le _) hmem
  exact le_trans h (bsum_le_Bs 0 0)

private lemma step_real {C β s y b : ℝ} (hC : 0 < C) (hCβ : C * β ≤ 1) (hs : 2 ≤ s)
    (hy : 0 ≤ y) (h : b ≤ y + C * y ^ 2) (hb : β / (s - 1) ≤ b) : β / s ≤ y := by
  by_contra hlt
  push Not at hlt
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have h1 : y * s < β := by rwa [lt_div_iff₀ hs0] at hlt
  have h2 : β ≤ b * (s - 1) := by rwa [div_le_iff₀ hs1] at hb
  have h3 : C * (y * s) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left h1.le hC.le) hCβ
  have h4 : (y + C * y ^ 2) * s ^ 2 < β * (s + 1) := by
    have e : (y + C * y ^ 2) * s ^ 2 = (y * s) * (s + C * (y * s)) := by ring
    rw [e]
    calc (y * s) * (s + C * (y * s)) ≤ (y * s) * (s + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ < β * (s + 1) := mul_lt_mul_of_pos_right h1 (by linarith)
  have h5 : β * s ^ 2 ≤ b * (s - 1) * s ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
  have h6 : b * (s - 1) * s ^ 2 ≤ (y + C * y ^ 2) * s ^ 2 * (s - 1) :=
    calc b * (s - 1) * s ^ 2 = b * (s ^ 2 * (s - 1)) := by ring
      _ ≤ (y + C * y ^ 2) * (s ^ 2 * (s - 1)) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = (y + C * y ^ 2) * s ^ 2 * (s - 1) := by ring
  have h7 : (y + C * y ^ 2) * s ^ 2 * (s - 1) < β * (s + 1) * (s - 1) :=
    mul_lt_mul_of_pos_right h4 hs1
  have e8 : β * (s + 1) * (s - 1) = β * s ^ 2 - β := by ring
  have hβ : 0 < β := by
    by_contra hβ
    push Not at hβ
    have : β / s ≤ 0 := div_nonpos_of_nonpos_of_nonneg hβ hs0.le
    linarith
  linarith

/-- The walks in the rows `y ≥ 0` have unbounded weighted counts at `x_c`. -/
theorem walks_unbounded (K : ℝ) : ∃ S : Finset (List (ℤ × ℤ)),
    (∀ w ∈ S, IsWalk {v | 0 ≤ v.2} w) ∧ K ≤ ∑ w ∈ S, xc ^ nv w := by
  by_contra hK
  push Not at hK
  set C := Real.cos (3 * π / 8) / xc with hC
  have hC0 : 0 < C := div_pos cos38_pos xc_pos
  set β := min (xc ^ 2) (1 / C) with hβ
  have hβ0 : 0 < β := lt_min (pow_pos xc_pos 2) (by positivity)
  have hCβ : C * β ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC0.le)
      (le_of_eq (mul_one_div_cancel hC0.ne'))
  have hlow : ∀ T : ℕ, β / ((T : ℝ) + 1) ≤ Bs T := by
    intro T
    induction T with
    | zero =>
      simp only [Nat.cast_zero, zero_add, div_one]
      exact le_trans (min_le_left _ _) Bs_zero
    | succ T ih =>
      push_cast
      refine step_real hC0 hCβ (by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)])
        (Bs_nonneg (T + 1)) (Bs_succ hK T) ?_
      rw [show (T : ℝ) + 1 + 1 - 1 = T + 1 by ring]
      exact ih
  obtain ⟨M, hM⟩ :=
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_ge_atTop ((K + 1) / β)).exists
  have hsumB : K < ∑ T ∈ Finset.range M, Bs T := by
    have h1 : ∑ T ∈ Finset.range M, β / ((T : ℝ) + 1) ≤ ∑ T ∈ Finset.range M, Bs T :=
      Finset.sum_le_sum fun T _ => hlow T
    have h2 : ∑ T ∈ Finset.range M, β / ((T : ℝ) + 1) =
        β * ∑ T ∈ Finset.range M, 1 / ((T : ℝ) + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun T _ => by ring
    have h3 : K + 1 ≤ β * ∑ T ∈ Finset.range M, 1 / ((T : ℝ) + 1) := by
      rw [div_le_iff₀ hβ0] at hM
      linarith
    linarith
  have hlim : Tendsto (fun n : ℕ => ∑ T ∈ Finset.range M, bsum T (2 * n + 2)) atTop
      (𝓝 (∑ T ∈ Finset.range M, Bs T)) :=
    tendsto_finsetSum _ fun T _ => bsum_tendsto T
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hsumB)).exists
  have hlt : ∑ T ∈ Finset.range M, bsum T (2 * n + 2) < K := by
    refine sum_biUnion_lt hK _ (fun T => bset T (2 * n + 2))
      (fun T _ w hw => isWalk_upper (Finset.mem_filter.1 hw).1) ?_
    intro T _ T' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w h1 h2
    have e1 := (Finset.mem_filter.1 h1).2
    have e2 := (Finset.mem_filter.1 h2).2
    apply hne
    rw [e1] at e2
    exact_mod_cast (add_right_cancel e2 : (T : ℤ) = T')
  exact absurd hn (not_lt.2 hlt.le)

end HexWind

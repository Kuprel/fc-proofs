module

public import HexWind.Walk

/-!
# The vertex relation

Let `D` be a finite set of vertices in the rows `y ≥ 0`, so that `v₀ ∉ D`. For each vertex `v ∈ D`,
the walks in `D` whose last edge contains `v` satisfy
`∑ (end point of w - v) · x_c ^ m · e^{-i σ W(w)} = 0` (Duminil-Copin and Smirnov).

The walks fall into triples and pairs.
* A walk that ends just before `v` without having visited it, together with its two extensions
  through `v`. The three terms cancel because `2 x_c cos(π/8) = 1` and `σ = 5/8`.
* A walk that ends just before `v` after visiting it, as `w j`, together with `flip w j`, which goes
  around the same loop the other way (`wturn_flip`). The two terms cancel because `σ = 5/8`.
-/

@[expose] public section

open Complex Real SelfAvoidingWalk

namespace HexWind

/-! ### Algebra -/

private lemma mid_eq' (x y : ℂ) : midpoint ℝ x y = (x + y) / 2 := by
  rw [midpoint_eq_smul_add, Complex.real_smul]
  simp [invOf_eq_inv]
  ring

private lemma eq_exp_arg {p u : ℂ} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) :
    u = p * Complex.exp (((arg (u / p) : ℝ) : ℂ) * I) := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have h := Complex.norm_mul_exp_arg_mul_I (u / p)
  rw [norm_div, hp, hu, div_one, Complex.ofReal_one, one_mul] at h
  rw [h]
  field_simp

private lemma key_xc : (xc : ℂ) * (Complex.exp (((π / 8 : ℝ) : ℂ) * I) +
    Complex.exp (-((π / 8 : ℝ) : ℂ) * I)) = 1 := by
  rw [← Complex.two_cos, ← Complex.ofReal_cos]
  have h2 : (2 : ℂ) * (xc : ℂ) * ((Real.cos (π / 8) : ℝ) : ℂ) = 1 := by
    exact_mod_cast two_mul_xc_mul_cos
  linear_combination h2

private lemma triple_core (P V C E : ℂ) (W : ℝ) (m : ℕ)
    (eC : C - V = (V - P) * Complex.exp (((π / 3 : ℝ) : ℂ) * I))
    (eE : E - V = (V - P) * Complex.exp (((-(π / 3) : ℝ) : ℂ) * I)) :
    ((P + V) / 2 - V) * ((xc : ℂ) ^ m * Complex.exp (-((5 / 8 * W : ℝ) : ℂ) * I)) +
      (((V + C) / 2 - V) * ((xc : ℂ) ^ (m + 1) *
          Complex.exp (-((5 / 8 * (W + π / 3) : ℝ) : ℂ) * I)) +
        ((V + E) / 2 - V) * ((xc : ℂ) ^ (m + 1) *
          Complex.exp (-((5 / 8 * (W + -(π / 3)) : ℝ) : ℂ) * I))) = 0 := by
  have hc : Complex.exp (((π / 3 : ℝ) : ℂ) * I) *
      Complex.exp (-((5 / 8 * (W + π / 3) : ℝ) : ℂ) * I) =
      Complex.exp (-((5 / 8 * W : ℝ) : ℂ) * I) * Complex.exp (((π / 8 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have he : Complex.exp (((-(π / 3) : ℝ) : ℂ) * I) *
      Complex.exp (-((5 / 8 * (W + -(π / 3)) : ℝ) : ℂ) * I) =
      Complex.exp (-((5 / 8 * W : ℝ) : ℂ) * I) * Complex.exp (-((π / 8 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination
    ((xc : ℂ) ^ (m + 1) * Complex.exp (-((5 / 8 * (W + π / 3) : ℝ) : ℂ) * I) / 2) * eC +
    ((xc : ℂ) ^ (m + 1) * Complex.exp (-((5 / 8 * (W + -(π / 3)) : ℝ) : ℂ) * I) / 2) * eE +
    ((V - P) * (xc : ℂ) ^ (m + 1) / 2) * hc + ((V - P) * (xc : ℂ) ^ (m + 1) / 2) * he +
    ((V - P) / 2 * (xc : ℂ) ^ m * Complex.exp (-((5 / 8 * W : ℝ) : ℂ) * I)) * key_xc

private lemma triple_alg {P V C E : ℂ} (hPV : ‖V - P‖ = 1) (hC : ‖C - V‖ = 1)
    (hE : ‖E - V‖ = 1) (hCE : C ≠ E)
    (hθC : arg ((C - V) / (V - P)) = π / 3 ∨ arg ((C - V) / (V - P)) = -(π / 3))
    (hθE : arg ((E - V) / (V - P)) = π / 3 ∨ arg ((E - V) / (V - P)) = -(π / 3))
    (W : ℝ) (m : ℕ) :
    (midpoint ℝ P V - V) * ((xc : ℂ) ^ m * Complex.exp (-((5 / 8 * W : ℝ) : ℂ) * I)) +
      ((midpoint ℝ V C - V) * ((xc : ℂ) ^ (m + 1) *
          Complex.exp (-((5 / 8 * (W + arg ((C - V) / (V - P)))  : ℝ) : ℂ) * I)) +
        (midpoint ℝ V E - V) * ((xc : ℂ) ^ (m + 1) *
          Complex.exp (-((5 / 8 * (W + arg ((E - V) / (V - P))) : ℝ) : ℂ) * I))) = 0 := by
  have eC := eq_exp_arg hPV hC
  have eE := eq_exp_arg hPV hE
  generalize arg ((C - V) / (V - P)) = θc at eC hθC ⊢
  generalize arg ((E - V) / (V - P)) = θe at eE hθE ⊢
  simp only [mid_eq']
  rcases hθC with rfl | rfl <;> rcases hθE with rfl | rfl
  · exact absurd (by linear_combination eC - eE : C = E) hCE
  · exact triple_core P V C E W m eC eE
  · linear_combination triple_core P V E C W m eE eC
  · exact absurd (by linear_combination eC - eE : C = E) hCE

private lemma pair_core (Q V N A : ℂ) (W : ℝ) (m : ℕ)
    (eN : N - V = (V - Q) * Complex.exp (((π / 3 : ℝ) : ℂ) * I))
    (eA : A - V = (V - Q) * Complex.exp (((-(π / 3) : ℝ) : ℂ) * I)) :
    ((A + V) / 2 - V) * ((xc : ℂ) ^ m * Complex.exp (-((5 / 8 * W : ℝ) : ℂ) * I)) +
      ((N + V) / 2 - V) * ((xc : ℂ) ^ m *
        Complex.exp (-((5 / 8 * (W + 4 * (π / 3) - 4 * -(π / 3)) : ℝ) : ℂ) * I)) = 0 := by
  have h1 : Complex.exp (((π / 3 : ℝ) : ℂ) * I) *
      Complex.exp (-((5 / 8 * (W + 4 * (π / 3) - 4 * -(π / 3)) : ℝ) : ℂ) * I) =
      Complex.exp (-((5 / 8 * W : ℝ) : ℂ) * I) * Complex.exp (((-(π / 3) : ℝ) : ℂ) * I) *
        Complex.exp (-(↑π * I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [Complex.exp_neg_pi_mul_I] at h1
  linear_combination
    ((xc : ℂ) ^ m * Complex.exp (-((5 / 8 * W : ℝ) : ℂ) * I) / 2) * eA +
    ((xc : ℂ) ^ m * Complex.exp (-((5 / 8 * (W + 4 * (π / 3) - 4 * -(π / 3)) : ℝ) : ℂ) * I) / 2)
      * eN + ((V - Q) * (xc : ℂ) ^ m / 2) * h1

private lemma pair_alg {Q V N A : ℂ} (hQV : ‖V - Q‖ = 1) (hN : ‖N - V‖ = 1)
    (hA : ‖A - V‖ = 1) (hNA : N ≠ A)
    (hα : arg ((N - V) / (V - Q)) = π / 3 ∨ arg ((N - V) / (V - Q)) = -(π / 3))
    (hβ : arg ((A - V) / (V - Q)) = π / 3 ∨ arg ((A - V) / (V - Q)) = -(π / 3))
    {W W' : ℝ} (hW : W' - W = 4 * arg ((N - V) / (V - Q)) - 4 * arg ((A - V) / (V - Q)))
    (m : ℕ) :
    (midpoint ℝ A V - V) * ((xc : ℂ) ^ m * Complex.exp (-((5 / 8 * W : ℝ) : ℂ) * I)) +
      (midpoint ℝ N V - V) * ((xc : ℂ) ^ m * Complex.exp (-((5 / 8 * W' : ℝ) : ℂ) * I)) = 0 := by
  have eN := eq_exp_arg hQV hN
  have eA := eq_exp_arg hQV hA
  generalize arg ((N - V) / (V - Q)) = α at eN hα hW
  generalize arg ((A - V) / (V - Q)) = β at eA hβ hW
  simp only [mid_eq']
  rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
  · exact absurd (by linear_combination eN - eA : N = A) hNA
  · obtain rfl : W' = W + 4 * (π / 3) - 4 * -(π / 3) := by linarith
    exact pair_core Q V N A W m eN eA
  · obtain rfl : W = W' + 4 * (π / 3) - 4 * -(π / 3) := by linarith
    linear_combination pair_core Q V A N W' m eA eN
  · exact absurd (by linear_combination eN - eA : N = A) hNA

/-! ### Neighbours and list bookkeeping -/

private def nb3 (v : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(v.1 + 1, v.2), (v.1 - 1, v.2), if Even (v.1 + v.2) then (v.1, v.2 + 1) else (v.1, v.2 - 1)}

private lemma mem_nb3 {v u : ℤ × ℤ} : u ∈ nb3 v ↔ hexagonalLattice.Adj v u := by
  rw [hexagonalLattice_adj_iff, nb3]
  split_ifs with h <;> simp [h]

private lemma card_nb3 (v : ℤ × ℤ) : (nb3 v).card = 3 := by
  rw [nb3, Finset.card_eq_three]
  refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;> (try split_ifs) <;>
    simp only [ne_eq, Prod.mk.injEq, not_and] <;> omega

private lemma adj_endA_endB {D : Set (ℤ × ℤ)} {w : List (ℤ × ℤ)} (hw : IsWalk D w) :
    hexagonalLattice.Adj (endA w) (endB w) := by
  have h2 := hw.two_le_length
  rw [endA_eq_wseq h2, endB_eq_wseq h2]
  exact hw.adj (by unfold nv; omega)

private lemma wseq_append_lt {l : List (ℤ × ℤ)} {k : ℕ} (hk : k < l.length) (u : ℤ × ℤ) :
    wseq (l ++ [u]) k = wseq l k := by
  simp only [wseq, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private lemma wseq_append_length (l : List (ℤ × ℤ)) (u : ℤ × ℤ) :
    wseq (l ++ [u]) l.length = u := by
  simp only [wseq, List.getD_eq_getElem?_getD, List.getElem?_concat_length, Option.getD_some]

private lemma wend_append {w : List (ℤ × ℤ)} (h : 2 ≤ w.length) (u : ℤ × ℤ) :
    wend (w ++ [u]) = midpoint ℝ (hexPos (endB w)) (hexPos u) := by
  simp only [wend, endA_append h, endB_append]

private lemma wt_append {w : List (ℤ × ℤ)} (h : 2 ≤ w.length) (u : ℤ × ℤ) :
    wt xc (w ++ [u]) = (xc : ℂ) ^ (nv w + 1) * Complex.exp (-((5 / 8 * (wturn w +
      arg ((hexPos u - hexPos (endB w)) / (hexPos (endB w) - hexPos (endA w)))) : ℝ) : ℂ) * I) := by
  rw [wt, nv_append h, wturn_append h]

/-! ### Triples -/

private lemma E1_data {D : Finset (ℤ × ℤ)} (hv0 : v₀ ∉ D) {v : ℤ × ℤ} (hv : v ∈ D)
    {w : List (ℤ × ℤ)} (hw : IsWalk (D : Set (ℤ × ℤ)) w) (hA : endA w = v) :
    (IsWalk (D : Set (ℤ × ℤ)) w.dropLast ∧ endB w.dropLast = v ∧ v ∉ verts w.dropLast) ∧
      endB w ≠ endA w.dropLast ∧ hexagonalLattice.Adj v (endB w) := by
  have h2 := hw.two_le_length
  have h3 : 3 ≤ w.length := by
    by_contra hlt
    have hl : w.length = 2 := by omega
    have : endA w = v₀ := by rw [endA, hl]; exact hw.wseq_zero
    exact hv0 (this ▸ hA ▸ hv)
  have hne : w ≠ [] := by rintro rfl; simp at h2
  obtain ⟨w', u, rfl⟩ : ∃ w' u, w = w' ++ [u] := ⟨_, _, (dropLast_append_endB hne).symm⟩
  simp only [List.length_append, List.length_singleton] at h3
  have h2' : 2 ≤ w'.length := by omega
  rw [List.dropLast_concat, endB_append]
  rw [endA_append h2'] at hA
  refine ⟨⟨?_, hA, ?_⟩, ?_, ?_⟩
  · have := hw.dropLast (by simp only [List.length_append, List.length_singleton]; omega)
    rwa [List.dropLast_concat] at this
  · have hn := hw.nodup
    rw [verts_append h2', hA] at hn
    exact (List.nodup_cons.1 (List.nodup_append_comm.1 hn)).1
  · have := hw.noRev (w'.length - 2)
      (by simp only [List.length_append, List.length_singleton]; omega)
    rw [wseq_append_lt (by omega), show w'.length - 2 + 2 = w'.length by omega,
      wseq_append_length] at this
    intro h
    apply this
    rw [h]
    rfl
  · have := adj_endA_endB hw
    rwa [endA_append h2', hA, endB_append] at this

private lemma triple_zero {D : Finset (ℤ × ℤ)} {v : ℤ × ℤ} {w : List (ℤ × ℤ)}
    (hw : IsWalk (D : Set (ℤ × ℤ)) w) (hB : endB w = v) :
    (wend w - hexPos v) * wt xc w + ∑ u ∈ (nb3 v).erase (endA w),
      (wend (w ++ [u]) - hexPos v) * wt xc (w ++ [u]) = 0 := by
  have h2 := hw.two_le_length
  have hav : hexagonalLattice.Adj (endA w) v := hB ▸ adj_endA_endB hw
  have hmem : endA w ∈ nb3 v := mem_nb3.2 hav.symm
  have hcard : ((nb3 v).erase (endA w)).card = 2 := by
    rw [Finset.card_erase_of_mem hmem, card_nb3]
  obtain ⟨c, d, hcd, hs⟩ := Finset.card_eq_two.1 hcard
  have hc : c ∈ (nb3 v).erase (endA w) := by rw [hs]; simp
  have hd : d ∈ (nb3 v).erase (endA w) := by rw [hs]; simp
  rw [Finset.mem_erase, mem_nb3] at hc hd
  rw [hs, Finset.sum_pair hcd]
  simp only [wend_append h2, wt_append h2, hB]
  simp only [wend, wt, hB]
  exact triple_alg (norm_hexPos_sub_of_adj hav) (norm_hexPos_sub_of_adj hc.2)
    (norm_hexPos_sub_of_adj hd.2) (hexPos_injective.ne hcd)
    (arg_turn_of_adj hav hc.2 (Ne.symm hc.1)) (arg_turn_of_adj hav hd.2 (Ne.symm hd.1)) _ _

private lemma sum_E1 {D : Finset (ℤ × ℤ)} (hv0 : v₀ ∉ D) {v : ℤ × ℤ} (hv : v ∈ D) :
    ∑ w ∈ (walks D).filter (fun w => endA w = v), (wend w - hexPos v) * wt xc w =
      ∑ w ∈ (walks D).filter (fun w => endB w = v ∧ v ∉ verts w),
        ∑ u ∈ (nb3 v).erase (endA w), (wend (w ++ [u]) - hexPos v) * wt xc (w ++ [u]) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun w _ => ⟨w.dropLast, endB w⟩) (fun p _ => p.1 ++ [p.2])
    ?_ ?_ ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter, mem_walks] at hw
    obtain ⟨h1, h2, h3⟩ := E1_data hv0 hv hw.1 hw.2
    simp only [Finset.mem_sigma, Finset.mem_filter, mem_walks, Finset.mem_erase, mem_nb3]
    exact ⟨h1, h2, h3⟩
  · rintro ⟨w, u⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, mem_walks, Finset.mem_erase, mem_nb3] at hp
    obtain ⟨⟨hw, hB, hn⟩, hu, hadj⟩ := hp
    rw [Finset.mem_filter, mem_walks, endA_append hw.two_le_length]
    exact ⟨hw.append (by rw [hB]; exact hv) (by rw [hB]; exact hn) (by rw [hB]; exact hadj) hu,
      hB⟩
  · intro w hw
    rw [Finset.mem_filter, mem_walks] at hw
    exact dropLast_append_endB (by rintro rfl; have := hw.1.two_le_length; simp at this)
  · rintro ⟨w, u⟩ _
    simp [endB_append]
  · intro w hw
    rw [Finset.mem_filter, mem_walks] at hw
    rw [dropLast_append_endB (by rintro rfl; have := hw.1.two_le_length; simp at this)]

private lemma sum_E12 {D : Finset (ℤ × ℤ)} (hv0 : v₀ ∉ D) {v : ℤ × ℤ} (hv : v ∈ D) :
    ∑ w ∈ (walks D).filter (fun w => endA w = v), (wend w - hexPos v) * wt xc w +
      ∑ w ∈ (walks D).filter (fun w => endB w = v ∧ v ∉ verts w),
        (wend w - hexPos v) * wt xc w = 0 := by
  rw [sum_E1 hv0 hv, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun w hw => ?_
  rw [Finset.mem_filter, mem_walks] at hw
  rw [add_comm]
  exact triple_zero hw.1 hw.2.1

/-! ### Pairs -/

open Classical in
private noncomputable def jj (v : ℤ × ℤ) (w : List (ℤ × ℤ)) : ℕ :=
  if h : ∃ k, 1 ≤ k ∧ k ≤ nv w ∧ wseq w k = v then Nat.find h else 0

private lemma jj_spec {v : ℤ × ℤ} {w : List (ℤ × ℤ)} (h : ∃ k, 1 ≤ k ∧ k ≤ nv w ∧ wseq w k = v) :
    1 ≤ jj v w ∧ jj v w ≤ nv w ∧ wseq w (jj v w) = v := by
  unfold jj
  split_ifs
  exact Nat.find_spec h

private lemma jj_eq {D : Finset (ℤ × ℤ)} (hv0 : v₀ ∉ D) {v : ℤ × ℤ} {w : List (ℤ × ℤ)}
    (hw : IsWalk (D : Set (ℤ × ℤ)) w) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ nv w)
    (hkv : wseq w k = v) : jj v w = k := by
  obtain ⟨_, h2, h3⟩ := jj_spec ⟨k, hk1, hk, hkv⟩
  exact hw.injOn (fun h => hv0 (Finset.mem_coe.1 h)) ⟨Nat.zero_le _, h2⟩ ⟨Nat.zero_le _, hk⟩
    (h3.trans hkv.symm)

private lemma E3_data {D : Finset (ℤ × ℤ)} {v : ℤ × ℤ} {w : List (ℤ × ℤ)}
    (hw : IsWalk (D : Set (ℤ × ℤ)) w) (hB : endB w = v) (hm : v ∈ verts w) :
    1 ≤ jj v w ∧ jj v w + 2 ≤ nv w ∧ wseq w (jj v w) = v := by
  have h2 := hw.two_le_length
  obtain ⟨k, hk1, hk, hkv⟩ := (mem_verts_iff h2).1 hm
  obtain ⟨h1, h3, h4⟩ := jj_spec ⟨k, hk1, hk, hkv⟩
  refine ⟨h1, ?_, h4⟩
  have hadj := adj_endA_endB hw
  rw [hB, endA_eq_wseq h2] at hadj
  have hlen : w.length = nv w + 2 := by unfold nv; omega
  rcases (show jj v w + 2 ≤ nv w ∨ jj v w = nv w ∨ jj v w + 1 = nv w by omega) with h | h | h
  · exact h
  · rw [h] at h4
    rw [h4] at hadj
    exact (hadj.ne rfl).elim
  · have := hw.noRev (jj v w) (by omega)
    rw [show jj v w + 2 = nv w + 1 by omega, ← endB_eq_wseq h2, hB, h4] at this
    exact (this rfl).elim

private lemma pair_zero {D : Finset (ℤ × ℤ)} (hD' : ∀ u ∈ (D : Set (ℤ × ℤ)), 0 ≤ u.2)
    (hv0 : v₀ ∉ D) {v : ℤ × ℤ} {w : List (ℤ × ℤ)} {j : ℕ} (hw : IsWalk (D : Set (ℤ × ℤ)) w)
    (hB : endB w = v) (hj1 : 1 ≤ j) (hjm : j + 2 ≤ nv w) (hjv : wseq w j = v) :
    (wend w - hexPos v) * wt xc w + (wend (flip w j) - hexPos v) * wt xc (flip w j) = 0 := by
  have h2 := hw.two_le_length
  have hlen : w.length = nv w + 2 := by unfold nv; omega
  have hW := wturn_flip hw hD' hj1 hjm (hB.trans hjv.symm)
  rw [hjv] at hW
  have hinj := hw.injOn (fun h => hv0 (Finset.mem_coe.1 h))
  have hadjQ : hexagonalLattice.Adj (wseq w (j - 1)) v := by
    have := hw.adj (k := j - 1) (by omega)
    rwa [Nat.sub_add_cancel hj1, hjv] at this
  have hadjN : hexagonalLattice.Adj v (wseq w (j + 1)) := by
    have := hw.adj (k := j) (by omega)
    rwa [hjv] at this
  have hadjA : hexagonalLattice.Adj v (endA w) := by
    have := adj_endA_endB hw
    rw [hB] at this
    exact this.symm
  have hA : endA w = wseq w (nv w) := endA_eq_wseq h2
  have hQN : wseq w (j - 1) ≠ wseq w (j + 1) := fun h => by
    have := hinj ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ h
    omega
  have hQA : wseq w (j - 1) ≠ endA w := fun h => by
    rw [hA] at h
    have := hinj ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, le_rfl⟩ h
    omega
  have hNA : wseq w (j + 1) ≠ endA w := fun h => by
    rw [hA] at h
    have := hinj ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, le_rfl⟩ h
    omega
  simp only [wend, wt]
  rw [endA_flip (by omega), endB_flip, hjv, hB, nv_flip (by omega)]
  exact pair_alg (norm_hexPos_sub_of_adj hadjQ) (norm_hexPos_sub_of_adj hadjN)
    (norm_hexPos_sub_of_adj hadjA) (hexPos_injective.ne hNA) (arg_turn_of_adj hadjQ hadjN hQN)
    (arg_turn_of_adj hadjQ hadjA hQA) hW _

private lemma sum_E3 {D : Finset (ℤ × ℤ)} (hD : ∀ v ∈ D, 0 ≤ v.2) (hv0 : v₀ ∉ D) (v : ℤ × ℤ) :
    ∑ w ∈ (walks D).filter (fun w => endB w = v ∧ v ∈ verts w),
      (wend w - hexPos v) * wt xc w = 0 := by
  have hD' : ∀ u ∈ (D : Set (ℤ × ℤ)), 0 ≤ u.2 := fun u hu => hD u (Finset.mem_coe.1 hu)
  have hpair : ∀ w ∈ (walks D).filter (fun w => endB w = v ∧ v ∈ verts w),
      (wend w - hexPos v) * wt xc w +
        (wend (flip w (jj v w)) - hexPos v) * wt xc (flip w (jj v w)) = 0 := by
    intro w hw
    simp only [Finset.mem_filter, mem_walks] at hw
    obtain ⟨hw, hB, hm⟩ := hw
    obtain ⟨hj1, hjm, hjv⟩ := E3_data hw hB hm
    exact pair_zero hD' hv0 hw hB hj1 hjm hjv
  refine Finset.sum_involution (fun w _ => flip w (jj v w)) hpair ?_ ?_ ?_
  · intro w hw hne heq
    have := hpair w hw
    rw [heq] at this
    exact hne (by linear_combination this / 2)
  · intro w hw
    simp only [Finset.mem_filter, mem_walks] at hw ⊢
    obtain ⟨hw, hB, hm⟩ := hw
    obtain ⟨hj1, hjm, hjv⟩ := E3_data hw hB hm
    have hlen : w.length = nv w + 2 := by have := hw.two_le_length; unfold nv; omega
    have hf := hw.flip hD' hj1 hjm (hB.trans hjv.symm)
    refine ⟨hf, by rw [endB_flip, hjv], ?_⟩
    rw [mem_verts_iff hf.two_le_length]
    exact ⟨jj v w, hj1, by rw [nv_flip (by omega)]; omega,
      by rw [wseq_flip_of_le (by omega) le_rfl, hjv]⟩
  · intro w hw
    simp only [Finset.mem_filter, mem_walks] at hw
    obtain ⟨hw, hB, hm⟩ := hw
    obtain ⟨hj1, hjm, hjv⟩ := E3_data hw hB hm
    have hlen : w.length = nv w + 2 := by have := hw.two_le_length; unfold nv; omega
    have hf := hw.flip hD' hj1 hjm (hB.trans hjv.symm)
    show flip (flip w (jj v w)) (jj v (flip w (jj v w))) = w
    rw [jj_eq hv0 hf hj1 (by rw [nv_flip (by omega)]; omega)
      (by rw [wseq_flip_of_le (by omega) le_rfl, hjv])]
    exact flip_flip (by omega) (hB.trans hjv.symm)

/-- The vertex relation of Duminil-Copin and Smirnov: for `v ∈ D`, the weighted end points of the
walks whose last edge contains `v`, measured from `v`, add up to zero. -/
theorem vertex_relation (D : Finset (ℤ × ℤ)) (hD : ∀ v ∈ D, 0 ≤ v.2) (v : ℤ × ℤ) (hv : v ∈ D) :
    ∑ w ∈ (walks D).filter (fun w => endA w = v ∨ endB w = v),
      (wend w - hexPos v) * wt xc w = 0 := by
  classical
  have hv0 : v₀ ∉ D := fun h => by have := hD _ h; simp [v₀] at this
  have hS : (walks D).filter (fun w => endA w = v ∨ endB w = v) =
      (walks D).filter (fun w => endA w = v) ∪
        ((walks D).filter (fun w => endB w = v ∧ v ∉ verts w) ∪
          (walks D).filter (fun w => endB w = v ∧ v ∈ verts w)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  have hd1 : Disjoint ((walks D).filter (fun w => endA w = v))
      ((walks D).filter (fun w => endB w = v ∧ v ∉ verts w) ∪
        (walks D).filter (fun w => endB w = v ∧ v ∈ verts w)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_filter, Finset.mem_union, mem_walks] at h1 h2
    have hB : endB w = v := by rcases h2 with h | h <;> exact h.2.1
    have := adj_endA_endB h1.1
    rw [h1.2, hB] at this
    exact this.ne rfl
  have hd2 : Disjoint ((walks D).filter (fun w => endB w = v ∧ v ∉ verts w))
      ((walks D).filter (fun w => endB w = v ∧ v ∈ verts w)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h1.2.2 h2.2.2
  rw [hS, Finset.sum_union hd1, Finset.sum_union hd2, sum_E3 hD hv0 v, add_zero]
  exact sum_E12 hv0 hv

end HexWind

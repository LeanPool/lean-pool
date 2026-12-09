/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.Circle
public import LeanPool.RareDistances.Chains

/-!
Lemma 3.2 (Sparse anchors), part 1: radial growth along a chain.

* `dist_growth_right`, `dist_growth_left`: along a chain, on either side of `x i`, the
  distance from `x i` grows by at least half the length of the sub-chain traversed;
* `card_bin_le`: hence, if every sub-chain of length at most `s` has at most `B` points,
  at most `4 B + 1` points of the chain have their distance from `x i` in a given bin
  `[k s, (k + 1) s)`.
-/

@[expose] public section

open Finset

namespace RareDistances.AnchorsAux

open scoped Real

open scoped Classical in
/-- The real inner product on `ℂ` in coordinates. -/
theorem inner_eq (z w : ℂ) : inner ℝ z w = z.re * w.re + z.im * w.im := by
  rw [Complex.inner]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

open scoped Classical in
theorem norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-! ### Radial growth -/

open scoped Classical in
/-- Radial growth in coordinates: if `p` and `v` both make an angle at most `π/6` with the
unit vector `(a, b)` (for `v`, in the stronger sense that its component along `(a, b)` is at
least `r L`, where `L ≥ |v|` and `r = cos (π/6)`), then `|p + v| ≥ |p| + L / 2`. -/
theorem radial_real {a b p1 p2 v1 v2 np L r : ℝ} (hr : r ^ 2 = 3 / 4) (hr0 : 0 < r)
    (hu : a ^ 2 + b ^ 2 = 1) (hnp : 0 ≤ np) (hnp2 : np ^ 2 = p1 ^ 2 + p2 ^ 2) (hL : 0 ≤ L)
    (hv : v1 ^ 2 + v2 ^ 2 ≤ L ^ 2) (hP : r * np ≤ a * p1 + b * p2)
    (hV : r * L ≤ a * v1 + b * v2) :
    (np + L / 2) ^ 2 ≤ (p1 + v1) ^ 2 + (p2 + v2) ^ 2 := by
  obtain ⟨P, hPdef⟩ : ∃ P, P = a * p1 + b * p2 := ⟨_, rfl⟩
  obtain ⟨P', hP'def⟩ : ∃ P', P' = a * p2 - b * p1 := ⟨_, rfl⟩
  obtain ⟨V, hVdef⟩ : ∃ V, V = a * v1 + b * v2 := ⟨_, rfl⟩
  obtain ⟨V', hV'def⟩ : ∃ V', V' = a * v2 - b * v1 := ⟨_, rfl⟩
  rw [← hPdef] at hP
  rw [← hVdef] at hV
  have e1 : P ^ 2 + P' ^ 2 = np ^ 2 := by
    rw [hnp2, hPdef, hP'def]
    linear_combination (p1 ^ 2 + p2 ^ 2) * hu
  have e2 : V ^ 2 + V' ^ 2 = v1 ^ 2 + v2 ^ 2 := by
    rw [hVdef, hV'def]
    linear_combination (v1 ^ 2 + v2 ^ 2) * hu
  have e3 : p1 * v1 + p2 * v2 = P * V + P' * V' := by
    rw [hPdef, hP'def, hVdef, hV'def]
    linear_combination (-(p1 * v1 + p2 * v2)) * hu
  have hrnp : 0 ≤ r * np := mul_nonneg hr0.le hnp
  have hrL : 0 ≤ r * L := mul_nonneg hr0.le hL
  have hP2 : 3 / 4 * np ^ 2 ≤ P ^ 2 := by
    have := mul_self_le_mul_self hrnp hP
    have e : r * np * (r * np) = r ^ 2 * np ^ 2 := by ring
    rw [e, hr] at this
    linarith [sq P]
  have hV2 : 3 / 4 * L ^ 2 ≤ V ^ 2 := by
    have := mul_self_le_mul_self hrL hV
    have e : r * L * (r * L) = r ^ 2 * L ^ 2 := by ring
    rw [e, hr] at this
    linarith [sq V]
  have h1 : |P'| ≤ np / 2 := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    have : (np / 2) ^ 2 = np ^ 2 / 4 := by ring
    rw [this]
    linarith
  have h2 : |V'| ≤ L / 2 := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    have : (L / 2) ^ 2 = L ^ 2 / 4 := by ring
    rw [this]
    linarith
  have h5 : -(np / 2 * (L / 2)) ≤ P' * V' := by
    have h3 : |P' * V'| ≤ np / 2 * (L / 2) := by
      rw [abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    exact (abs_le.1 h3).1
  have h6 : 3 / 4 * (np * L) ≤ P * V := by
    have := mul_le_mul hP hV hrL (hrnp.trans hP)
    have e : r * np * (r * L) = r ^ 2 * (np * L) := by ring
    rw [e, hr] at this
    exact this
  have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
  have expand : (p1 + v1) ^ 2 + (p2 + v2) ^ 2 =
      (p1 ^ 2 + p2 ^ 2) + 2 * (p1 * v1 + p2 * v2) + (v1 ^ 2 + v2 ^ 2) := by ring
  have expand' : (np + L / 2) ^ 2 = np ^ 2 + np * L + L ^ 2 / 4 := by ring
  rw [expand, expand', e3, ← hnp2, ← e2]
  have hV'2 : 0 ≤ V' ^ 2 := sq_nonneg V'
  linarith

open scoped Classical in
theorem cos_pi_div_six_sq : Real.cos (π / 6) ^ 2 = 3 / 4 := by
  rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

open scoped Classical in
theorem cos_pi_div_six_pos : 0 < Real.cos (π / 6) := by
  rw [Real.cos_pi_div_six]
  positivity

open scoped Classical in
/-- Radial growth: if `p` and `v` make an angle at most `π/6` with the unit vector `u`
(for `v`, its component along `u` is at least `cos (π/6) L` with `L ≥ ‖v‖`), then
`‖p + v‖ ≥ ‖p‖ + L / 2`. -/
theorem radial_growth {u p v : ℂ} {L : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ ≤ L)
    (hP : Real.cos (π / 6) * ‖p‖ ≤ inner ℝ u p) (hV : Real.cos (π / 6) * L ≤ inner ℝ u v) :
    ‖p‖ + L / 2 ≤ ‖p + v‖ := by
  have hL : 0 ≤ L := (norm_nonneg v).trans hv
  have hu' : u.re ^ 2 + u.im ^ 2 = 1 := by rw [← norm_sq_eq, hu, one_pow]
  have hv' : v.re ^ 2 + v.im ^ 2 ≤ L ^ 2 := by
    rw [← norm_sq_eq]
    exact pow_le_pow_left₀ (norm_nonneg v) hv 2
  rw [inner_eq] at hP hV
  have key := radial_real cos_pi_div_six_sq cos_pi_div_six_pos hu' (norm_nonneg p)
    (norm_sq_eq p) hL hv' hP hV
  have e : (p.re + v.re) ^ 2 + (p.im + v.im) ^ 2 = ‖p + v‖ ^ 2 := by
    rw [norm_sq_eq, Complex.add_re, Complex.add_im]
  rw [e] at key
  exact le_of_sq_le_sq key (norm_nonneg _)

/-! ### Radial growth along a chain -/

open scoped Classical in
/-- To the right of `x i`, the distance from `x i` grows by at least half the length of the
sub-chain traversed. -/
theorem dist_growth_right {m : ℕ} {x : ℕ → ℂ} (hx : IsChain m x) {i j j' : ℕ} (hij : i ≤ j)
    (hjj' : j ≤ j') (hj' : j' < m) :
    dist (x i) (x j) + chainLength x j j' / 2 ≤ dist (x i) (x j') := by
  obtain ⟨u, hu, hdir⟩ := hx.exists_dir
  have h1 := hdir i j hij (hjj'.trans_lt hj')
  have h2 := hdir j j' hjj' hj'
  have h3 : ‖x j' - x j‖ ≤ chainLength x j j' := by
    rw [← dist_eq_norm, dist_comm]
    exact dist_le_chainLength x hjj'
  have h4 : Real.cos (π / 6) * ‖x j - x i‖ ≤ inner ℝ u (x j - x i) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ cos_pi_div_six_pos.le) h1
    rw [← dist_eq_norm, dist_comm]
    exact dist_le_chainLength x hij
  have key := radial_growth hu h3 h4 h2
  have e : x j - x i + (x j' - x j) = x j' - x i := by ring
  rw [e] at key
  rw [dist_comm (x i) (x j), dist_comm (x i) (x j'), dist_eq_norm, dist_eq_norm]
  exact key

open scoped Classical in
/-- To the left of `x i`, the distance from `x i` grows by at least half the length of the
sub-chain traversed. -/
theorem dist_growth_left {m : ℕ} {x : ℕ → ℂ} (hx : IsChain m x) {i j j' : ℕ} (hj'j : j' ≤ j)
    (hji : j ≤ i) (hi : i < m) :
    dist (x i) (x j) + chainLength x j' j / 2 ≤ dist (x i) (x j') := by
  obtain ⟨u, hu, hdir⟩ := hx.exists_dir
  have h1 := hdir j i hji hi
  have h2 := hdir j' j hj'j (hji.trans_lt hi)
  have h3 : ‖x j' - x j‖ ≤ chainLength x j' j := by
    rw [← dist_eq_norm]
    exact dist_le_chainLength x hj'j
  have h4 : Real.cos (π / 6) * ‖x j - x i‖ ≤ inner ℝ (-u) (x j - x i) := by
    have e : inner ℝ (-u) (x j - x i) = inner ℝ u (x i - x j) := by
      rw [inner_neg_left, ← inner_neg_right, neg_sub]
    rw [e]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ cos_pi_div_six_pos.le) h1
    rw [← dist_eq_norm]
    exact dist_le_chainLength x hji
  have h5 : Real.cos (π / 6) * chainLength x j' j ≤ inner ℝ (-u) (x j' - x j) := by
    have e : inner ℝ (-u) (x j' - x j) = inner ℝ u (x j - x j') := by
      rw [inner_neg_left, ← inner_neg_right, neg_sub]
    rw [e]
    exact h2
  have key := radial_growth (by rw [norm_neg, hu]) h3 h4 h5
  have e : x j - x i + (x j' - x j) = x j' - x i := by ring
  rw [e] at key
  rw [dist_comm (x i) (x j), dist_comm (x i) (x j'), dist_eq_norm, dist_eq_norm]
  exact key

/-! ### Sub-chains of length at most `2 s` -/

open scoped Classical in
/-- A sub-chain of length at most `2 s` has at most `2 B` points, if every sub-chain of
length at most `s` has at most `B` points. -/
theorem short_subchain {m B : ℕ} {x : ℕ → ℂ} {s : ℝ} (hs : 0 < s)
    (hB : ∀ i j, i ≤ j → j < m → chainLength x i j ≤ s → j - i + 1 ≤ B)
    {j j' : ℕ} (hjj' : j ≤ j') (hj' : j' < m) (hL : chainLength x j j' ≤ 2 * s) :
    j' - j + 1 ≤ 2 * B := by
  by_cases hfull : chainLength x j j' ≤ s
  · have := hB j j' hjj' hj' hfull
    omega
  · -- find the last `p` with `chainLength x j p ≤ s`
    have hex : ∃ p, j ≤ p ∧ p < j' ∧ chainLength x j p ≤ s ∧ s < chainLength x j (p + 1) := by
      by_contra hcon
      apply hfull
      have hall : ∀ q, j ≤ q → q ≤ j' → chainLength x j q ≤ s := by
        intro q hjq
        induction q, hjq using Nat.le_induction with
        | base =>
          intro _
          simp [chainLength, hs.le]
        | succ q hjq ih =>
          intro hq
          have hq' := ih (by omega)
          by_contra hlt
          exact hcon ⟨q, hjq, by omega, hq', not_le.1 hlt⟩
      exact hall j' hjj' le_rfl
    obtain ⟨p, hjp, hpj', hle, hgt⟩ := hex
    have h1 := hB j p hjp (by omega) hle
    have hadd := chainLength_add x (show j ≤ p + 1 by omega) (show p + 1 ≤ j' by omega)
    have h2 := hB (p + 1) j' (by omega) hj' (by linarith)
    omega

open scoped Classical in
/-- A set of natural numbers any two of which are less than `N` apart has at most `N`
elements. -/
theorem card_le_of_close {S : Finset ℕ} {N : ℕ}
    (h : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → b - a + 1 ≤ N) : #S ≤ N := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hsub : S ⊆ Finset.Ico (S.min' hne) (S.min' hne + N) := by
      intro b hb
      have h1 := S.min'_le b hb
      have h2 := h _ (S.min'_mem hne) b hb h1
      rw [Finset.mem_Ico]
      omega
    have := card_le_card hsub
    rw [Nat.card_Ico] at this
    omega

/-! ### Bins -/

open scoped Classical in
/-- The bin of a distance `d`: the `k` with `d ∈ [k s, (k + 1) s)`. -/
noncomputable def bin (s d : ℝ) : ℕ := ⌊d / s⌋₊

open scoped Classical in
theorem bin_eq_iff {s d : ℝ} (hs : 0 < s) (hd : 0 ≤ d) {k : ℕ} :
    bin s d = k ↔ k * s ≤ d ∧ d < (k + 1) * s := by
  unfold bin
  rw [Nat.floor_eq_iff (div_nonneg hd hs.le), le_div_iff₀ hs, div_lt_iff₀ hs]

open scoped Classical in
/-- Two distances differing by at most `s` lie in the same bin or in adjacent bins. -/
theorem bin_le_bin_add_one {s d d' : ℝ} (hs : 0 < s) (hd : 0 ≤ d) (hd' : 0 ≤ d')
    (h : d' ≤ d + s) : bin s d' ≤ bin s d + 1 := by
  obtain ⟨h1, h2⟩ := (bin_eq_iff hs hd).1 rfl
  obtain ⟨h3, h4⟩ := (bin_eq_iff hs hd').1 rfl
  by_contra hcon
  have h5 : bin s d + 2 ≤ bin s d' := by omega
  have h6 : ((bin s d : ℝ) + 2) ≤ bin s d' := by exact_mod_cast h5
  have h7 : ((bin s d : ℝ) + 2) * s ≤ bin s d' * s := mul_le_mul_of_nonneg_right h6 hs.le
  linarith

open scoped Classical in
/-- On each side of `x i`, at most `2 B` points of the chain have their distance from `x i`
in a given bin; with `x i` itself, at most `4 B + 1` points. -/
theorem card_bin_le {m B : ℕ} {x : ℕ → ℂ} {s : ℝ} (hs : 0 < s) (hx : IsChain m x)
    (hB : ∀ i j, i ≤ j → j < m → chainLength x i j ≤ s → j - i + 1 ≤ B)
    {i : ℕ} (hi : i < m) (k : ℕ) :
    #((range m).filter fun j => bin s (dist (x i) (x j)) = k) ≤ 4 * B + 1 := by
  set S := (range m).filter fun j => bin s (dist (x i) (x j)) = k with hS
  have hR : #(S.filter fun j => i < j) ≤ 2 * B := by
    apply card_le_of_close
    intro a ha b hb hab
    simp only [hS, mem_filter, mem_range] at ha hb
    obtain ⟨⟨_, hka⟩, hia⟩ := ha
    obtain ⟨⟨hbm, hkb⟩, _⟩ := hb
    have h1 := ((bin_eq_iff hs dist_nonneg).1 hka).1
    have h2 := ((bin_eq_iff hs dist_nonneg).1 hkb).2
    have h3 := dist_growth_right hx hia.le hab hbm
    exact short_subchain hs hB hab hbm (by linarith)
  have hL : #(S.filter fun j => j < i) ≤ 2 * B := by
    apply card_le_of_close
    intro a ha b hb hab
    simp only [hS, mem_filter, mem_range] at ha hb
    obtain ⟨⟨_, hka⟩, _⟩ := ha
    obtain ⟨⟨hbm, hkb⟩, hbi⟩ := hb
    have h1 := ((bin_eq_iff hs dist_nonneg).1 hkb).1
    have h2 := ((bin_eq_iff hs dist_nonneg).1 hka).2
    have h3 := dist_growth_left hx hab hbi.le hi
    exact short_subchain hs hB hab hbm (by linarith)
  have hsub : S ⊆ (S.filter fun j => i < j) ∪ (S.filter fun j => j < i) ∪ {i} := by
    intro j hj
    simp only [mem_union, mem_filter, mem_singleton]
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl (Or.inl ⟨hj, h⟩)
    · exact Or.inr h.symm
    · exact Or.inl (Or.inr ⟨hj, h⟩)
  have h1 := card_le_card hsub
  have h2 := card_union_le ((S.filter fun j => i < j) ∪ (S.filter fun j => j < i)) {i}
  have h3 := card_union_le (S.filter fun j => i < j) (S.filter fun j => j < i)
  rw [card_singleton] at h2
  omega

end RareDistances.AnchorsAux

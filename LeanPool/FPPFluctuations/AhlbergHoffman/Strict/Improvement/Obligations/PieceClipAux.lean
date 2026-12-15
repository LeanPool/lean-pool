/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Cap

/-!
# Helper lemmas for `pieceClip`

Deterministic clipping inequalities for the capped weight of the links of one piece (Part V, Section
8.4 and (8.20)).
For one cutoff `M ≥ 0` the clipped sum of a list of at most `q` reals with `Q ≥ q + 1` is at most
`max (sum) (-2 M)`;
averaging the cutoffs `M_h = 2^h T ≥ T` gives the bound `max c (-2 T)` for `capWeight`; the family
version adds the
empty sums of the irregular pieces.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.PieceClipAux

open AhlbergHoffman.Strict.Improvement

/-- When every entry is at least `-Q M`, clipping only lowers the sum. -/
theorem clipSum_le_sum_of_forall {Q M : ℝ} (hQ : 0 ≤ Q) (hM : 0 ≤ M) :
    ∀ xs : List ℝ, (∀ x ∈ xs, -(Q * M) ≤ x) → (xs.map (capClip Q M)).sum ≤ xs.sum
  | [], _ => by simp
  | a :: l, h => by
    have ha : capClip Q M a ≤ a := by
      rw [capClip_eq_clamp hQ hM]
      exact max_le (h a (List.mem_cons_self ..)) (min_le_left _ _)
    have hl := clipSum_le_sum_of_forall hQ hM l fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.sum_cons]
    linarith

/-- The clipped sum of `n` entries is at most `n M`. -/
theorem clipSum_le_length_mul {Q M : ℝ} (hQ : 0 ≤ Q) (hM : 0 ≤ M) :
    ∀ xs : List ℝ, (xs.map (capClip Q M)).sum ≤ xs.length * M
  | [] => by simp
  | a :: l => by
    have ha := (capClip_mem_Icc hQ hM a).2
    have hl := clipSum_le_length_mul hQ hM l
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- If one entry is below `-Q M`, it contributes `-Q M` and each of the others at most `M`. -/
theorem clipSum_le_of_exists {Q M : ℝ} (hQ : 0 ≤ Q) (hM : 0 ≤ M) :
    ∀ xs : List ℝ, (∃ x ∈ xs, x < -(Q * M)) →
      (xs.map (capClip Q M)).sum ≤ -(Q * M) + ((xs.length : ℝ) - 1) * M
  | [], h => by
    obtain ⟨x, hx, _⟩ := h
    simp at hx
  | a :: l, h => by
    have hQM : 0 ≤ Q * M := mul_nonneg hQ hM
    by_cases ha : a < -(Q * M)
    · have h1 : capClip Q M a = -(Q * M) := by
        rw [capClip_eq_clamp hQ hM, min_eq_left (by linarith), max_eq_left ha.le]
      have hl := clipSum_le_length_mul hQ hM l
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [h1]
      linarith
    · have hex : ∃ x ∈ l, x < -(Q * M) := by
        obtain ⟨x, hx, hlt⟩ := h
        rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd hlt ha
        · exact ⟨x, hx, hlt⟩
      have h1 := (capClip_mem_Icc hQ hM a).2
      have hl := clipSum_le_of_exists hQ hM l hex
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

/-- One cutoff `M ≥ 0`: the clipped sum of at most `q` entries with sum at most `c` is at most `max
c (-2 M)`.
-/
theorem clipSum_le_max {Q M : ℝ} {q : ℕ} (hQ : (q : ℝ) + 1 ≤ Q) (hM : 0 ≤ M) {xs : List ℝ} {c : ℝ}
    (hlen : xs.length ≤ q) (hsum : xs.sum ≤ c) :
    (xs.map (capClip Q M)).sum ≤ max c (-2 * M) := by
  have hQ0 : 0 ≤ Q := by
    have := Nat.cast_nonneg (α := ℝ) q
    linarith
  by_cases h : ∃ x ∈ xs, x < -(Q * M)
  · have h1 := clipSum_le_of_exists hQ0 hM xs h
    have hlen' : (xs.length : ℝ) + 1 ≤ Q := by
      have : (xs.length : ℝ) ≤ q := by exact_mod_cast hlen
      linarith
    have h2 : -(Q * M) + ((xs.length : ℝ) - 1) * M ≤ -2 * M := by
      nlinarith [mul_nonneg (sub_nonneg.2 hlen') hM]
    exact h1.trans (h2.trans (le_max_right _ _))
  · simp only [not_exists, not_and, not_lt] at h
    exact (clipSum_le_sum_of_forall hQ0 hM xs h).trans (hsum.trans (le_max_left _ _))

/-- The sum of `capWeight` over a list is the average over the cutoffs of the clipped sums. -/
theorem sum_capWeight (Q T : ℝ) (J : ℕ) :
    ∀ xs : List ℝ, (xs.map (capWeight Q T J)).sum =
      (J : ℝ)⁻¹ * ∑ h ∈ Finset.range J, (xs.map (capClip Q (2 ^ h * T))).sum
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.sum_cons, sum_capWeight Q T J l]
    simp only [List.map_cons, List.sum_cons, capWeight, Finset.sum_add_distrib, mul_add]

/-- Averaging the cutoffs `2^h T ≥ T`: `∑ w(x_i) ≤ max c (-2 T)`. -/
theorem sum_capWeight_le_max {Q T : ℝ} {J q : ℕ} (hJ : 1 ≤ J) (hT : 0 ≤ T) (hQ : (q : ℝ) + 1 ≤ Q)
    {xs : List ℝ} {c : ℝ} (hlen : xs.length ≤ q) (hsum : xs.sum ≤ c) :
    (xs.map (capWeight Q T J)).sum ≤ max c (-2 * T) := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  rw [sum_capWeight]
  have hterm : ∀ h ∈ Finset.range J, (xs.map (capClip Q (2 ^ h * T))).sum ≤ max c (-2 * T) := by
    intro h _
    have hpow : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
    have hM : 0 ≤ 2 ^ h * T := by positivity
    refine (clipSum_le_max hQ hM hlen hsum).trans (max_le_max le_rfl ?_)
    nlinarith [mul_nonneg (sub_nonneg.2 hpow) hT]
  calc (J : ℝ)⁻¹ * ∑ h ∈ Finset.range J, (xs.map (capClip Q (2 ^ h * T))).sum
      ≤ (J : ℝ)⁻¹ * ∑ h ∈ Finset.range J, max c (-2 * T) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.2 hJ'.le)
    _ = max c (-2 * T) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hJ'.ne', one_mul]

/-- The three inequalities for one piece (part (i) of `pieceClip`). -/
theorem piece_part {Q T : ℝ} {J q : ℕ} (hJ : 1 ≤ J) (hT : 0 ≤ T) (hQ : (q : ℝ) + 1 ≤ Q)
    (xs : List ℝ) (c y : ℝ) (hlen : xs.length ≤ q) (hsum : xs.sum ≤ c) (_hy : 0 ≤ y) (hc : -y ≤ c) :
    (xs.map (capWeight Q T J)).sum ≤ max c (-2 * T) ∧
      max c (-2 * T) ≤ c + (if T < y then y else 0) ∧
      0 ≤ c + (if T < y then y else 0) + 2 * T := by
  refine ⟨sum_capWeight_le_max hJ hT hQ hlen hsum, ?_, ?_⟩
  · split_ifs with hy'
    · exact max_le (by linarith [hy']) (by linarith [hT])
    · exact max_le (by linarith [not_lt.1 hy']) (by linarith [not_lt.1 hy'])
  · split_ifs with hy'
    · linarith
    · linarith [not_lt.1 hy']

/-- Summing over a finite family of retained pieces, of which those of `I ⊆ A` are irregular (part
(ii)).
-/
theorem family_part {Q T : ℝ} {J q : ℕ} (hJ : 1 ≤ J) (hT : 0 ≤ T) (hQ : (q : ℝ) + 1 ≤ Q)
    (A I : Finset ℕ) (xs : ℕ → List ℝ) (c y : ℕ → ℝ) (hIA : I ⊆ A)
    (hA : ∀ i ∈ A, (xs i).length ≤ q ∧ (xs i).sum ≤ c i ∧ 0 ≤ y i ∧ -y i ≤ c i)
    (hI : ∀ i ∈ I, xs i = []) :
    ∑ i ∈ A, ((xs i).map (capWeight Q T J)).sum ≤
      ∑ i ∈ A, c i + ∑ i ∈ A, (if T < y i then y i else 0) + 2 * T * (I.card : ℝ) := by
  have hpt : ∀ i ∈ A, ((xs i).map (capWeight Q T J)).sum ≤
      c i + (if T < y i then y i else 0) + (if i ∈ I then 2 * T else 0) := by
    intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := hA i hi
    obtain ⟨p1, p2, p3⟩ := piece_part hJ hT hQ (xs i) (c i) (y i) h1 h2 h3 h4
    by_cases hiI : i ∈ I
    · have h0 : xs i = [] := hI i hiI
      simpa [h0, hiI] using p3
    · simpa [hiI] using p1.trans p2
  have hI' : ∑ i ∈ A, (if i ∈ I then 2 * T else 0) = 2 * T * (I.card : ℝ) := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hIA, Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc ∑ i ∈ A, ((xs i).map (capWeight Q T J)).sum
      ≤ ∑ i ∈ A, (c i + (if T < y i then y i else 0) + (if i ∈ I then 2 * T else 0)) :=
        Finset.sum_le_sum hpt
    _ = ∑ i ∈ A, c i + ∑ i ∈ A, (if T < y i then y i else 0) + 2 * T * (I.card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hI']

end AhlbergHoffman.Strict.Improvement.PieceClipAux

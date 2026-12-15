/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntPinLogic.Clipping
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Discrete averaging of the pin shift and telescoping along the start heights. -/

public section

open MeasureTheory Filter Finset
open scoped BigOperators

namespace FPPLattice

private theorem int_abs_clamp_sub_le (H x y : ℝ) :
    |max (-H) (min H x) - max (-H) (min H y)| ≤ |x - y| := by
  have h₁ := abs_max_sub_max_le_max (-H) (min H x) (-H) (min H y)
  have h₂ := abs_min_sub_min_le_max H x H y
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (min H x - min H y))] at h₁
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (x - y))] at h₂
  exact h₁.trans h₂

private theorem int_clipCost_coe (H z : ℝ) :
    intClipCost H (z : EReal) = max (-H) (min H z) := by
  unfold intClipCost
  rw [← EReal.coe_strictMono.monotone.map_min, ← EReal.coe_strictMono.monotone.map_max,
    EReal.toReal_coe]

-- Apply the upper estimate with the entries reversed. The two lag lengths
-- differ by at most the displacement, as do the clipped first costs.
private theorem int_lagCost_sub_ge {H : ℝ} (hH : 0 ≤ H) (x' x y δ : ℝ)
    (hδ : |x' - x| ≤ δ) :
    intLagWeight H (x - y) * (intClipCost H (x' : EReal) - intClipCost H (x : EReal)) - δ ^ 2 ≤
      intLagCost H (x' : EReal) (y : EReal) - intLagCost H (x : EReal) (y : EReal) := by
  have hclip : |intClipCost H (x' : EReal) - intClipCost H (x : EReal)| ≤ δ := by
    rw [int_clipCost_coe, int_clipCost_coe]
    exact (int_abs_clamp_sub_le H x' x).trans hδ
  have hw : |intLagWeight H (x - y) - intLagWeight H (x' - y)| ≤ δ := by
    rw [intLagWeight, intLagWeight, sub_sub_sub_cancel_left]
    exact (int_abs_clamp_sub_le H (x' - y) (x - y)).trans (by rwa [sub_sub_sub_cancel_right])
  have herr := mul_le_mul hw hclip (abs_nonneg _) ((abs_nonneg _).trans hδ)
  rw [← abs_mul, ← pow_two] at herr
  have hrev := int_lagCost_sub_le hH x x' y
  linarith only [hrev, (le_abs_self _).trans herr]

private theorem int_sum_weighted_diff_le (w s : ℕ → ℝ)
    (hw : Antitone w) (hs : ∀ j, 0 ≤ s j) (n : ℕ) :
    (∑ j ∈ range n, w j * (s j - s (j + 1))) ≤ w 0 * s 0 - w n * s n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h := mul_le_mul_of_nonneg_right (hw (Nat.le_succ n)) (hs (n + 1))
    linarith only [ih, h]

private theorem int_sum_mul_pin_shift_le {H : ℝ} (hH : 0 ≤ H) (m n : ℕ) (a : ℤ)
    (w : ℕ → ℝ) (hw : Antitone w) (hw₀ : ∀ j, 0 ≤ w j) (hw₁ : w 0 ≤ 2 * H)
    (f : ℤ → ℝ) (hf : ∀ z, |f z| ≤ H) :
    (∑ j ∈ range n, w j * (f (a + j - (m : ℤ)) - f (a + j))) ≤ 4 * (m : ℝ) * H ^ 2 := by
  let s (j : ℕ) := ∑ b ∈ range m, (f (a + j - (m : ℤ) + b) + H)
  have hlo (j : ℕ) : 0 ≤ s j :=
    sum_nonneg fun b _ => by linarith only [(abs_le.mp (hf (a + j - (m : ℤ) + b))).1]
  have hhi (j : ℕ) : s j ≤ (m : ℝ) * (2 * H) := by
    calc
      s j ≤ ∑ _b ∈ range m, 2 * H :=
        sum_le_sum fun b _ => by linarith only [(abs_le.mp (hf (a + j - (m : ℤ) + b))).2]
      _ = _ := by simp
  have hstep (j : ℕ) : f (a + j - (m : ℤ)) - f (a + j) = s j - s (j + 1) := by
    let g (b : ℕ) := f (a + j - (m : ℤ) + b) + H
    have hg₀ : g 0 = f (a + j - (m : ℤ)) + H := by simp [g]
    have hgₘ : g m = f (a + j) + H := by simp [g]
    have hshift : s (j + 1) = ∑ b ∈ range m, g (b + 1) := by
      apply sum_congr rfl
      intro b _
      dsimp only [g]
      push_cast
      congr 2
      ring
    rw [hshift]
    have he := (sum_range_succ' g m).symm.trans (sum_range_succ g m)
    change (∑ b ∈ range m, g (b + 1)) + g 0 = s j + g m at he
    rw [hg₀, hgₘ] at he
    linarith only [he]
  have hmain := int_sum_weighted_diff_le w s hw hlo n
  simp_rw [hstep]
  calc
    _ ≤ w 0 * s 0 - w n * s n := hmain
    _ ≤ w 0 * s 0 := by
      exact sub_le_self _ (mul_nonneg (hw₀ n) (hlo n))
    _ ≤ (2 * H) * ((m : ℝ) * (2 * H)) :=
      mul_le_mul hw₁ (hhi 0) (hlo 0) (by positivity)
    _ = _ := by ring

/-- Average a shift of the first pin over consecutive heights using monotonicity of
the difference of the first and second costs. -/
private theorem int_sum_integral_pin_shift_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {H : ℝ} (hH : 0 ≤ H) (L : ℤ → ℤ → Ω → EReal)
    (hL : ∀ k a, Measurable (L k a))
    (hfinite : ∀ᵐ ω ∂P, ∀ k a, ∃ x : ℝ, L k a ω = (x : EReal))
    (k a : ℤ) (m n : ℕ) (δ : ℝ)
    (hLip : ∀ᵐ ω ∂P, ∀ z, |(L k (z - (m : ℤ)) ω).toReal - (L k z ω).toReal| ≤ δ)
    (hmono : ∀ᵐ ω ∂P, Monotone fun z : ℤ => (L k z ω).toReal - (L 0 z ω).toReal) :
    -(4 * (m : ℝ) * H ^ 2) - (n : ℝ) * δ ^ 2 ≤
    ∑ j ∈ range n,
      ((∫ ω, intLagCost H (L k (a + j - (m : ℤ)) ω) (L 0 (a + j) ω) ∂P) -
       (∫ ω, intLagCost H (L k (a + j) ω) (L 0 (a + j) ω) ∂P)) := by
  let F (z z' : ℤ) (ω : Ω) := intLagCost H (L k z' ω) (L 0 z ω)
  let d (j : ℕ) (ω : Ω) := F (a + j) (a + j - (m : ℤ)) ω - F (a + j) (a + j) ω
  have hF (z z' : ℤ) : Integrable (F z z') P :=
    int_integrable_lagCost_comp hH (hL k z') (hL 0 z)
  have hd (j : ℕ) : Integrable (d j) P := (hF _ _).sub (hF _ _)
  have he (j : ℕ) : (∫ ω, d j ω ∂P) =
      (∫ ω, F (a + j) (a + j - (m : ℤ)) ω ∂P) - ∫ ω, F (a + j) (a + j) ω ∂P :=
    integral_sub (hF _ _) (hF _ _)
  change _ ≤ ∑ j ∈ range n,
    ((∫ ω, F (a + j) (a + j - (m : ℤ)) ω ∂P) - ∫ ω, F (a + j) (a + j) ω ∂P)
  simp_rw [← he]
  rw [← integral_finsetSum _ (fun j _ => hd j)]
  have hbound : ∀ᵐ ω ∂P,
      -(4 * (m : ℝ) * H ^ 2) - (n : ℝ) * δ ^ 2 ≤ ∑ j ∈ range n, d j ω := by
    filter_upwards [hfinite, hmono, hLip] with ω hω hmon hLipω
    let w (j : ℕ) := intLagWeight H ((L k (a + j) ω).toReal - (L 0 (a + j) ω).toReal)
    let f (z : ℤ) := -intClipCost H (L k z ω)
    have hw : Antitone w := by
      intro j j' hj
      apply int_lagWeight_antitone H
      exact hmon (add_le_add_right (by exact_mod_cast hj : (j : ℤ) ≤ j') a)
    have hw₀ (j : ℕ) : 0 ≤ w j := (int_lagWeight_bounds hH _).1
    have hw₁ : w 0 ≤ 2 * H := (int_lagWeight_bounds hH _).2
    have hf (z : ℤ) : |f z| ≤ H := by simpa only [f, abs_neg] using int_abs_clipCost_le hH (L k z ω)
    let e (j : ℕ) := w j * (f (a + j - (m : ℤ)) - f (a + j))
    have hsum : (∑ j ∈ range n, e j) ≤ 4 * (m : ℝ) * H ^ 2 :=
      int_sum_mul_pin_shift_le hH m n a w hw hw₀ hw₁ f hf
    have hcompare : (∑ j ∈ range n, (-e j - δ ^ 2)) ≤ ∑ j ∈ range n, d j ω := by
      apply sum_le_sum
      intro j _
      obtain ⟨x', hx'⟩ := hω k (a + j - (m : ℤ))
      obtain ⟨x, hx⟩ := hω k (a + j)
      obtain ⟨y, hy⟩ := hω 0 (a + j)
      have hd' := hLipω (a + j)
      rw [hx', hx, EReal.toReal_coe, EReal.toReal_coe] at hd'
      dsimp only [d, F, w, f, e]
      rw [hx', hx, hy, EReal.toReal_coe, EReal.toReal_coe]
      have h := int_lagCost_sub_ge hH x' x y δ hd'
      linarith only [h]
    rw [sum_sub_distrib, sum_neg_distrib, sum_const, card_range, nsmul_eq_mul] at hcompare
    linarith only [hsum, hcompare]
  have h := integral_mono_ae (integrable_const (-(4 * (m : ℝ) * H ^ 2) - (n : ℝ) * δ ^ 2))
    (integrable_finsetSum _ (fun j _ => hd j)) hbound
  simpa only [Finset.sum_apply, integral_const, probReal_univ, one_smul] using h

/-- Average the transfer over consecutive pins and telescope over starts spaced by m. -/
theorem int_clipped_transfer_grid_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {H : ℝ} (hH : 0 ≤ H) (L : ℤ → ℤ → Ω → EReal)
    (hL : ∀ k a, Measurable (L k a))
    (hfinite : ∀ᵐ ω ∂P, ∀ k a, ∃ x : ℝ, L k a ω = (x : EReal))
    (hmono : ∀ k : ℤ, k < 0 →
      ∀ᵐ ω ∂P, Monotone fun z : ℤ => (L k z ω).toReal - (L 0 z ω).toReal)
    (A B m : ℕ) (i a : ℤ) (hi : i < 0) (bGain δ : ℝ)
    (hLip : ∀ k : ℤ, k < 0 → ∀ᵐ ω ∂P, ∀ z,
      |(L k (z - (m : ℤ)) ω).toReal - (L k z ω).toReal| ≤ δ)
    (hgain : ∀ u < B, ∀ v < A,
      let k := i - (u : ℤ) * (m : ℤ)
      let z := a + (v : ℤ)
      (∫ ω, intLagCost H (L (k - (m : ℤ)) (z - (m : ℤ)) ω) (L 0 z ω) ∂P) + bGain ≤
        ∫ ω, intLagCost H (L k z ω) (L 0 z ω) ∂P) :
    (A : ℝ) * B * (bGain - δ ^ 2) ≤ (4 * A + 4 * B * m) * H ^ 2 := by
  let k (u : ℕ) := i - (u : ℤ) * (m : ℤ)
  let G (u : ℕ) := ∑ v ∈ range A, ∫ ω, intLagCost H (L (k u) (a + v) ω) (L 0 (a + v) ω) ∂P
  have hk (u : ℕ) : k u < 0 := by
    exact (sub_le_self i (mul_nonneg (Int.natCast_nonneg u) (Int.natCast_nonneg m))).trans_lt hi
  have hsucc (u : ℕ) : k (u + 1) = k u - (m : ℤ) := by dsimp [k]; ring
  have hstep (u : ℕ) (hu : u < B) :
      (A : ℝ) * (bGain - δ ^ 2) ≤ G u - G (u + 1) + 4 * (m : ℝ) * H ^ 2 := by
    let Q (z : ℤ) := ∫ ω, intLagCost H (L (k (u + 1)) (z - (m : ℤ)) ω) (L 0 z ω) ∂P
    have htransfer : (∑ v ∈ range A, Q (a + v)) + (A : ℝ) * bGain ≤ G u := by
      have hh := sum_le_sum (s := range A) fun v hv => hgain u hu v (mem_range.mp hv)
      change (∑ v ∈ range A,
        ((∫ ω, intLagCost H (L (k u - (m : ℤ)) (a + v - (m : ℤ)) ω)
          (L 0 (a + v) ω) ∂P) + bGain)) ≤ G u at hh
      simp only [← hsucc, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hh
      exact hh
    have hpin := int_sum_integral_pin_shift_ge P hH L hL hfinite (k (u + 1)) a m A δ
      (hLip _ (hk _)) (hmono _ (hk _))
    rw [sum_sub_distrib] at hpin
    change _ ≤ (∑ v ∈ range A, Q (a + v)) - G (u + 1) at hpin
    linarith only [htransfer, hpin]
  have hG (u : ℕ) : |G u| ≤ (A : ℝ) * (2 * H ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _v ∈ range A, 2 * H ^ 2 := by
        apply sum_le_sum
        intro v _
        have hh := norm_integral_le_of_norm_le_const
          (μ := P) (C := 2 * H ^ 2)
          (f := fun ω => intLagCost H (L (k u) (a + v) ω) (L 0 (a + v) ω))
          (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact int_abs_lagCost_le hH _ _)
        simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hh
      _ = _ := by simp
  have htel (v : ℕ) (hv : v ≤ B) :
      (v : ℝ) * ((A : ℝ) * (bGain - δ ^ 2)) ≤ G 0 - G v + (v : ℝ) * (4 * (m : ℝ) * H ^ 2) := by
    induction v with
    | zero => simp
    | succ v ih =>
      have h := hstep v (lt_of_lt_of_le (Nat.lt_succ_self v) hv)
      have hh := ih (Nat.le_of_succ_le hv)
      push_cast
      linarith only [h, hh]
  have ht := htel B le_rfl
  linarith only [ht, (abs_le.mp (hG 0)).2, (abs_le.mp (hG B)).1]

end FPPLattice

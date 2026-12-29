/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.LinearAlgebraCombinatoricsAndAnalysis.BesselGeneratingFunction
import Mathlib.Tactic

/-!
# Euler's equation for the velocity of sound along a row of particles

In *De propagatione pulsuum per medium elasticum* (E136) Euler replaces the air in an interval `f`
by `L - 1` equal particles held apart by its elasticity, and pushes the first. He takes the pulse to
have come to the last at the time `m f / √(g / 2)`, where `m` is the first root of

`∑ (-1)^(k+1) sin² (k π / L) cos (2 L m sin (k π / (2 L))) = 0`, `k = 1, …, L - 1` (§ 47).

For `L = 2` and `L = 3` he finds the roots `0.554` and `0.766`. For `L` infinite he cannot find it,
but the values seem to him to converge rather quickly to `5 √14 / 22 = 0.8504…`, which he draws from
the observed velocity of sound (§ 56). Newton's theory gives `1`.

This file proves that the first root tends to `1` (`EulerSound.tendsto_firstRoot`), with
`1 - 3 / (2 L) < m < 1` for `L ≥ 10` (`EulerSound.firstRoot_mem_Ioo`), and that Euler's two roots
are right (`EulerSound.isLeast_soundRoots_two`, `EulerSound.isLeast_soundRoots_three`).

By the generating function of the Bessel functions the sum is `L / 2` times a series of second
differences of `Jₙ(2 L m)` about the orders `n = 2 L, 6 L, 10 L, …`
(`EulerSound.hasSum_soundSum`). While the argument is smaller than the order, `Jₙ` is convex in the
order and every term is positive. At `m = 1` the first term is negative and outweighs the others.

The equation is taken from Euler. That it follows from the motion of the particles, and that its
first root marks the coming of the pulse, are not treated.

Adapted from EulerArchivesProofs, module `E136`.

## References

* L. Euler, *De propagatione pulsuum per medium elasticum* (E136), Novi commentarii academiae
  scientiarum Petropolitanae 1 (1750), 67–105, §§ 47–56.
-/

@[expose] public section

namespace EulerSound

open Finset Filter Topology Real

/-! ### Bessel functions of natural order at a doubled argument -/

/-- The value at `2 w` of the Bessel function of order `n`. -/
noncomputable def besselValue (w : ℝ) (n : ℕ) : ℝ := (Complex.besselJ n ((2 * w : ℝ) : ℂ)).re

@[inherit_doc] local notation "J" => besselValue

private theorem recurrence (w : ℝ) (n : ℕ) :
    (n + 1) * J w (n + 1) = w * (J w n + J w (n + 2)) := by
  have := Complex.two_mul_succ_mul_besselJ_re n (2 * w)
  simp only [besselValue]
  linarith

private theorem decreasing {w : ℝ} (hw : 0 < w) {n : ℕ} (hn : 2 * w ≤ n + 1) :
    0 < J w (n + 1) ∧ J w (n + 1) < J w n :=
  Complex.besselJ_succ_pos_lt (by positivity) hn

private theorem besselValue_pos {w : ℝ} (hw : 0 < w) {n : ℕ} (hn : 2 * w ≤ n) : 0 < J w n :=
  Complex.besselJ_natCast_re_pos (by positivity) hn

private theorem convex {w : ℝ} (hw : 0 < w) {n : ℕ} (hn : 2 * w ≤ n + 1) :
    2 * J w (n + 1) ≤ J w n + J w (n + 2) :=
  Complex.two_mul_besselJ_succ_le (by positivity) hn

/-- The second difference of the Bessel functions over orders four units apart. -/
noncomputable def secondDifference (w : ℝ) (n : ℕ) : ℝ := J w n - 2 * J w (n + 4) + J w (n + 8)

@[inherit_doc] local notation "D" => secondDifference

/-- The combination is positive while the argument is smaller than the order. -/
theorem secondDifference_pos {w : ℝ} (hw : 0 < w) {n : ℕ} (hn : 2 * w ≤ n + 1) : 0 < D w n := by
  have c (k : ℕ) : 2 * J w (n + k + 1) ≤ J w (n + k) + J w (n + k + 2) :=
    convex hw (by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have r := recurrence w (n + 1)
  have p := (decreasing hw (n := n + 1) (by push_cast; linarith)).1
  have s : 2 * J w (n + 2) < J w (n + 1) + J w (n + 3) := by
    by_contra! h
    have h1 := mul_le_mul_of_nonneg_left h hw.le
    have h2 := mul_lt_mul_of_pos_right (show 2 * w < (n : ℝ) + 1 + 1 by linarith) p
    push_cast at r
    simp only [add_assoc] at *
    norm_num at *
    linarith
  have c0 := c 0; have c2 := c 2; have c3 := c 3; have c4 := c 4; have c5 := c 5; have c6 := c 6
  simp only [add_assoc, secondDifference] at *
  norm_num at *
  linarith

/-! ### Euler's sum -/

private theorem besselJ_even {n : ℤ} (h : Even n) (w : ℝ) :
    Complex.besselJ n ((2 * w : ℝ) : ℂ) = (J w n.natAbs : ℂ) := by
  have real (k : ℕ) : Complex.besselJ k ((2 * w : ℝ) : ℂ) = (J w k : ℂ) :=
    Complex.ext rfl (by simpa using Complex.besselJ_natCast_ofReal_im k (2 * w))
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using real m
  · have := Complex.besselJ_neg_int m ((2 * w : ℝ) : ℂ)
    rw [Even.neg_one_zpow (by simpa using h)] at this
    rw [Int.natAbs_neg, Int.natAbs_natCast, ← real]
    simpa using this

private theorem progression (w : ℝ) {N : ℕ} (hN : N ≠ 0) {ζ : ℂ} (h : IsPrimitiveRoot ζ N)
    (r : ℤ) :
    HasSum (fun l : ℤ => (N : ℂ) * Complex.besselJ ((N * l - r : ℤ) : ℂ) ((2 * w : ℝ) : ℂ))
      (∑ k ∈ range N, (ζ ^ r) ^ k * Complex.exp (w * (ζ ^ k - (ζ ^ k)⁻¹))) := by
  have := Complex.hasSum_besselJ_arithmetic_progression ((2 * w : ℝ) : ℂ) hN h r
  rwa [show ((2 * w : ℝ) : ℂ) / 2 = w by push_cast; ring] at this

/-- Euler's sum for `L - 1` particles in the interval `f`, at the time `m f / √(g / 2)`: the left
side of his equation (E136, § 47), with `ϱ = π / 2`. -/
noncomputable def soundSum (L : ℕ) (m : ℝ) : ℝ :=
  ∑ k ∈ Ico 1 L, (-1) ^ (k + 1) * sin (k * π / L) ^ 2 * cos (2 * L * m * sin (k * π / (2 * L)))

/-- A term of `soundSum`, with the opposite sign, for every natural number `k`. -/
private noncomputable def soundTerm (L : ℕ) (m : ℝ) (k : ℕ) : ℝ :=
  (-1) ^ k * sin (k * π / L) ^ 2 * cos (2 * L * m * sin (k * π / (2 * L)))

private theorem sum_soundTerm {L : ℕ} (hL : 0 < L) (m : ℝ) :
    ∑ k ∈ range (4 * L), soundTerm L m k = -(4 * soundSum L m) := by
  have l0 : (L : ℝ) ≠ 0 := by positivity
  have p1 (k : ℕ) : soundTerm L m (2 * L + k) = soundTerm L m k := by
    rw [soundTerm, soundTerm]
    push_cast
    rw [show (2 * L + k) * π / L = k * π / L + 2 * π by field_simp; ring,
      show (2 * L + k) * π / (2 * L) = k * π / (2 * L) + π by field_simp; ring, sin_add_two_pi,
      sin_add_pi, mul_neg, cos_neg, pow_add, pow_mul]
    norm_num
  have p2 (k : ℕ) (hk : k ≤ 2 * L) : soundTerm L m (2 * L - k) = soundTerm L m k := by
    rw [soundTerm, soundTerm, Nat.cast_sub hk]
    push_cast
    rw [show (2 * L - k) * π / L = 2 * π - k * π / L by field_simp,
      show (2 * L - k) * π / (2 * L) = π - k * π / (2 * L) by field_simp, sin_two_pi_sub,
      sin_pi_sub, neg_sq]
    congr 2
    rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := k)]
    congr 1
    lia
  have g0 : soundTerm L m 0 = 0 := by simp [soundTerm]
  have gL : soundTerm L m L = 0 := by
    rw [soundTerm, mul_div_assoc, mul_div_cancel₀ _ l0]
    simp
  have h1 : ∑ k ∈ range L, soundTerm L m (L + k) = ∑ k ∈ range L, soundTerm L m k := by
    have a : ∑ k ∈ range L, soundTerm L m (L + k) = ∑ k ∈ range L, soundTerm L m (k + 1) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [← p2 (k + 1) (by lia)]
      congr 1
      lia
    have b := sum_range_succ (soundTerm L m) L
    rw [sum_range_succ', g0, gL] at b
    linarith
  have h2 : ∑ k ∈ range L, soundTerm L m k = -soundSum L m := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hL, g0, soundSum, ← sum_neg_distrib, zero_add]
    refine sum_congr rfl fun k _ => ?_
    rw [soundTerm, pow_succ]
    ring
  rw [show 4 * L = 2 * L + 2 * L by ring, sum_range_add]
  simp only [p1]
  rw [show 2 * L = L + L by ring, sum_range_add, h1, h2]
  ring

/-- **Euler's sum in Bessel functions**: `2 / L` times the sum is the series of the second
differences of `Jₙ(2 L m)` about the orders `n = 2 L, 6 L, 10 L, …`. -/
theorem hasSum_soundSum {L : ℕ} (hL : 2 ≤ L) (m : ℝ) :
    HasSum (fun l : ℕ => D (L * m) (4 * L * l + (2 * L - 4))) (2 / L * soundSum L m) := by
  have l0 : (L : ℝ) ≠ 0 := by positivity
  have lc : (L : ℂ) ≠ 0 := by exact_mod_cast l0
  have hN : 4 * L ≠ 0 := by lia
  have hp := Complex.isPrimitiveRoot_exp (4 * L) hN
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = Complex.exp (2 * π * Complex.I / (4 * L : ℕ)) := ⟨_, rfl⟩
  rw [← hζ] at hp
  have zk (k : ℕ) : ζ ^ k = Complex.exp ((k * π / (2 * L) : ℝ) * Complex.I) := by
    rw [hζ, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
    ring
  have zr (k : ℕ) (r : ℤ) :
      (ζ ^ r) ^ k = Complex.exp ((r * (k * π / (2 * L)) : ℝ) * Complex.I) := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, zk, ← Complex.exp_intCast_mul]
    congr 1
    push_cast
    ring
  have h := ((progression (L * m) hN hp (-2 * L + 4)).sub
    ((progression (L * m) hN hp (-2 * L)).mul_left 2)).add (progression (L * m) hN hp (-2 * L - 4))
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib] at h
  have hr := Complex.hasSum_re h
  rw [Complex.re_sum] at hr
  have e : ∑ k ∈ range (4 * L), ((ζ ^ (-2 * L + 4 : ℤ)) ^ k *
        Complex.exp ((L * m : ℝ) * (ζ ^ k - (ζ ^ k)⁻¹)) -
      2 * ((ζ ^ (-2 * L : ℤ)) ^ k * Complex.exp ((L * m : ℝ) * (ζ ^ k - (ζ ^ k)⁻¹))) +
      (ζ ^ (-2 * L - 4 : ℤ)) ^ k * Complex.exp ((L * m : ℝ) * (ζ ^ k - (ζ ^ k)⁻¹))).re =
      16 * soundSum L m := by
    have := sum_soundTerm (show 0 < L by lia) m
    rw [show 16 * soundSum L m = -4 * -(4 * soundSum L m) by ring, ← this, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = k * π / (2 * L) := ⟨_, rfl⟩
    have e1 : Complex.exp ((L * m : ℝ) * (ζ ^ k - (ζ ^ k)⁻¹)) =
        Complex.exp ((2 * L * m * sin θ : ℝ) * Complex.I) := by
      rw [zk, ← hθ, ← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I,
        Complex.exp_mul_I]
      congr 1
      push_cast
      rw [Complex.cos_neg, Complex.sin_neg]
      ring
    have c (r : ℤ) : (ζ ^ (-2 * L + r : ℤ)) ^ k =
        ((-1 : ℝ) ^ k : ℝ) * Complex.exp ((r * θ : ℝ) * Complex.I) := by
      rw [zr, ← hθ]
      have : (((-2 * L + r : ℤ) : ℝ) * θ : ℝ) = r * θ - k * π := by
        rw [hθ]; push_cast; field_simp; ring
      rw [this, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_sub_nat_mul_pi, sin_sub_nat_mul_pi]
      push_cast
      ring
    have c4 := c 4
    have c0 := c 0
    have cm := c (-4)
    rw [add_zero, Int.cast_zero, zero_mul] at c0
    rw [← sub_eq_add_neg] at cm
    rw [e1, c4, c0, cm, Complex.exp_mul_I, Complex.exp_mul_I, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have d : sin (k * π / L) = sin (2 * θ) := by
      congr 1; rw [hθ]; field_simp
    have d2 : cos (4 * θ) = 1 - 2 * sin (2 * θ) ^ 2 := by
      rw [show 4 * θ = 2 * (2 * θ) by ring, cos_two_mul, ← cos_sq_add_sin_sq (2 * θ)]
      linarith [cos_sq_add_sin_sq (2 * θ)]
    rw [soundTerm, ← hθ, d]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
      Complex.im_ofNat]
    push_cast
    rw [show (-4 : ℝ) * θ = -(4 * θ) by ring, cos_neg, sin_neg, cos_zero, sin_zero, d2]
    ring
  rw [e] at hr
  have h3 := (HasSum.nat_add_neg_add_one hr).mul_left (1 / (8 * L : ℝ))
  rw [show 1 / (8 * L : ℝ) * (16 * soundSum L m) = 2 / L * soundSum L m by field_simp; ring] at h3
  refine h3.congr_fun fun l => ?_
  have a (n : ℤ) (q : ℕ) (hn : Even n) (hq : n.natAbs = q) :
      (((4 * L : ℕ) : ℂ) * Complex.besselJ n ((2 * (L * m) : ℝ) : ℂ)).re = 4 * L * J (L * m) q := by
    rw [besselJ_even hn, hq, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    push_cast
    ring
  have ev (n : ℤ) (h : ∃ r, n = 2 * r) : Even n := (even_iff_exists_two_mul).2 h
  have two (z : ℂ) : (2 * z).re = 2 * z.re := by simp
  simp only [Complex.add_re, Complex.sub_re, two]
  rw [a _ (4 * L * l + (2 * L - 4)) (ev _ ⟨2 * L * l + L - 2, by push_cast; ring⟩)
      (by push_cast; rw [show (4 * L * l - (-2 * L + 4) : ℤ) =
        ((4 * L * l + (2 * L - 4) : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (show 4 ≤ 2 * L by lia)]; ring]; rfl),
    a _ (4 * L * l + (2 * L - 4) + 4) (ev _ ⟨2 * L * l + L, by push_cast; ring⟩)
      (by push_cast; rw [show (4 * L * l - -2 * L : ℤ) = ((4 * L * l + (2 * L - 4) + 4 : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (show 4 ≤ 2 * L by lia)]; ring]; rfl),
    a _ (4 * L * l + (2 * L - 4) + 8) (ev _ ⟨2 * L * l + L + 2, by push_cast; ring⟩)
      (by push_cast; rw [show (4 * L * l - (-2 * L - 4) : ℤ) =
        ((4 * L * l + (2 * L - 4) + 8 : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (show 4 ≤ 2 * L by lia)]; ring]; rfl),
    a _ (4 * L * l + (2 * L - 4) + 8) (ev _ ⟨-(2 * L * l + L + 2), by push_cast; ring⟩)
      (by push_cast; rw [show (4 * L * -(l + 1) - (-2 * L + 4) : ℤ) =
        -((4 * L * l + (2 * L - 4) + 8 : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (show 4 ≤ 2 * L by lia)]; ring, Int.natAbs_neg]; rfl),
    a _ (4 * L * l + (2 * L - 4) + 4) (ev _ ⟨-(2 * L * l + L), by push_cast; ring⟩)
      (by push_cast; rw [show (4 * L * -(l + 1) - -2 * L : ℤ) =
        -((4 * L * l + (2 * L - 4) + 4 : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (show 4 ≤ 2 * L by lia)]; ring, Int.natAbs_neg]; rfl),
    a _ (4 * L * l + (2 * L - 4)) (ev _ ⟨-(2 * L * l + L - 2), by push_cast; ring⟩)
      (by push_cast; rw [show (4 * L * -(l + 1) - (-2 * L - 4) : ℤ) =
        -((4 * L * l + (2 * L - 4) : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (show 4 ≤ 2 * L by lia)]; ring, Int.natAbs_neg]; rfl),
    secondDifference]
  field_simp
  ring

/-! ### The first root -/

/-- Euler's sum is positive for `0 < m ≤ 1 - 3 / (2 L)`. -/
theorem soundSum_pos {L : ℕ} (hL : 2 ≤ L) {m : ℝ} (h0 : 0 < m) (h1 : m ≤ 1 - 3 / (2 * L)) :
    0 < soundSum L m := by
  have l0 : (0 : ℝ) < L := by positivity
  have h2 : 2 * (L * m) ≤ 2 * L - 3 := by
    have := mul_le_mul_of_nonneg_left h1 l0.le
    have e : (L : ℝ) * (1 - 3 / (2 * L)) = L - 3 / 2 := by field_simp
    linarith
  have hp (l : ℕ) : 0 < D (L * m) (4 * L * l + (2 * L - 4)) := by
    refine secondDifference_pos (by positivity) ?_
    push_cast [Nat.cast_sub (show 4 ≤ 2 * L by lia)]
    have : (0 : ℝ) ≤ 4 * L * l := by positivity
    linarith
  have h := hasSum_soundSum hL m
  have := h.summable.tsum_pos (fun l => (hp l).le) 0 (hp 0)
  rw [h.tsum_eq] at this
  exact (mul_pos_iff_of_pos_left (by positivity)).1 this

/-- At the argument `2 L` the functions of an order above `4 L` fall to a third at each step. -/
private theorem besselValue_le_third_pow {L : ℕ} (hL : 0 < L) (j : ℕ) :
    J L (4 * L + j) ≤ J L (2 * L) * (1 / 3) ^ j := by
  have l0 : (0 : ℝ) < L := by positivity
  induction j with
  | zero =>
    have mono : ∀ i : ℕ, J L (2 * L + i) ≤ J L (2 * L) := fun i => by
      induction i with
      | zero => exact le_rfl
      | succ i ih =>
        refine le_trans (decreasing l0 (n := 2 * L + i) ?_).2.le ih
        push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    have := mono (2 * L)
    rw [show 2 * L + 2 * L = 4 * L by ring] at this
    simpa using this
  | succ j ih =>
    have r := recurrence L (4 * L + j)
    have p := decreasing l0 (n := 4 * L + j + 1)
      (by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    have q := p.1.trans p.2
    have h1 : 4 * L * J L (4 * L + j + 1) ≤ L * (J L (4 * L + j) + J L (4 * L + j + 2)) := by
      rw [← r]
      refine mul_le_mul_of_nonneg_right ?_ q.le
      push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have h2 : 4 * J L (4 * L + j + 1) ≤ J L (4 * L + j) + J L (4 * L + j + 2) := by
      refine le_of_mul_le_mul_left ?_ l0
      linarith
    have p2 : J L (4 * L + j + 2) < J L (4 * L + j + 1) := p.2
    rw [pow_succ, show 4 * L + (j + 1) = 4 * L + j + 1 by ring]
    linarith

/-- The first term of the series at `m = 1`. -/
private theorem secondDifference_le_neg {L : ℕ} (hL : 10 ≤ L) :
    D L (2 * L - 4) ≤ -(50 * (1 / (L : ℝ)) ^ 2) * J L (2 * L) := by
  have l0 : (0 : ℝ) < L := by positivity
  obtain ⟨n, hn⟩ : ∃ n, 2 * L = n + 4 := ⟨2 * L - 4, by lia⟩
  have hn' : (n : ℝ) = 2 * L - 4 := by
    have : ((2 * L : ℕ) : ℝ) = (n + 4 : ℕ) := by rw [hn]
    push_cast at this; linarith
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 / L := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  have e1 : e ≤ 1 / 10 := by
    rw [he]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hL)
  have r (k : ℕ) : J L (n + k) + J L (n + k + 2) = (2 + (k - 3) * e) * J L (n + k + 1) := by
    have := recurrence L (n + k)
    push_cast at this
    rw [hn'] at this
    rw [he]
    field_simp
    linarith
  have a := decreasing l0 (n := n + 6) (by push_cast; linarith)
  have p := besselValue_pos l0 (n := n + 4) (by push_cast; linarith)
  rw [hn, Nat.add_sub_cancel, ← he, secondDifference]
  have r0 := r 0; have r1 := r 1; have r2 := r 2; have r3 := r 3
  have r4 := r 4; have r5 := r 5; have r6 := r 6
  simp only [add_assoc] at *
  norm_num at *
  obtain ⟨u, hu⟩ : ∃ u, u = J L (n + 4) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = J L (n + 4) - J L (n + 5) := ⟨_, rfl⟩
  have b5 : J L (n + 5) = u - d := by rw [hu, hd]; ring
  have b6 : J L (n + 6) = (2 + e) * (u - d) - u := by rw [← b5, hu]; linarith
  have b7 : J L (n + 7) = (2 + 2 * e) * ((2 + e) * (u - d) - u) - (u - d) := by
    rw [← b6, ← b5]; linarith
  have b8 : J L (n + 8) = (2 + 3 * e) * ((2 + 2 * e) * ((2 + e) * (u - d) - u) - (u - d)) -
      ((2 + e) * (u - d) - u) := by rw [← b7, ← b6]; linarith
  have b3 : J L (n + 3) = 2 * u - (u - d) := by rw [← b5, hu]; linarith
  have b2 : J L (n + 2) = (2 - e) * (2 * u - (u - d)) - u := by rw [← b3, hu]; linarith
  have b1 : J L (n + 1) = (2 - 2 * e) * ((2 - e) * (2 * u - (u - d)) - u) -
      (2 * u - (u - d)) := by rw [← b2, ← b3]; linarith
  have b0 : J L n = (2 - 3 * e) * ((2 - 2 * e) * ((2 - e) * (2 * u - (u - d)) - u) -
      (2 * u - (u - d))) - ((2 - e) * (2 * u - (u - d)) - u) := by rw [← b1, ← b2]; linarith
  have lo : u * (2 * e ^ 2 + 3 * e) ≤ d * (2 * e ^ 2 + 5 * e + 1) := by
    have := a.2
    rw [b6, b7] at this
    linarith
  rw [← hu] at p ⊢
  have lo2 : u * (21 / 10 * e) ≤ d := by
    have hc : 21 / 10 * e * (2 * e ^ 2 + 5 * e + 1) ≤ 2 * e ^ 2 + 3 * e := by
      nlinarith [mul_pos e0 e0, mul_nonneg (mul_pos e0 e0).le (sub_nonneg.2 e1)]
    have := (mul_le_mul_of_nonneg_left hc p.le).trans lo
    refine le_of_mul_le_mul_right ?_ (show 0 < 2 * e ^ 2 + 5 * e + 1 by positivity)
    linarith
  have key : J L n - 2 * u + J L (n + 8) = 32 * u * e ^ 2 - d * (12 * e ^ 3 + 40 * e) := by
    rw [b0, b8]; ring
  rw [key]
  have := mul_le_mul_of_nonneg_right lo2 (show 0 ≤ 12 * e ^ 3 + 40 * e by positivity)
  have q : 0 ≤ u * e ^ 4 := by positivity
  have q2 : 0 ≤ u * e ^ 2 := by positivity
  linarith

/-- Euler's sum is negative at `m = 1` as soon as `L ≥ 10`. -/
theorem soundSum_neg {L : ℕ} (hL : 10 ≤ L) : soundSum L 1 < 0 := by
  have l0 : (0 : ℝ) < L := by positivity
  have h := hasSum_soundSum (show 2 ≤ L by lia) 1
  rw [mul_one, ← hasSum_nat_add_iff' 1, sum_range_one, mul_zero, zero_add] at h
  have p := besselValue_pos l0 (n := 2 * L) (by push_cast; exact le_rfl)
  have b (l : ℕ) : D L (4 * L * (l + 1) + (2 * L - 4)) ≤
      2 * J L (2 * L) * (1 / 3) ^ L * (1 / 3) ^ l := by
    have hl : l ≤ 4 * L * l := Nat.le_mul_of_pos_left l (by lia)
    have a1 := besselValue_le_third_pow (show 0 < L by lia) (4 * L * l + (2 * L - 4))
    have a2 := besselValue_le_third_pow (show 0 < L by lia) (4 * L * l + (2 * L - 4) + 8)
    have c1 : (1 / 3 : ℝ) ^ (4 * L * l + (2 * L - 4)) ≤ (1 / 3) ^ (L + l) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by lia)
    have c2 : (1 / 3 : ℝ) ^ (4 * L * l + (2 * L - 4) + 8) ≤ (1 / 3) ^ (L + l) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by lia)
    have d1 := mul_le_mul_of_nonneg_left c1 p.le
    have d2 := mul_le_mul_of_nonneg_left c2 p.le
    have q := besselValue_pos l0 (n := 4 * L * (l + 1) + (2 * L - 4) + 4) (by
      have : (0 : ℝ) ≤ (4 * L * l + (2 * L - 4) + 4 + 2 * L : ℕ) := by positivity
      have e : 4 * L * (l + 1) + (2 * L - 4) + 4 =
          2 * L + (4 * L * l + (2 * L - 4) + 4 + 2 * L) := by
        ring
      rw [e, Nat.cast_add]
      push_cast at this ⊢
      linarith)
    rw [secondDifference, show 4 * L * (l + 1) + (2 * L - 4) = 4 * L + (4 * L * l + (2 * L - 4)) by
      ring] at *
    rw [show 4 * L + (4 * L * l + (2 * L - 4)) + 8 = 4 * L + (4 * L * l + (2 * L - 4) + 8) by ring]
    rw [pow_add _ L l] at d1 d2
    linarith
  have hg := (hasSum_geometric_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (2 * J L (2 * L) * (1 / 3) ^ L)
  have t := hasSum_le b h hg
  have n := secondDifference_le_neg hL
  have k : (L : ℝ) ^ 2 * (1 / 3) ^ L ≤ 1 := by
    have : ∀ n : ℕ, n ^ 2 ≤ 3 ^ n := fun n => by
      induction n with
      | zero => norm_num
      | succ n ih =>
        rcases n with _ | _ | n
        · norm_num
        · norm_num
        · rw [pow_succ 3]
          have h9 : (n + 1 + 1 + 1) ^ 2 ≤ (n + 1 + 1) ^ 2 * 3 := by
            have : 0 ≤ n ^ 2 := Nat.zero_le _
            ring_nf
            lia
          exact h9.trans (Nat.mul_le_mul_right 3 ih)
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact_mod_cast this L
  have k2 : (1 / 3 : ℝ) ^ L ≤ (1 / (L : ℝ)) ^ 2 := by
    rw [one_div_pow (L : ℝ), le_div_iff₀ (by positivity)]
    linarith
  have k3 := mul_le_mul_of_nonneg_left k2 p.le
  have k4 : 0 < J L (2 * L) * (1 / (L : ℝ)) ^ 2 := by positivity
  norm_num at t
  by_contra! hS
  have : 0 ≤ 2 / (L : ℝ) * soundSum L 1 := by positivity
  norm_num at *
  linarith

/-- The positive zeros `m` of Euler's sum: the times are the multiples `m f / √(g / 2)`. -/
def soundRoots (L : ℕ) : Set ℝ := {m | 0 < m ∧ soundSum L m = 0}

/-- The infimum of the positive zeros; by `firstRoot_mem_Ioo` it is the least one for `L ≥ 10`. -/
noncomputable def firstRoot (L : ℕ) : ℝ := sInf (soundRoots L)

theorem continuous_soundSum (L : ℕ) : Continuous (soundSum L) := by unfold soundSum; fun_prop

/-- **For `L ≥ 10` Euler's sum has a least positive zero, and it lies between `1 - 3 / (2 L)` and
`1`.** -/
theorem firstRoot_mem_Ioo {L : ℕ} (hL : 10 ≤ L) :
    IsLeast (soundRoots L) (firstRoot L) ∧ 1 - 3 / (2 * L) < firstRoot L ∧ firstRoot L < 1 := by
  have l0 : (10 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 - 3 / (2 * L) := ⟨_, rfl⟩
  have c0 : 0 < c := by
    rw [hc, sub_pos, div_lt_one (by positivity)]; linarith
  have c1 : c ≤ 1 := by rw [hc]; linarith [show 0 ≤ 3 / (2 * (L : ℝ)) by positivity]
  have lb : ∀ m ∈ soundRoots L, c < m := fun m hm => by
    by_contra! h
    exact (soundSum_pos (by lia) hm.1 (h.trans_eq hc)).ne' hm.2
  have e : soundRoots L = Set.Ici c ∩ soundSum L ⁻¹' {0} := by
    ext m
    exact ⟨fun h => ⟨(lb m h).le, h.2⟩, fun h => ⟨c0.trans_le h.1, h.2⟩⟩
  have cl : IsClosed (soundRoots L) := by
    rw [e]; exact isClosed_Ici.inter (isClosed_singleton.preimage (continuous_soundSum L))
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' c1 (continuous_soundSum L).continuousOn
    ⟨(soundSum_neg hL).le, (soundSum_pos (by lia) c0 hc.le).le⟩
  have hxr : x ∈ soundRoots L := ⟨c0.trans_le hx.1, hx0⟩
  have hb : BddBelow (soundRoots L) := ⟨c, fun m hm => (lb m hm).le⟩
  have hm : firstRoot L ∈ soundRoots L := cl.csInf_mem ⟨x, hxr⟩ hb
  have x1 : x < 1 := lt_of_le_of_ne hx.2 fun h => (soundSum_neg hL).ne (h ▸ hx0)
  rw [← hc]
  exact ⟨⟨hm, fun m h => csInf_le hb h⟩, lb _ hm, (csInf_le hb hxr).trans_lt x1⟩

/-- **The first root of Euler's equation tends to `1`**, the value of Newton's theory, when the
number of particles grows. -/
theorem tendsto_firstRoot : Tendsto firstRoot atTop (𝓝 1) := by
  have h : Tendsto (fun L : ℕ => 1 - 3 / 2 / (L : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (3 / 2)).const_sub (1 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 10] with L hL
    rw [div_div]
    exact (firstRoot_mem_Ioo hL).2.1.le
  · filter_upwards [eventually_ge_atTop 10] with L hL
    exact (firstRoot_mem_Ioo hL).2.2.le

/-- The value `5 √14 / 22 = 0.8504…`, which Euler draws from the observed velocity of sound and to
which the roots seemed to him to converge (E136, § 56), is exceeded for every `L ≥ 11`. -/
theorem observed_lt_firstRoot {L : ℕ} (hL : 11 ≤ L) : 5 * √14 / 22 < firstRoot L := by
  have h := (firstRoot_mem_Ioo (show 10 ≤ L by lia)).2.1
  have l0 : (11 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 : 3 / (2 * (L : ℝ)) ≤ 3 / 22 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (by linarith)
  have h2 : √14 < 3.75 := by rw [sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Euler's first root for `L = 2` (E136, § 54). -/
theorem isLeast_soundRoots_two : IsLeast (soundRoots 2) (π / 2 / (2 * √2)) := by
  have s2 : (0 : ℝ) < √2 := by positivity
  have e (m : ℝ) : soundSum 2 m = cos (2 * √2 * m) := by
    have : soundSum 2 m = sin (π / 2) ^ 2 * cos (2 * 2 * m * sin (π / 4)) := by
      rw [soundSum, show Ico 1 2 = {1} by rfl, sum_singleton]
      norm_num
    rw [this, sin_pi_div_two, sin_pi_div_four]
    ring_nf
  constructor
  · refine ⟨by positivity, ?_⟩
    rw [e, mul_div_cancel₀ _ (by positivity), cos_pi_div_two]
  · rintro m ⟨m0, hm⟩
    rw [e] at hm
    rw [div_le_iff₀ (by positivity)]
    by_contra! h
    refine (cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne' hm
    · have : 0 < 2 * √2 * m := by positivity
      linarith [pi_pos]
    · linarith

/-- Euler's first root for `L = 3` (E136, § 54). -/
theorem isLeast_soundRoots_three : IsLeast (soundRoots 3) (4 * (π / 2) / (3 * (1 + √3))) := by
  have s1 : 1 < √3 := by rw [lt_sqrt (by norm_num)]; norm_num
  have e (m : ℝ) : soundSum 3 m =
      3 / 2 * (sin (3 * (1 + √3) * m / 2) * sin (3 * (√3 - 1) * m / 2)) := by
    have : soundSum 3 m = sin (π / 3) ^ 2 * cos (6 * m * sin (π / 6)) -
        sin (π - π / 3) ^ 2 * cos (6 * m * sin (π / 3)) := by
      rw [soundSum, show Ico 1 3 = {1, 2} by rfl, sum_pair (by norm_num),
        show ((2 : ℕ) : ℝ) * π / (3 : ℕ) = π - π / 3 by push_cast; ring,
        show ((2 : ℕ) : ℝ) * π / (2 * (3 : ℕ)) = π / 3 by push_cast; ring,
        show ((1 : ℕ) : ℝ) * π / (3 : ℕ) = π / 3 by push_cast; ring,
        show ((1 : ℕ) : ℝ) * π / (2 * (3 : ℕ)) = π / 6 by push_cast; ring,
        show 2 * ((3 : ℕ) : ℝ) * m = 6 * m by push_cast; ring]
      ring
    have h3 : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, sq_sqrt (by norm_num)]; norm_num
    rw [this, sin_pi_sub, sin_pi_div_three, sin_pi_div_six, h3,
      show 6 * m * (1 / 2) = 3 * (1 + √3) * m / 2 - 3 * (√3 - 1) * m / 2 by ring,
      show 6 * m * (√3 / 2) = 3 * (1 + √3) * m / 2 + 3 * (√3 - 1) * m / 2 by ring, cos_add, cos_sub]
    ring
  constructor
  · refine ⟨by positivity, ?_⟩
    rw [e, show 3 * (1 + √3) * (4 * (π / 2) / (3 * (1 + √3))) / 2 = π by field_simp; norm_num,
      sin_pi]
    ring
  · rintro m ⟨m0, hm⟩
    rw [e] at hm
    rw [div_le_iff₀ (by positivity)]
    by_contra! h
    have a : 0 < 3 * (1 + √3) * m / 2 := by positivity
    have b : 0 < 3 * (√3 - 1) * m / 2 := by
      have := sub_pos.2 s1
      positivity
    have p := sin_pos_of_pos_of_lt_pi a (by linarith)
    have q := sin_pos_of_pos_of_lt_pi b (by linarith)
    have := mul_pos p q
    linarith

end EulerSound

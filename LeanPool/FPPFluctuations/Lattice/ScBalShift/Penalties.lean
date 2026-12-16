/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScBalShift.Physical
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import LeanPool.FPPFluctuations.Lattice.ScTight.Representative
import LeanPool.FPPFluctuations.Lattice.ScTight.Minimum
import Mathlib.Analysis.Convex.Deriv

/-! Ordered physical offers and a bound on the error in a unit endpoint shift. -/

public section

namespace FPPLattice

open CurvatureVariance Set

theorem sc_shift_physical_lipschitz {Q w p a s K : ℝ}
    {g : ℝ → ℝ} (hd : ∀ u, HasDerivAt g (deriv g u) u)
    (hK : ∀ u, |p + Q / w * deriv g u| ≤ K) (x y : ℝ) :
    |(p * x + Q * g ((x - a) / w - s)) -
      (p * y + Q * g ((y - a) / w - s))| ≤ K * |x - y| := by
  let f (z : ℝ) := p * z + Q * g ((z - a) / w - s)
  have hf (z : ℝ) : HasDerivAt f (p + Q / w * deriv g ((z - a) / w - s)) z := by
    have hz := (((hasDerivAt_id z).sub_const a).div_const w).sub_const s
    convert ((hasDerivAt_id z).const_mul p).add ((HasDerivAt.comp z (hd _) hz).const_mul Q) using 1
    all_goals first | rfl | (simp only [id_eq]; ring)
  exact sc_tight_penalty_lipschitz (fun z => (hf z).differentiableAt)
    (fun z => (hf z).deriv ▸ hK _) x y

theorem sc_shift_strictMono_offer_diff (b : ScStripFrame) (μ : PtNorm 1)
    {g : ℝ → ℝ} (hc : StrictConvexOn ℝ univ g) (hd : ∀ u, HasDerivAt g (deriv g u) u)
    {ξ : ℝ} (hξ : 0 < ξ) (s : ℝ) :
    StrictMono (fun i : ℤ =>
      b.shiftStart μ g (s - ξ) i - b.shiftStart μ g (s + ξ) i) := by
  let d (u : ℝ) := g (u + ξ) - g (u - ξ)
  have hder := hc.strictMonoOn_deriv (fun u _ => (hd u).differentiableAt)
  have hm : StrictMono d := by
    apply strictMono_of_deriv_pos
    intro u
    have h := (HasDerivAt.comp u (hd (u + ξ)) ((hasDerivAt_id u).add_const ξ)).sub
      (HasDerivAt.comp u (hd (u - ξ)) ((hasDerivAt_id u).sub_const ξ))
    have hh : HasDerivAt d (deriv g (u + ξ) - deriv g (u - ξ)) u := by
      convert h using 1 <;> first | rfl | simp only [mul_one]
    rw [hh.deriv]
    exact sub_pos.mpr (hder (mem_univ _) (mem_univ _) (by linarith only [hξ]))
  intro i j hij
  have harg : b.startHeight μ i - s < b.startHeight μ j - s :=
    sub_lt_sub_right (div_lt_div_of_pos_right (by exact_mod_cast hij) (b.sc_tight_width_pos μ)) _
  have hh (i : ℤ) :
      b.shiftStart μ g (s - ξ) i - b.shiftStart μ g (s + ξ) i =
        b.Q * d (b.startHeight μ i - s) := by
    unfold ScStripFrame.shiftStart d
    rw [show b.startHeight μ i - (s - ξ) = b.startHeight μ i - s + ξ by ring,
      show b.startHeight μ i - (s + ξ) = b.startHeight μ i - s - ξ by ring]
    ring
  simp only [hh]
  exact mul_lt_mul_of_pos_left (hm harg) b.hQ

private theorem sc_shift_taylor {g : ℝ → ℝ} {D : ℝ}
    (hd : ∀ u, HasDerivAt g (deriv g u) u)
    (hD : ∀ u v, |deriv g u - deriv g v| ≤ D * |u - v|) (hD₀ : 0 ≤ D) (x a : ℝ) :
    |g (x + a) - g x - a * deriv g x| ≤ D * a ^ 2 := by
  let f (u : ℝ) := g (x + a * u) - (a * u) * deriv g x
  have hf (u : ℝ) : HasDerivAt f (a * (deriv g (x + a * u) - deriv g x)) u := by
    have hu := (hasDerivAt_id u).const_mul a
    convert (HasDerivAt.comp u (hd _) (hu.const_add x)).sub (hu.mul_const (deriv g x)) using 1
    all_goals first | rfl | (simp only [id_eq]; ring)
  have hb (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) :
      ‖a * (deriv g (x + a * u) - deriv g x)‖ ≤ D * a ^ 2 := by
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_left (hD _ _) (abs_nonneg _)).trans ?_
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hu.1]
    calc
      _ = (D * |a| ^ 2) * u := by ring
      _ ≤ (D * |a| ^ 2) * 1 := mul_le_mul_of_nonneg_left hu.2.le (mul_nonneg hD₀ (sq_nonneg _))
      _ = _ := by rw [mul_one, sq_abs]
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u (_ : u ∈ Icc (0 : ℝ) 1) => (hf u).hasDerivWithinAt) hb 1
    (right_mem_Icc.mpr zero_le_one)
  simp only [Real.norm_eq_abs, sub_zero, mul_one, f, mul_zero, add_zero, zero_mul] at h
  convert h using 1
  ring_nf

/-- Derivative sum at the selected endpoints, counted on a first-offer win. -/
@[expose] noncomputable def ScStripFrame.shiftGradient (b : ScStripFrame) (μ : PtNorm 1)
    (N : ℕ) (φ : Fin 2 → ℝ → ℝ) (ξ : ℝ) (z : EuclideanSpace ℝ (Fin 2))
    (a : ScOfferIndex) : ℝ :=
  if a.1 then deriv (φ 0) (b.startHeight μ a.2.1 - z 0 + ξ) +
    deriv (φ 1) (b.endHeight μ N a.2.2 - z 1) else 0

theorem ScStripFrame.shift_delta_le_gradient (b : ScStripFrame) (μ : PtNorm 1)
    (N : ℕ) (φ : Fin 2 → ℝ → ℝ) (ξ : ℝ) (z : EuclideanSpace ℝ (Fin 2))
    {D : ℝ} (hd : ∀ i u, HasDerivAt (φ i) (deriv (φ i) u) u)
    (hD : ∀ i u v, |deriv (φ i) u - deriv (φ i) v| ≤ D * |u - v|)
    (hD₀ : 0 ≤ D) (σ : ℤ) (hσ : |σ| = 1) (a : ScOfferIndex) :
    (if a.1 then b.shiftStart μ (φ 0) (z 0 - ξ) (a.2.1 + σ) -
        b.shiftStart μ (φ 0) (z 0 - ξ) a.2.1 +
        b.shiftEnd μ N (φ 1) (z 1) (a.2.2 + σ) -
        b.shiftEnd μ N (φ 1) (z 1) a.2.2 else 0) ≤
      ((σ : ℝ) * (b.Q / b.width μ)) * b.shiftGradient μ N φ ξ z a +
        2 * D * b.Q / b.width μ ^ 2 := by
  obtain ⟨first, i, j⟩ := a
  have hσr : |(σ : ℝ)| = 1 := by exact_mod_cast hσ
  have hsq : ((σ : ℝ) / b.width μ) ^ 2 = 1 / b.width μ ^ 2 := by
    rw [div_pow, ← sq_abs (σ : ℝ), hσr, one_pow]
  cases first
  · simp only [ScStripFrame.shiftGradient, Bool.false_eq_true, ite_false, mul_zero, zero_add]
    exact div_nonneg (by positivity [b.hQ]) (sq_nonneg _)
  · let t := (σ : ℝ) / b.width μ
    let x := b.startHeight μ i - z 0 + ξ
    let y := b.endHeight μ N j - z 1
    have he₀ : b.startHeight μ (i + σ) - (z 0 - ξ) = x + t := by
      dsimp only [ScStripFrame.startHeight, x, t]
      rw [Int.cast_add, add_div]
      ring
    have he₁ : b.endHeight μ N (j + σ) - z 1 = y + t := by
      dsimp only [ScStripFrame.endHeight, y, t]
      rw [Int.cast_add, show (j : ℝ) + (σ : ℝ) - b.t * N =
        ((j : ℝ) - b.t * N) + σ from by ring]
      rw [add_div]
      ring
    have hx := (le_abs_self _).trans (sc_shift_taylor (hd 0) (hD 0) hD₀ x t)
    have hy := (le_abs_self _).trans (sc_shift_taylor (hd 1) (hD 1) hD₀ y t)
    have he : b.shiftStart μ (φ 0) (z 0 - ξ) (i + σ) -
        b.shiftStart μ (φ 0) (z 0 - ξ) i + b.shiftEnd μ N (φ 1) (z 1) (j + σ) -
        b.shiftEnd μ N (φ 1) (z 1) j =
        b.Q * ((φ 0 (x + t) - φ 0 x) + (φ 1 (y + t) - φ 1 y)) := by
      unfold ScStripFrame.shiftStart ScStripFrame.shiftEnd
      rw [he₀, he₁, show b.startHeight μ i - (z 0 - ξ) = x by dsimp only [x]; ring]
      dsimp only [y]
      push_cast
      ring
    simp only [ScStripFrame.shiftGradient, ite_true]
    rw [he]
    calc
      _ ≤ b.Q * (t * (deriv (φ 0) x + deriv (φ 1) y) + 2 * D * t ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hx, hy]) b.hQ.le
      _ = _ := by dsimp only [t]; rw [hsq]; ring

end FPPLattice

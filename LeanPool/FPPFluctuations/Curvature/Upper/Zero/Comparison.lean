/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Zero.Physical
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-! Ordered physical offers and the endpoint expense for a unit translation. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice Set
open scoped ENNReal

theorem upper_zero_strictMono_offer_diff (b : UpperZeroFrame) (μ : PtNorm 1) (hQ : 0 < b.Q) (hw : 0
  < b.gridWidth)
    {g : ℝ → ℝ} (hc : StrictConvexOn ℝ univ g) (hd : ∀ u, HasDerivAt g (deriv g u) u)
    {ξ : ℝ} (hξ : 0 < ξ) (s : ℝ) :
    StrictMono (fun i : ℤ =>
      b.shiftStart μ g (s - ξ) i - b.shiftStart μ g (s + ξ) i) := by
  let d (u : ℝ) := g (u + ξ) - g (u - ξ)
  have hder := hc.strictMonoOn_deriv (fun u _ => (hd u).differentiableAt)
  have hm : StrictMono d := by
    apply strictMono_of_deriv_pos
    intro u
    have h := ((hd (u + ξ)).comp u ((hasDerivAt_id u).add_const ξ)).sub
      ((hd (u - ξ)).comp u ((hasDerivAt_id u).sub_const ξ))
    have hh : HasDerivAt d (deriv g (u + ξ) - deriv g (u - ξ)) u := by
      convert h using 1 <;> first | rfl | simp only [mul_one]
    rw [hh.deriv]
    exact sub_pos.mpr (hder (mem_univ _) (mem_univ _) (by linarith only [hξ]))
  intro i j hij
  have harg : b.startHeight i - s < b.startHeight j - s :=
    sub_lt_sub_right (div_lt_div_of_pos_right (by exact_mod_cast hij) hw) _
  have hh (i : ℤ) :
      b.shiftStart μ g (s - ξ) i - b.shiftStart μ g (s + ξ) i =
        b.Q * d (b.startHeight i - s) := by
    unfold UpperZeroFrame.shiftStart d
    rw [show b.startHeight i - (s - ξ) = b.startHeight i - s + ξ by ring,
      show b.startHeight i - (s + ξ) = b.startHeight i - s - ξ by ring]
    ring
  simp only [hh]
  exact mul_lt_mul_of_pos_left (hm harg) hQ

private theorem upper_zero_taylor {g : ℝ → ℝ} {D : ℝ}
    (hd : ∀ u, HasDerivAt g (deriv g u) u)
    (hD : ∀ u v, |deriv g u - deriv g v| ≤ D * |u - v|) (hD₀ : 0 ≤ D) (x a : ℝ) :
    |g (x + a) - g x - a * deriv g x| ≤ D * a ^ 2 := by
  let f (u : ℝ) := g (x + a * u) - (a * u) * deriv g x
  have hf (u : ℝ) : HasDerivAt f (a * (deriv g (x + a * u) - deriv g x)) u := by
    have hu := (hasDerivAt_id u).const_mul a
    convert ((hd _).comp u (hu.const_add x)).sub (hu.mul_const (deriv g x)) using 1
    all_goals first | rfl | simp only [id_eq]; ring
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

theorem UpperZeroFrame.shift_delta_le_gradient (b : UpperZeroFrame) (μ : PtNorm 1) (hQ : 0 < b.Q)
    (φ : Fin 2 → ℝ → ℝ) (ξ : ℝ) (z : EuclideanSpace ℝ (Fin 2))
    {D : ℝ} (hd : ∀ i u, HasDerivAt (φ i) (deriv (φ i) u) u)
    (hD : ∀ i u v, |deriv (φ i) u - deriv (φ i) v| ≤ D * |u - v|)
    (hD₀ : 0 ≤ D) (σ : ℤ) (hσ : |σ| = 1) (a : ScOfferIndex) :
    (if a.1 then b.shiftStart μ (φ 0) (z 0 - ξ) (a.2.1 + σ) -
        b.shiftStart μ (φ 0) (z 0 - ξ) a.2.1 +
        b.shiftEnd μ (φ 1) (z 1) (a.2.2 + σ) -
        b.shiftEnd μ (φ 1) (z 1) a.2.2 else 0) ≤
      ((σ : ℝ) * (b.Q / b.gridWidth)) * b.shiftGradient φ ξ z a +
        2 * D * b.Q / b.gridWidth ^ 2 := by
  obtain ⟨first, i, j⟩ := a
  have hσr : |(σ : ℝ)| = 1 := by exact_mod_cast hσ
  have hsq : ((σ : ℝ) / b.gridWidth) ^ 2 = 1 / b.gridWidth ^ 2 := by
    rw [div_pow, ← sq_abs (σ : ℝ), hσr, one_pow]
  cases first
  · simp only [UpperZeroFrame.shiftGradient, Bool.false_eq_true, ite_false, mul_zero, zero_add]
    exact div_nonneg (by positivity [hQ]) (sq_nonneg _)
  · let t := (σ : ℝ) / b.gridWidth
    let x := b.startHeight i - z 0 + ξ
    let y := b.endHeight j - z 1
    have he₀ : b.startHeight (i + σ) - (z 0 - ξ) = x + t := by
      dsimp only [UpperZeroFrame.startHeight, x, t]
      rw [Int.cast_add, add_div]
      ring
    have he₁ : b.endHeight (j + σ) - z 1 = y + t := by
      dsimp only [UpperZeroFrame.endHeight, y, t]
      rw [Int.cast_add, show (j : ℝ) + (σ : ℝ) - b.offset =
        ((j : ℝ) - b.offset) + σ from by ring]
      rw [add_div]
      ring
    have hx := (le_abs_self _).trans (upper_zero_taylor (hd 0) (hD 0) hD₀ x t)
    have hy := (le_abs_self _).trans (upper_zero_taylor (hd 1) (hD 1) hD₀ y t)
    have he : b.shiftStart μ (φ 0) (z 0 - ξ) (i + σ) -
        b.shiftStart μ (φ 0) (z 0 - ξ) i + b.shiftEnd μ (φ 1) (z 1) (j + σ) -
        b.shiftEnd μ (φ 1) (z 1) j =
        b.Q * ((φ 0 (x + t) - φ 0 x) + (φ 1 (y + t) - φ 1 y)) := by
      unfold UpperZeroFrame.shiftStart UpperZeroFrame.shiftEnd
      rw [he₀, he₁, show b.startHeight i - (z 0 - ξ) = x by dsimp only [x]; ring]
      dsimp only [y]
      push_cast
      ring
    simp only [UpperZeroFrame.shiftGradient, ite_true]
    rw [he]
    calc
      _ ≤ b.Q * (t * (deriv (φ 0) x + deriv (φ 1) y) + 2 * D * t ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hx, hy]) hQ.le
      _ = _ := by dsimp only [t]; rw [hsq]; ring

theorem UpperZeroFrame.shift_comparison (b : UpperZeroFrame) (μ : PtNorm 1)
    (hk : |b.chart| ≤ 1) (hN : 2 ≤ b.length) (hQ : 0 < b.Q) (φ : Fin 2 → ℝ → ℝ) (ξ r : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (S : Finset ℤ) (σ : ℤ) (hσ : |σ| = 1)
    (ω ω' : Config 1) (a a' : ScOfferIndex)
    (ha : a.2.1 ∈ S)
    (hmin : ∀ t : ScOfferIndex, t.2.1 ∈ S →
      b.twoOfferReal μ φ ξ z (ω, r) a ≤ b.twoOfferReal μ φ ξ z (ω, r) t)
    (hmin' : ∀ t : ScOfferIndex,
      b.twoOfferReal μ φ ξ z (ω', r) a' ≤ b.twoOfferReal μ φ ξ z (ω', r) t)
    (hgeo : ∀ i j : ℤ, ∃ p : (latticeGraph 1).Walk (corVtx b.chart 0 i) (corVtx b.chart b.length j),
      p.IsPath ∧ corWalkIn (corStripEdges b.chart 0 b.length) p ∧ (walkCost ω p : ℝ≥0∞) =
        corTime b.chart 0 b.length ω (corVtx b.chart 0 i) (corVtx b.chart b.length j))
    (D : ℝ) (hD₀ : 0 ≤ D) (hd : ∀ i u, HasDerivAt (φ i) (deriv (φ i) u) u)
    (hD : ∀ i u v, |deriv (φ i) u - deriv (φ i) v| ≤ D * |u - v|) :
    let G := b.shiftStart μ (φ 0) (z 0 - ξ)
    let H := b.shiftStart μ (φ 0) (z 0 + ξ)
    let f := b.shiftEnd μ (φ 1) (z 1)
    let l := (2 * ξ * b.Q) * r
    let ch := corShiftCharge b.chart b.length S S G H f l ω
    ch ≠ ⊤ →
    (∀ (e : Bool) (i : S) (j : ℤ)
        (p : (latticeGraph 1).Walk (corVtx b.chart 0 i) (corVtx b.chart b.length j)),
        p.IsPath → corWalkIn (corStripEdges b.chart 0 b.length) p →
        (((if e then G i else H i + l) + (walkCost ω p : ℝ) + f j : ℝ) : EReal) =
          corBest b.chart b.length (↑S) (↑S) G H f l ω →
        corBest b.chart b.length univ univ G H f l ω' ≤
          corBest b.chart b.length (↑S) (↑S) G H f l ω + (ch : EReal) +
          ((if e then G (i + σ) - G i + f (j + σ) - f j else 0 : ℝ) : EReal)) →
    b.Q * b.twoOfferReal μ φ ξ z (ω', r) a' ≤
      b.Q * b.twoOfferReal μ φ ξ z (ω, r) a +
      (((σ : ℝ) * (b.Q / b.gridWidth)) * b.shiftGradient φ ξ z a +
        2 * D * b.Q / b.gridWidth ^ 2 + ch.toReal) := by
  dsimp only
  intro hch hc
  let G := b.shiftStart μ (φ 0) (z 0 - ξ)
  let H := b.shiftStart μ (φ 0) (z 0 + ξ)
  let f := b.shiftEnd μ (φ 1) (z 1)
  let l := (2 * ξ * b.Q) * r
  let ch := corShiftCharge b.chart b.length S S G H f l ω
  let C₀ := b.shiftOffset μ
  let M := b.Q * b.twoOfferReal μ φ ξ z (ω, r) a
  let M' := b.Q * b.twoOfferReal μ φ ξ z (ω', r) a'
  let Δ := if a.1 then G (a.2.1 + σ) - G a.2.1 + f (a.2.2 + σ) - f a.2.2 else 0
  have eq_best (ω₀ : Config 1) (I : Set ℤ) (u : ScOfferIndex) (hu : u.2.1 ∈ I)
      (hm : ∀ t : ScOfferIndex, t.2.1 ∈ I →
        b.twoOfferReal μ φ ξ z (ω₀, r) u ≤ b.twoOfferReal μ φ ξ z (ω₀, r) t) :
      corBest b.chart b.length I I G H f l ω₀ =
        ((b.Q * b.twoOfferReal μ φ ξ z (ω₀, r) u + C₀ : ℝ) : EReal) := by
    have he := upper_zero_corBest_eq_of_minimizer b.chart b.length hk (by exact_mod_cast hN) I G H
      f l ω₀ u hu
      (fun t ht => by
        rw [b.twoOfferReal_physical μ hk hN hQ φ ξ z (ω₀, r) u,
          b.twoOfferReal_physical μ hk hN hQ φ ξ z (ω₀, r) t]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (hm t ht) hQ.le) _)
    rw [he, b.twoOfferReal_physical μ hk hN hQ φ ξ z (ω₀, r) u]
  have hM : corBest b.chart b.length (↑S) (↑S) G H f l ω = ((M + C₀ : ℝ) : EReal) :=
    eq_best ω (↑S) a ha hmin
  have hM' : corBest b.chart b.length univ univ G H f l ω' = ((M' + C₀ : ℝ) : EReal) :=
    eq_best ω' univ a' (mem_univ _) (fun t _ => hmin' t)
  obtain ⟨q, hqPath, hqStrip, hqEq⟩ := hgeo a.2.1 a.2.2
  have hqCost := congrArg ENNReal.toReal hqEq
  rw [ENNReal.coe_toReal] at hqCost
  have hEq : (((if a.1 then G a.2.1 else H a.2.1 + l) +
      (walkCost ω q : ℝ) + f a.2.2 : ℝ) : EReal) = corBest b.chart b.length (↑S) (↑S) G H f l ω :=
        by
    rw [hM, hqCost, b.twoOfferReal_physical μ hk hN hQ φ ξ z (ω, r) a]
  have hh := hc a.1 ⟨a.2.1, ha⟩ a.2.2 q hqPath hqStrip hEq
  change corBest b.chart b.length univ univ G H f l ω' ≤
    corBest b.chart b.length (↑S) (↑S) G H f l ω + (ch : EReal) + (Δ : EReal) at hh
  rw [hM, hM', ← EReal.coe_ennreal_toReal (show ch ≠ ⊤ from hch),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hh
  have hdelt := b.shift_delta_le_gradient μ hQ φ ξ z hD₀ σ hσ a (hd := hd) (hD := hD)
  change Δ ≤ _ at hdelt
  change M' ≤ M + (_ + ch.toReal)
  linarith only [hh, hdelt]

end FPPCurvature

/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.ConcreteGeometry
public import LeanPool.OrdinaryChowla.PrimeTwist.LocalForm

/-!
# Uniform small powers for the geometric threshold

A single restriction on T gives both the central density budget and
the interpolation radius needed to undo normalization.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift Chowla

variable {n r C b : ℕ} {T Q Y h : ℝ}

/-- Smaller of the density gain and the dimension-dependent saving. -/
def geometryGain (r : ℕ) : ℝ := min densityGap (smallLoss r)

theorem geometryGain_pos (r : ℕ) : 0 < geometryGain r :=
  lt_min (by unfold densityGap; norm_num) (smallLoss_pos r)

theorem geometryGain_le (r : ℕ) : geometryGain r ≤ 1 :=
  (min_le_right _ _).trans (smallLoss_le r)

/-- Geometric gain divided by the cost parameter. -/
def geometryCut (r C : ℕ) : ℝ := geometryGain r / C

theorem geometryCut_pos (r : ℕ) (hC : 0 < C) : 0 < geometryCut r C :=
  div_pos (geometryGain_pos r) (Nat.cast_pos.mpr hC)

theorem geometryCut_power (hs : Scale Y Q n) (hC : 0 < C) (ht : 2 ≤ T)
    (hT : T ≤ (n : ℝ) ^ geometryCut r C) :
    T ^ C ≤ (n : ℝ) ^ geometryGain r := by
  have hN := hs.npos
  have hh := pow_le_pow_left₀ (by linarith) hT C
  rwa [← Real.rpow_mul_natCast hN.le, geometryCut,
    div_mul_cancel₀ _ (show (C : ℝ) ≠ 0 by positivity)] at hh

theorem power_inputs (hs : Scale Y Q n) (hC : 0 < C) (hb : 1 ≤ b) (ht : 2 ≤ T)
    (hT : T ^ C ≤ (n : ℝ) ^ geometryGain r) :
    T ^ C ≤ (n : ℝ) ^ densityGap ∧ T ≤ Y ^ smallLoss r ∧ T ≤ Y ^ b := by
  have hN : 1 ≤ (n : ℝ) := by linarith [hs.n16]
  have hy := hN.trans hs.size
  have h := (le_self_pow₀ (by linarith : 1 ≤ T) hC.ne').trans hT
  have he : T ≤ Y ^ smallLoss r := by
    apply h.trans
    exact (Real.rpow_le_rpow (zero_le_one.trans hN) hs.size (geometryGain_pos r).le).trans
      (Real.rpow_le_rpow_of_exponent_le hy (min_le_right _ _))
  refine ⟨hT.trans (Real.rpow_le_rpow_of_exponent_le hN (min_le_left _ _)), he, ?_⟩
  rw [← Real.rpow_natCast]
  exact he.trans (Real.rpow_le_rpow_of_exponent_le hy
    ((smallLoss_le _).trans (by exact_mod_cast hb)))

theorem output_radius (hs : Scale Y Q n) (N : ℕ) (hi : Poly.interpolation N ≤ Q)
    (hh : Q ^ 20 ≤ h) (hT : T ^ C ≤ (n : ℝ) ^ geometryGain r) :
    max 1 (Poly.interpolation N * T ^ C) < h := by
  have hN : 1 ≤ (n : ℝ) := by linarith [hs.n16]
  have hQ : 1 ≤ Q := by linarith [hs.q16]
  have hQ₀ := hs.qpos
  have h₁ : Q ≤ h := (le_self_pow₀ hQ (show 20 ≠ 0 by decide)).trans hh
  have h₂ : T ^ C ≤ 3 * Q := hT.trans ((Real.rpow_le_rpow_of_exponent_le hN
    (geometryGain_le r)).trans (by simpa only [Real.rpow_one] using hs.count))
  refine max_lt (by linarith [hs.q16]) ?_
  calc
    _ ≤ Poly.interpolation N * (3 * Q) :=
      mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans (Poly.interpolation_ge _))
    _ ≤ Q * (3 * Q) := mul_le_mul_of_nonneg_right hi (by positivity)
    _ = 3 * Q ^ 2 := by ring
    _ < Q * Q ^ 2 := mul_lt_mul_of_pos_right (by linarith [hs.q16]) (by positivity)
    _ = Q ^ 3 := by ring
    _ ≤ h := (pow_le_pow_right₀ hQ (by decide : 3 ≤ 20)).trans hh

variable {α ι : Type*} [Fintype α] {E : Edges ι} {X : ι → ℝ}
  {B : Bracket α} {D : ℝ}

/-- Initial chart data constructed from the positions and polynomial coefficients. -/
def initialCharts (N : ℕ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hB : B.Bounded D) (hh : 0 < h) :
    CentralLift.Charts ι α where
  pos := ⟨N, Q, 1, dyadicPrimes Q, X, 0, hp.hQ, zero_lt_one, hp.primes, hp.band, hp.sep⟩
  h := h
  hpos := hh
  B := B
  D := D
  hB := hB
  v := v
  z := z

omit [Fintype α] in
theorem nonempty_positions [Fintype ι] {P : Finset ℕ}
    (hp : Positions E X P Y Q) (hn : 0 < (P.card : ℝ))
    (hm : Y * (P.card : ℝ) ^ 2 ≤ T * countEdges E univ univ) : Nonempty ι := by
  classical
  by_contra! h
  have hy := hp.ypos
  have hu : (univ : Finset ι) = ∅ := by ext x; exact isEmptyElim x
  rw [countEdges, hu, sum_empty, Nat.cast_zero, mul_zero] at hm
  exact (by positivity : 0 < Y * (P.card : ℝ) ^ 2).not_ge hm

end Chowla.PrimeTwist.Spectrum

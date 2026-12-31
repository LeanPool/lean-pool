/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Ehrenfest.Motion

/-! # A stationary intensity center from Ehrenfest -/

@[expose] public section

namespace C19Airy

noncomputable section

open Ehrenfest MeasureTheory UnitAddTorus
open scoped ComplexConjugate Ehrenfest

private theorem bond_neg_argument (d : LeanEinstein.V37Substrate.C19Neighbor) (x : Torus) :
    bond d (-x) = conj (bond d x) := by
  obtain ⟨u, rfl⟩ := torus_lift_surjective x
  have hn : -toTorus u = toTorus (-u) := by
    funext a
    exact (QuotientAddGroup.mk_neg _ _).symm
  rw [hn]
  unfold bond
  rw [monomial_on_lift, monomial_on_lift, ← Complex.exp_conj]
  congr 1
  have hp : LeanDirac.latticePhase (radians (-u)) (offset d) =
      -LeanDirac.latticePhase (radians u) (offset d) := by
    simp only [LeanDirac.latticePhase, radians, Pi.neg_apply, mul_neg, neg_mul,
        Finset.sum_neg_distrib]
  rw [hp]
  simp

theorem energy_even (x : Torus) : energySq (-x) = energySq x := by
  unfold energySq spatial
  simp_rw [bond_neg_argument, Complex.conj_re]

theorem momentum_odd (a : Fin 3) (x : Torus) :
    momentumSymbol a (-x) = - momentumSymbol a x := by
  unfold momentumSymbol
  simp_rw [bond_neg_argument, Complex.conj_im, mul_neg, Finset.sum_neg_distrib, neg_div]

theorem velocity_odd (dt : ℝ) (a : Fin 3) (x : Torus) :
    velocity dt a (-x) = - velocity dt a x := by
  unfold velocity rate
  rw [energy_even, momentum_odd, mul_neg, neg_div]

theorem odd_velocity_integral (dt : ℝ) (a : Fin 3) {F : Spectrum}
    (heven : ∀ x : Torus, Complex.normSq (F (-x)) = Complex.normSq (F x)) :
    (∫ x : Torus, Complex.normSq (F x) * velocity dt a x) = 0 := by
  let f : Torus → ℝ := fun x => Complex.normSq (F x) * velocity dt a x
  have h := MeasureTheory.integral_neg_eq_self f (volume : Measure Torus)
  change (∫ x : Torus, f (-x)) = ∫ x : Torus, f x at h
  simp_rw [f, heven, velocity_odd, mul_neg] at h
  rw [MeasureTheory.integral_neg] at h
  linarith

/-- Even spectral power fixes the literal normalized Ehrenfest center at every
committed C19 tick, even when the phase of the preparation is not even. -/
theorem center_fixed (dt : ℝ) (hs : StableStep dt) {a : Fin 3}
    {F : Spectrum} (smooth : AxisSmooth a F)
    (heven : ∀ x : Torus, Complex.normSq (F (-x)) = Complex.normSq (F x))
    (n : ℕ) :
    center a (packetAt dt F n) = center a (packetAt dt F 0) := by
  rw [lattice_motion dt hs smooth n, mean, odd_velocity_integral dt a heven]
  simp

end
end C19Airy

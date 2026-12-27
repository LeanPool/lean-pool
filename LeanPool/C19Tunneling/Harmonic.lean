/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanTunnelingDerivation. -/
module

public import LeanPool.C19Tunneling.Tangent

/-! # Both native harmonic profile equations and a necessary radial balance -/

@[expose] public section
namespace Tunneling

noncomputable section

open Stage1Native.SharedAction LeanEinstein.Stage1.InfiniteDynamics
open scoped ComplexConjugate

/-- The two native balance rows for a rotating matter profile and static chi. -/
def HarmonicProfile (freqSq : ℝ) (p a : Profile) : Prop :=
  ∀ i, matterGrad p a i = (freqSq : ℂ) * p i ∧ regulatorGrad p a i = 0

/-- The static axial shape must satisfy its own full Euler row. Equality of
just the Psi outputs cannot discharge that requirement. -/
theorem harmonic_step_iff {h freqSq : ℝ} (hh : h ≠ 0) {z : ℂ}
    (phase : z + conj z = 2 - (h : ℂ) ^ 2 * (freqSq : ℂ)) (p a : Profile) :
    next h (planarState (scale (conj z) p) a) (planarState p a) =
      planarState (scale z p) a ↔ HarmonicProfile freqSq p a := by
  rw [native_planar_step]
  have hh₂ : (h : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hh)
  constructor
  · intro he i
    have hm := congrArg (fun q : Field => q.psi (fun _ => i) 1) he
    have hc := congrArg (fun q : Field => q.chi (fun _ => i) 0) he
    change 2 * p i - conj z * p i - (h : ℂ) ^ 2 * matterGrad p a i = z * p i at hm
    change 2 * a i - a i - (h : ℂ) ^ 2 * regulatorGrad p a i = a i at hc
    have m0 : (h : ℂ) ^ 2 * (matterGrad p a i - (freqSq : ℂ) * p i) = 0 := by
      linear_combination -hm - p i * phase
    have c0 : (h : ℂ) ^ 2 * regulatorGrad p a i = 0 := by linear_combination -hc
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp m0).resolve_left hh₂),
      (mul_eq_zero.mp c0).resolve_left hh₂⟩
  · intro hp
    apply congrArg₂ planarState
    · funext i
      change 2 * p i - conj z * p i - (h : ℂ) ^ 2 * matterGrad p a i = z * p i
      rw [(hp i).1]
      linear_combination -p i * phase
    · funext i
      change 2 * a i - a i - (h : ℂ) ^ 2 * regulatorGrad p a i = a i
      rw [(hp i).2]
      ring

/-- At any real axial value the matter row determines its area load in the
chi row. Multiplication by the radius keeps the identity valid at zero too. -/
theorem radial_balance {freqSq R : ℝ} {p a : Profile} {i : ℤ} (ha : a i = (R : ℂ))
    (hm : matterGrad p a i = (freqSq : ℂ) * p i) :
    (R : ℂ) * regulatorGrad p a i = (R : ℂ) * lineLap a i +
      ((R ^ 2 * wellSlope (R ^ 2) +
        Complex.normSq (p i) * (freqSq - Complex.normSq (p i)) : ℝ) : ℂ) := by
  unfold regulatorGrad matterGrad at *
  rw [ha] at hm ⊢
  simp only [Complex.normSq_ofReal, Complex.conj_ofReal, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub] at hm ⊢
  rw [show R * R = R ^ 2 by ring]
  have hnorm := Complex.mul_conj (p i)
  linear_combination conj (p i) * hm - ((R : ℂ) ^ 2 + (Complex.normSq (p i) : ℂ) - freqSq) * hnorm

theorem plateau_load {freqSq R : ℝ} {p a : Profile} {i : ℤ}
    (hp : HarmonicProfile freqSq p a) (ha : a i = (R : ℂ)) (hLap : lineLap a i = 0) :
    Complex.normSq (p i) * (freqSq - Complex.normSq (p i)) = -R ^ 2 * wellSlope (R ^ 2) := by
  have h := radial_balance ha (hp i).1
  simp only [(hp i).2, hLap, mul_zero, zero_add] at h
  have hReal : 0 = R ^ 2 * wellSlope (R ^ 2) +
      Complex.normSq (p i) * (freqSq - Complex.normSq (p i)) := by
    exact_mod_cast h
  linarith

/-- The weak-density part of the load curve is injective. -/
theorem load_injective {freqSq x y : ℝ} (hx : 2 * x < freqSq) (hy : 2 * y < freqSq)
    (h : x * (freqSq - x) = y * (freqSq - y)) : x = y := by
  have hp : (x - y) * (freqSq - x - y) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hp with hxy | hgap
  · exact sub_eq_zero.mp hxy
  · linarith

end

end Tunneling

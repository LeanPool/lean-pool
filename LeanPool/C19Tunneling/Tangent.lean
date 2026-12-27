/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanTunnelingDerivation. -/
module

public import LeanPool.C19Tunneling.Native

/-! # Reciprocal action response and the matter tangent on axial data -/

@[expose] public section
namespace Tunneling

noncomputable section

open Stage1Native.SharedAction LeanEinstein.Stage1.InfiniteDynamics
open scoped ComplexConjugate

/-- Multiply a planar profile by one complex factor. -/
def scale (z : ℂ) (p : Profile) : Profile := fun i => z * p i

theorem lineLap_scale (z : ℂ) (p : Profile) (i : ℤ) :
    lineLap (scale z p) i = z * lineLap p i := by simp [lineLap, scale]; ring

theorem weighted_scale (z : ℂ) (p a : Profile) :
    weighted (scale z p) a = scale z (weighted p a) := by
  funext i
  simp [weighted, scale]
  ring

/-- The linear matter gradient at zero probe amplitude and the supplied chi profile. -/
def tangentGrad (p a : Profile) (i : ℤ) : ℂ :=
  (Complex.normSq (a i) : ℂ) * p i + conj (a i) * lineLap (weighted p a) i / 361

/-- The quadratic regulator load created by the transverse matter probe. -/
def probeLoad (p a : Profile) (i : ℤ) : ℂ :=
  (Complex.normSq (p i) : ℂ) * a i + conj (p i) * lineLap (weighted p a) i / 361

/-- The regulator gradient at zero matter amplitude. -/
def backgroundGrad (a : Profile) (i : ℤ) : ℂ :=
  (wellSlope (Complex.normSq (a i)) : ℂ) * a i + lineLap a i

/-- Differentiation is about zero matter in this sector. The retained cubic
term is exact on the declared perturbation, for any complex axial chi. -/
theorem matter_scale (e : ℝ) (p a : Profile) (i : ℤ) :
    matterGrad (scale e p) a i = (e : ℂ) * tangentGrad p a i +
      (e : ℂ) ^ 3 * (Complex.normSq (p i) : ℂ) * p i := by
  unfold matterGrad tangentGrad
  rw [weighted_scale, lineLap_scale]
  simp only [scale, Complex.normSq_mul, Complex.normSq_ofReal, Complex.ofReal_add,
    Complex.ofReal_mul]
  ring

/-- The first nonzero reciprocal chi response is quadratic, with its full
spatial area contribution and its original spring preserved. -/
theorem regulator_scale (e : ℝ) (p a : Profile) (i : ℤ) :
    regulatorGrad (scale e p) a i = backgroundGrad a i + (e : ℂ) ^ 2 * probeLoad p a i := by
  unfold regulatorGrad backgroundGrad probeLoad
  rw [weighted_scale, lineLap_scale]
  simp only [scale, Complex.normSq_ofReal, Complex.ofReal_add, Complex.ofReal_mul,
    map_mul, Complex.conj_ofReal]
  ring

theorem unit_matter_phase {z : ℂ} (hz : Complex.normSq z = 1) (p a : Profile) (i : ℤ) :
    matterGrad (scale z p) a i = z * matterGrad p a i := by
  unfold matterGrad
  rw [weighted_scale, lineLap_scale]
  simp [scale, Complex.normSq_mul, hz]
  ring

theorem unit_regulator_phase {z : ℂ} (hz : Complex.normSq z = 1) (p a : Profile) (i : ℤ) :
    regulatorGrad (scale z p) a i = regulatorGrad p a i := by
  unfold regulatorGrad
  rw [weighted_scale, lineLap_scale]
  have hu : conj z * z = 1 := by rw [mul_comm, Complex.mul_conj, hz, Complex.ofReal_one]
  simp only [scale, hz, one_mul, map_mul]
  rw [show conj z * conj (p i) * (z * lineLap (weighted p a) i) =
      (conj z * z) * (conj (p i) * lineLap (weighted p a) i) by ring, hu, one_mul]

theorem native_matter_response (h e : ℝ) (p₀ p a₀ a : Profile) (i : CubicSite) :
    (next h (planarState (scale e p₀) a₀) (planarState (scale e p) a)).psi i 1 =
      (e : ℂ) * step h p₀ p (tangentGrad p a) (i 2) -
        (h : ℂ) ^ 2 * (e : ℂ) ^ 3 * (Complex.normSq (p (i 2)) : ℂ) * p (i 2) := by
  rw [native_planar_step]
  change step h (scale e p₀) (scale e p) (matterGrad (scale e p) a) (i 2) = _
  unfold step
  rw [matter_scale]
  simp only [scale]
  ring

theorem native_regulator_response (h e : ℝ) (p₀ p a₀ a : Profile) (i : CubicSite) :
    (next h (planarState (scale e p₀) a₀) (planarState (scale e p) a)).chi i 0 =
      step h a₀ a (backgroundGrad a) (i 2) - (h : ℂ) ^ 2 * (e : ℂ) ^ 2 * probeLoad p a (i 2) := by
  rw [native_planar_step]
  change step h a₀ a (regulatorGrad (scale e p) a) (i 2) = _
  unfold step
  rw [regulator_scale]
  ring

end

end Tunneling

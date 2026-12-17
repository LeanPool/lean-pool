/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanMetricDerivation at commit
8b01b216ff3f9ea58f01e04bce61d60f05f3f103.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Frozen spatial response of the C19 lattice -/

@[expose] public section
namespace LeanMetric
open Filter Topology
noncomputable section

/-- Frozen C19 spatial polynomial in the normalization of RadioBandDelay.poly.
The spatial variable f is 24 (1 - cos q) / 361 for an axial plane wave. -/
def frozenPoly (y p m k f : ℝ) : ℝ :=
  y * f ^ 2 / 2 - (y * k + (1 / 2 + p) * m) * f + m * k

/-- Variation of the frozen characteristic polynomial with respect to its loads at fixed `f`. -/
def fixedLoadTerm (y p m k f dy dp dm dk : ℝ) : ℝ :=
  dy * f ^ 2 / 2 - (dy * k + y * dk + dp * m + (1 / 2 + p) * dm) * f + dm * k + m * dk

/-- Differentiate along a local preparation, not along the frequency axis.
This requires an actual differentiable shell through the point. -/
theorem frozenTangent {y p m k f : ℝ → ℝ} {dy dp dm dk df a : ℝ}
    (hy : HasDerivAt y dy a) (hp : HasDerivAt p dp a)
    (hm : HasDerivAt m dm a) (hk : HasDerivAt k dk a)
    (hf : HasDerivAt f df a)
    (shell : ∀ᶠ t in 𝓝 a, frozenPoly (y t) (p t) (m t) (k t) (f t) = 0) :
    (y a * f a - y a * k a - (1 / 2 + p a) * m a) * df +
      fixedLoadTerm (y a) (p a) (m a) (k a) (f a) dy dp dm dk = 0 := by
  have h := ((((hy.mul (hf.pow 2)).div_const 2).sub
    (((hy.mul hk).add ((hp.const_add (1/2)).mul hm)).mul hf)).add (hm.mul hk))
  have zero : HasDerivAt (fun t => frozenPoly (y t) (p t) (m t) (k t) (f t)) 0 a :=
    (hasDerivAt_const a (0:ℝ)).congr_of_eventuallyEq shell
  have e := h.unique zero
  simp only [Pi.pow_apply, Pi.add_apply, Pi.mul_apply] at e
  unfold fixedLoadTerm
  convert e using 1
  ring

/-- At vacuum in the source-free exterior, dy = -φ, dm = φ and dp = dk = 0.
Both branches use fixed absolute update frequencies. -/
theorem exteriorResponses (m k φ u v : ℝ) (distinct : m ≠ k)
    (light : ((1 / 2) * (2 * k) - (1 / 2) * k - (1 / 2 + 0) * m) * u +
      fixedLoadTerm (1 / 2) 0 m k (2 * k) (-φ) 0 φ 0 = 0)
    (matter : ((1 / 2) * (2 * m) - (1 / 2) * k - (1 / 2 + 0) * m) * v +
      fixedLoadTerm (1 / 2) 0 m k (2 * m) (-φ) 0 φ 0 = 0) :
    u = 0 ∧ v = 2 * φ * (1 + 2 * m) := by
  unfold fixedLoadTerm at *
  constructor
  · apply (mul_eq_zero.mp (show (m-k)*u = 0 by linear_combination -2*light)).resolve_left
    exact sub_ne_zero.mpr distinct
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (m-k)*(v-2*φ*(1+2*m)) = 0 by
      linear_combination 2*matter)).resolve_left
    exact sub_ne_zero.mpr distinct

/-- Differentiate a spatial scale times the reference pitch evaluated
at a locally rescaled frequency. Both scales equal one at zero dent. -/
theorem scaleResponse {length rate q : ℝ → ℝ} {h l w v : ℝ}
    (a : length 0 = 1) (b : rate 0 = 1)
    (hl : HasDerivAt length h 0) (hr : HasDerivAt rate l 0)
    (hq : HasDerivAt q v w) :
    HasDerivAt (fun s => length s * q (w * rate s)) (h * q w + l * (w * v)) 0 := by
  have ht : HasDerivAt q v (w * rate 0) := by simpa [b] using hq
  have hc := hl.mul (ht.comp 0 (hr.const_mul w))
  change HasDerivAt (fun s => length s * q (w * rate s))
    (h * q (w * rate 0) + length 0 * (v * (w * l))) 0 at hc
  rw [a,b,mul_one] at hc
  convert hc using 1
  ring

/-- Two unchanged light pitches with independent scale responses force both
scale derivatives to vanish. A shifted matter pitch then excludes this ansatz. -/
theorem scaleObstruction {q₁ q₂ q₃ r₁ r₂ r₃ d : ℝ}
    (indep : q₁ * r₂ - q₂ * r₁ ≠ 0) (changed : d ≠ 0) :
    ¬ ∃ h l : ℝ, h * q₁ + l * r₁ = 0 ∧ h * q₂ + l * r₂ = 0 ∧ h * q₃ + l * r₃ = d := by
  rintro ⟨h,l,e₁,e₂,e₃⟩
  have hh : (q₁*r₂-q₂*r₁)*h = 0 := by linear_combination r₂*e₁-r₁*e₂
  have hl : (q₁*r₂-q₂*r₁)*l = 0 := by linear_combination q₁*e₂-q₂*e₁
  rw [(mul_eq_zero.mp hh).resolve_left indep, (mul_eq_zero.mp hl).resolve_left indep] at e₃
  exact changed (by simpa using e₃.symm)

/-- For nonzero population even the light rows may shift. The three rows of
(pitch, frequency times inverse group speed, preparation response) must then
have zero determinant for a common rescaling to be possible. -/
theorem sharedScaleTest (q₁ q₂ q₃ r₁ r₂ r₃ d₁ d₂ d₃ : ℝ)
    (model : ∃ h l : ℝ, h * q₁ + l * r₁ = d₁ ∧ h * q₂ + l * r₂ = d₂ ∧ h * q₃ + l * r₃ = d₃) :
    (q₁ * r₂ - q₂ * r₁) * d₃ + (q₂ * r₃ - q₃ * r₂) * d₁ + (q₃ * r₁ - q₁ * r₃) * d₂ = 0 := by
  obtain ⟨h,l,rfl,rfl,rfl⟩ := model
  ring

/-- Transfer the differentiated shell to the actual pitch in the open band. -/
theorem pitchTangent {q : ℝ → ℝ} {v a D R : ℝ} (hq : HasDerivAt q v a)
    (simple : D ≠ 0) (inside : Real.sin (q a) ≠ 0)
    (shell : D * deriv (fun s => 24 * (1 - Real.cos (q s)) / 361) a + R = 0) :
    v = -361 * R / (24 * Real.sin (q a) * D) := by
  have h := (((hq.cos.const_sub 1).const_mul 24).div_const 361)
  rw [h.deriv] at shell
  apply (eq_div_iff (by exact mul_ne_zero (mul_ne_zero (by norm_num) inside) simple)).mpr
  linear_combination 361*shell

/-- The scalar sine propagator used for the two empty-background rows.
The zero-frequency mode has a separate linear-in-time solution. -/
theorem sineKernel (x t : ℝ) :
    Real.sin (t + 2 * x) = 2 * Real.cos x * Real.sin (t + x) - Real.sin t := by
  rw [show t+2*x = t+x+x by ring, Real.sin_add, Real.sin_add t, Real.cos_add]
  linear_combination -Real.sin t * Real.sin_sq_add_cos_sq x

end
end LeanMetric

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

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Metric.GapTest
public import LeanPool.LatticeDiracDerivation.Metric.Dispersion

/-! # Removing the zero-momentum contribution -/

@[expose] public section
namespace LeanMetric
open Filter Topology
noncomputable section

/-- The two loads left after subtraction of the zero-momentum loads.
X is half the spatial symbol F. The argument of m11 is the
amplitude p, whose square is the population. -/
theorem separatedSymbol (r p M K X : ℝ) :
    frozenPoly (r ^ 2 / 722) (p ^ 2 / 722) M K (2 * X) =
      (K - X * m11 p) * (M - X * m22 r) - (X * mix r p) ^ 2 := by
  unfold frozenPoly m11 m22 mix
  ring

/-- The same determinant as the native rotating update, with each temporal
shift equal to twice the corresponding cosine difference. -/
theorem separatedRotating (a b : ℂ) (r p X x : ℝ) :
    4 * frozenPoly (r ^ 2 / 722) (p ^ 2 / 722) (shift b x / 2) (shift a x / 2) (2 * X) =
      det a b r p (2 * X) x := by
  rw [separatedSymbol]
  unfold det
  ring

/-- Give the two rest terms arbitrary values. Removing them from every
direction leaves precisely the original bond stiffness. -/
theorem restSubtraction (r p A B X u v : ℝ) :
    (A + X * m11 p) * u ^ 2 - 2 * X * mix r p * u * v + (B + X * m22 r) * v ^ 2 -
      (A * u ^ 2 + B * v ^ 2) = X * stiffness r p u v := by
  rw [matrix_form]
  ring

theorem commonAfterRest (r p A B X : ℝ) (moving : X ≠ 0) :
    (∃ c : ℝ, ∀ u v : ℝ,
      (A + X * m11 p) * u ^ 2 - 2 * X * mix r p * u * v + (B + X * m22 r) * v ^ 2 -
        (A * u ^ 2 + B * v ^ 2) = X * (c * (u ^ 2 + v ^ 2))) ↔ p = 0 ∧ r ^ 2 = 361 := by
  simp only [restSubtraction, mul_right_inj' moving]
  exact scalar_iff r p

/-- On one link the variable coefficient can be put in flux form.
The remaining term is diagonal and must be included in a constant-field test. -/
theorem fluxLink (a b u v : ℂ) :
    a * (u - v) + (a * u - b * v) = (a + b) * (u - v) + (a - b) * u := by ring

/-- The background profile solves the discrete source equation. The
diagonal correction cancels the core population term at first order. -/
theorem balancedFlux {ι : Type} [Fintype ι] (w φ v : ι → ℂ) (a u P : ℂ)
    (profile : 2 * ∑ i, w i * (a - φ i) = P) :
    (2 * a - P / 361) * u + (2 / 361)*∑ i, w i * (a * (u - v i) + (a * u - φ i * v i)) =
      2 * a * u + (2 / 361)*∑ i, w i * ((a + φ i) * (u - v i)) := by
  simp_rw [fluxLink, mul_add, ← mul_assoc, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, ← profile]
  ring

/-- At vacuum the first derivative of the matter pitch load comes in
two pieces. The absolute frequency is held fixed. The response of the
rest load alone is φ. The residual is proportional to the spatial symbol. -/
theorem exteriorSplit (m k φ u v : ℝ) (distinct : m ≠ k)
    (light : ((1 / 2) * (2 * k) - (1 / 2) * k - (1 / 2 + 0) * m) * u +
      fixedLoadTerm (1 / 2) 0 m k (2 * k) (-φ) 0 φ 0 = 0)
    (matter : ((1 / 2) * (2 * m) - (1 / 2) * k - (1 / 2 + 0) * m) * v +
      fixedLoadTerm (1 / 2) 0 m k (2 * m) (-φ) 0 φ 0 = 0) :
    u / 2 = 0 ∧ v / 2 - φ = 2 * φ * m := by
  obtain ⟨hu,hv⟩ := exteriorResponses m k φ u v distinct light matter
  rw [hu,hv]
  constructor <;> ring

/-- An independently varying matter rest angle is allowed. Eliminate
the arbitrary local mass using the same shell at zero momentum. rate is
the inverse lapse, and scale is the inverse spatial length factor. -/
theorem subtractedTangent {rate scale q γ : ℝ → ℝ} {l h d g ω : ℝ}
    (hr : HasDerivAt rate l 0) (hs : HasDerivAt scale (-h) 0)
    (hq : HasDerivAt q d 0) (hg : HasDerivAt γ g 0)
    (r0 : rate 0 = 1) (s0 : scale 0 = 1)
    (shell : ∀ᶠ s in 𝓝 (0 : ℝ),
      Real.cos (γ s * rate s) - Real.cos (ω * rate s) =
        12 * (1 - Real.cos (q s * scale s)) / 361) :
    (12 / 361) * Real.sin (q 0) * d + g * Real.sin (γ 0) =
      h * (12 / 361) * (q 0) * Real.sin (q 0) +
      l * (ω * Real.sin ω - γ 0 * Real.sin (γ 0)) := by
  have lhs := (hg.mul hr).cos.sub (hr.const_mul ω).cos
  have rhs := (((hq.mul hs).cos.const_sub 1).const_mul 12).div_const 361
  have e := lhs.unique (rhs.congr_of_eventuallyEq shell)
  simp only [Pi.mul_apply, r0, s0, mul_one] at e
  linear_combination -e

/-- Compatibility of leading long-wave coefficients with a free rest
term. The inverse lapse would have to move in the opposite direction
from the model's radius clock for a positive dent. -/
theorem freeRestLeading (h l : ℝ) (light : h + l = 0)
    (matter : 2 * Real.sin (Real.pi / 3) = 2 * h * Real.sin (Real.pi / 3) +
      l * (Real.sin (Real.pi / 3) + Real.pi / 3 * Real.cos (Real.pi / 3))) :
    l < 0 ∧ h = -l := by
  have hh : h = -l := by linarith
  have bound := gapAngleBound
  have pos : 0 < Real.sin (Real.pi/3) := by rw [Real.sin_pi_div_three]; positivity
  rw [hh] at matter
  refine ⟨?_,hh⟩
  by_contra! hn
  nlinarith [mul_le_mul_of_nonneg_left bound.le hn]

/-- At the next coefficient the light equation alone forces h=l=0,
which contradicts the first nonconstant matter coefficient. -/
theorem freeRestMismatch (h l : ℝ) (light : h + l = 0)
    (nextLight : (361 / 36) * h + (1 / 3) * l = 0) :
    2 * Real.sin (Real.pi / 3) ≠ 2 * h * Real.sin (Real.pi / 3) +
      l * (Real.sin (Real.pi / 3) + Real.pi / 3 * Real.cos (Real.pi / 3)) := by
  intro eq
  linarith [(freeRestLeading h l light eq).1]

end
end LeanMetric

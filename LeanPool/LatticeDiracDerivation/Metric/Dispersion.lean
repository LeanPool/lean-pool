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
public import LeanPool.LatticeDiracDerivation.Metric.Evolution

/-! # Time shifts in the rotating frame -/

@[expose] public section
namespace LeanMetric
open LeanGauge LeanDirac
noncomputable section
variable {S : Type}

open Filter Topology

/-- Point on the complex unit circle at angle `x`. -/
def circle (x : ℝ) : ℂ := ⟨Real.cos x, Real.sin x⟩

/-- Real temporal symbol obtained by subtracting the shifted carrier from the unshifted one. -/
def shift (a : ℂ) (x : ℝ) := 2 * (a.re * (1 - Real.cos x) + a.im * Real.sin x)

theorem carrier (a : ℂ) (x : ℝ) :
    a + star a - (a * circle x + star a * star (circle x)) = (shift a x : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
    simp [circle, shift, Complex.mul_re]
    ring
  · rw [Complex.ofReal_im]
    simp [circle, Complex.mul_im]
    ring

/-- One step of a rotating field at phase increment `x`, with load `m`,
diagonal coefficient `d`, and coupling coefficient `c`. -/
def RotatingRow (a U V : ℂ) (x h L m d c : ℝ) : Prop :=
  a * (circle x * U) = 2 * U - star a * (star (circle x) * U) +
    (h : ℂ) ^ 2 * (-(m : ℂ) * U - L * ((d : ℂ) * U - c * V))

/-- The regulator and matter rows at a common spatial eigenvalue and phase increment. -/
def CoupledRows (a b U V : ℂ) (r p x h L : ℝ) : Prop :=
  RotatingRow a U V x h L (massA r p) (m11 p) (mix r p) ∧
    RotatingRow b V U x h L (massB r p) (m22 r) (mix r p)

/-- Harmonic test of one row after removing the known carrier phase. -/
theorem row (a U V : ℂ) (x h L m d c : ℝ)
    (ha : a + star a = 2 - (h : ℂ) ^ 2 * m) :
    RotatingRow a U V x h L m d c ↔
    ((shift a x - h ^ 2 * L * d : ℝ) : ℂ) * U + ((h ^ 2 * L * c : ℝ) : ℂ) * V = 0 := by
  unfold RotatingRow
  push_cast
  rw [← carrier]
  constructor
  · intro e
    linear_combination U * ha - e
  · intro e
    linear_combination U * ha - e

/-- Determinant of the two-field dispersion system at phase increment `x` and scale `t`. -/
def det (a b : ℂ) (r p t x : ℝ) :=
  (shift a x - t * m11 p) * (shift b x - t * m22 r) - (t * mix r p) ^ 2

theorem eliminate (A B C : ℝ) (U V : ℂ) (ne : U ≠ 0 ∨ V ≠ 0)
    (e : (A : ℂ) * U + C * V = 0) (f : (B : ℂ) * V + C * U = 0) : A * B - C ^ 2 = 0 := by
  apply Complex.ofReal_injective
  push_cast
  rcases ne with u|v
  · apply mul_right_cancel₀ u
    linear_combination (B:ℂ)*e - (C:ℂ)*f
  · apply mul_right_cancel₀ v
    linear_combination (A:ℂ)*f - (C:ℂ)*e

theorem dispersion (a b U V : ℂ) (r p x h L : ℝ)
    (ha : a + star a = 2 - (h : ℂ) ^ 2 * massA r p)
    (hb : b + star b = 2 - (h : ℂ) ^ 2 * massB r p)
    (ne : U ≠ 0 ∨ V ≠ 0) (rows : CoupledRows a b U V r p x h L) :
    det a b r p (h ^ 2 * L) x = 0 :=
  eliminate _ _ _ U V ne ((row a U V x h L _ _ _ ha).mp rows.1)
    ((row b V U x h L _ _ _ hb).mp rows.2)

theorem shift_slope (a : ℂ) (x : ℝ → ℝ) (s : ℝ) (hx : HasDerivAt x s 0)
    (hz : x 0 = 0) : HasDerivAt (fun k => shift a (x k)) (2 * a.im * s) 0 := by
  simpa [shift, hz, mul_assoc] using!
    ((((hx.cos.const_sub 1).const_mul a.re).add (hx.sin.const_mul a.im)).const_mul 2)

/-- The slope is measured relative to the rotating fields. Only positive
wavenumbers need obey the determinant equation. -/
theorem slow (a b : ℂ) (r p : ℝ) (ha : a.im ≠ 0) (hb : b.im ≠ 0)
    (x t : ℝ → ℝ) (s : ℝ) (hx : HasDerivAt x s 0) (hz : x 0 = 0)
    (ht : HasDerivAt t 0 0) (h0 : t 0 = 0)
    (eq : ∀ᶠ k in 𝓝[>] (0 : ℝ), det a b r p (t k) (x k) = 0) : s = 0 := by
  have sub (c : ℂ) (m : ℝ) :
      Tendsto (fun k => k⁻¹ * (shift c (x k) - t k*m)) (𝓝[>] 0) (𝓝 (2*c.im*s)) := by
    simpa [hz,h0,smul_eq_mul,show shift c 0 = 0 by simp [shift]] using
      ((shift_slope c x s hx hz).sub (ht.mul_const m)).tendsto_slope_zero_right
  have l : Tendsto (fun k => k⁻¹*(t k*mix r p)) (𝓝[>] 0) (𝓝 0) := by
    simpa [h0,smul_eq_mul] using (ht.mul_const (mix r p)).tendsto_slope_zero_right
  have h := ((sub a (m11 p)).mul (sub b (m22 r))).sub (l.pow 2)
  have z : Tendsto (fun _ : ℝ => (0:ℝ)) (𝓝[>] 0) (𝓝 (2*a.im*s*(2*b.im*s)-0^2)) := by
    apply h.congr'
    filter_upwards [eq] with k e
    unfold det at e
    linear_combination k⁻¹^2 * e
  have e := tendsto_nhds_unique z tendsto_const_nhds
  by_contra hn
  have ne : 2*a.im*s*(2*b.im*s) ≠ 0 := by positivity
  exact ne (by simpa using e)

/-- Axial C19 spatial symbol multiplied by the square of the time step `h`. -/
def axial (h k : ℝ) := h ^ 2 * (24 * (1 - Real.cos k))

theorem axial_slow (a b : ℂ) (r p h : ℝ) (ha : a.im ≠ 0) (hb : b.im ≠ 0)
    (x : ℝ → ℝ) (s : ℝ) (hx : HasDerivAt x s 0) (hz : x 0 = 0)
    (eq : ∀ᶠ k in 𝓝[>] (0 : ℝ), det a b r p (axial h k) (x k) = 0) : s = 0 := by
  apply slow a b r p ha hb x (axial h) s hx hz _ _ eq
  · simpa [axial] using! ((((hasDerivAt_id' (0:ℝ)).cos.const_sub 1).const_mul 24).const_mul (h^2))
  · simp [axial]

end
end LeanMetric

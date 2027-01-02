/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Legendre
public import LeanPool.Gichev.Three.DivDiff

/-!
# Expansions for the perturbed Legendre modes
-/

@[expose] public section

noncomputable section
namespace SplitRoots
open Polynomial ForgetDB.Harmonics.Angular Filter Topology

/-- The ratio of the second derivative to the first at a Legendre root `r`. -/
def a (r : ℝ) := 2 * r / (1 - r ^ 2)
/-- The ratio of third to first derivatives at a root of a Legendre mode of eigenvalue `w`. -/
def d (r w : ℝ) := (4 * r * a r + 2 - w) / (1 - r ^ 2)
/-- The ratio of fourth to first derivatives at a root of a Legendre mode of eigenvalue `w`. -/
def b (r w : ℝ) := (6 * r * d r w + (6 - w) * a r) / (1 - r ^ 2)
variable {n : ℕ} {r : ℝ}

lemma j2 (h : (L n).eval r = 0) :
    (L n).derivative.derivative.eval r = a r * (L n).derivative.eval r := by
  apply mul_left_cancel₀ (interior h)
  rw [←mul_assoc, a, mul_div_cancel₀ _ (interior h), point (leg n), h]
  ring

lemma j3 (h : (L n).eval r = 0) :
    (L n).derivative.derivative.derivative.eval r =
      d r (spec n) * (L n).derivative.eval r := by
  apply mul_left_cancel₀ (interior h)
  rw [←mul_assoc, d, mul_div_cancel₀ _ (interior h), point (differentiate (leg n)), j2 h]
  ring

lemma j4 (h : (L n).eval r = 0) :
    (L n).derivative.derivative.derivative.derivative.eval r =
      b r (spec n) * (L n).derivative.eval r := by
  apply mul_left_cancel₀ (interior h)
  rw [←mul_assoc, b, mul_div_cancel₀ _ (interior h),
    point (differentiate (differentiate (leg n))), j3 h, j2 h]
  ring

/-- The fourth cosine mode on the sphere in terms of height `t` and `R = x^2 - y^2`. -/
def quad (t R : ℝ) := 2 * R ^ 2 - (1 - t ^ 2) ^ 2
/-- The perturbation per unit of `e`, using the second, fourth and first derivatives of `p`. -/
def twist (p : ℝ[X]) (e t R x : ℝ) :=
  R * p.derivative.derivative.eval t +
    e / 8 * quad t R * p.derivative.derivative.derivative.derivative.eval t +
      e ^ 2 * x * p.derivative.eval t

/-- The perturbation of a height polynomial by angular modes of orders two, four and one. -/
def deform (p : ℝ[X]) (e t R x : ℝ) := p.eval t + e * twist p e t R x
/-- The divided-difference expression for `(t - r) / e` at a perturbed simple root. -/
def rescale (p : ℝ[X]) (r e t R x : ℝ) :=
  -twist p e t R x / (sec p r).eval t
/-- The exact second-order remainder coefficient when the root displacement is `e * u`. -/
def corr (p : ℝ[X]) (r e t R x u : ℝ) :=
  u ^ 2 * (sec (sec p r) r).eval t + R * u * (sec p.derivative.derivative r).eval t +
  quad t R / 8 * p.derivative.derivative.derivative.derivative.eval t + e * x * p.derivative.eval t

lemma exact_expansion (h : (L n).eval r = 0) (e t R x u : ℝ) (hu : t - r = e * u) :
    deform (L n) e t R x =
      e * (u + R * a r) * (L n).derivative.eval r + e ^ 2 * corr (L n) r e t R x u := by
  unfold deform twist corr
  rw [diff (L n) r t, diff (sec (L n) r) r t, sec_at, diff (L n).derivative.derivative r t,
    j2 h, h, hu]
  ring

lemma at_limit (h : (L n).eval r = 0) (R x u : ℝ) :
    corr (L n) r 0 r R x u = (u ^ 2 * a r / 2 + R * u * d r (spec n) +
        quad r R / 8 * b r (spec n)) *
        (L n).derivative.eval r := by
  unfold corr
  rw [sec2_at, sec_at, j2 h, j3 h, j4 h]
  ring

lemma split_gap (s : 1 - r ^ 2 ≠ 0) (R w z : ℝ) :
    let u := -R * a r
    (u ^ 2 * a r / 2 + R * u * d r w + quad r R / 8 * b r w) -
      (u ^ 2 * a r / 2 + R * u * d r z + quad r R / 8 * b r z) = r * (w - z) := by
  dsimp only [b, d, a, quad]
  field_simp
  ring

end SplitRoots

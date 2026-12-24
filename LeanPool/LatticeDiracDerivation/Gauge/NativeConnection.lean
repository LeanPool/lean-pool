/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanGaugeDerivation at commit
2ce82fd4a2d33f4f4d908b6f029d44d41c8ab724.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Gauge.Amplitude
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Infinitesimal connection of the raw native overlap -/

@[expose] public section
namespace LeanGauge
open LeanDirac
noncomputable section

variable {S E : Type}

/-- Complex directional derivative of the second endpoint of the overlap. -/
def frameTangent (p : Q) (a b : ℂ) := star (readK p) * a + star (second p) * b

/-- Real coefficient with overlap derivative +i A, for transport back to the base point. -/
def frameRate (p : Q) (a b : ℂ) := (frameTangent p a b).im

theorem overlap_self (p : Q) (hp : UnitQ p) : overlap p p = 1 := by
  rw [overlap_pair]
  have e := pair_length hp
  simp only [Complex.normSq_apply] at e
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> linarith

/-- The component along the frame has zero real derivative on the unit sphere. -/
theorem pure_imaginary (p : ℝ → Q) (a b : ℂ) (hp : ∀ t, UnitQ (p t))
    (ha : HasDerivAt (fun t => readK (p t)) a 0)
    (hb : HasDerivAt (fun t => second (p t)) b 0) :
    frameTangent (p 0) a b = Complex.I * frameRate (p 0) a b := by
  have h := (ha.star.mul ha).add (hb.star.mul hb)
  have eq : (fun t => star (readK (p t)) * readK (p t) + star (second (p t)) * second (p t)) =
      fun _ => (1 : ℂ) := by
    funext t
    rw [← overlap_self (p t) (hp t), overlap_pair]
    rfl
  change HasDerivAt (fun t => star (readK (p t)) * readK (p t) +
    star (second (p t)) * second (p t)) _ 0 at h
  rw [eq] at h
  have hr := congrArg Complex.re (h.unique (hasDerivAt_const _ _))
  simp [Complex.mul_re] at hr
  apply Complex.ext
  · simp [frameTangent, Complex.mul_re]
    linarith
  · simp [frameRate]

/-- No exponential link is assumed. The raw overlap supplies the first - order term. -/
theorem native_connection (p : ℝ → Q) (a b : ℂ) (hp : ∀ t, UnitQ (p t))
    (ha : HasDerivAt (fun t => readK (p t)) a 0)
    (hb : HasDerivAt (fun t => second (p t)) b 0)
    (v : ℝ → ℂ) (dv : ℂ) (hv : HasDerivAt v dv 0) :
    HasDerivAt (fun t => overlap (p 0) (p t) * v t)
      (dv + Complex.I * frameRate (p 0) a b * v 0) 0 := by
  have link : HasDerivAt (fun t => overlap (p 0) (p t)) (frameTangent (p 0) a b) 0 := by
    simp only [overlap_pair]
    exact (ha.const_mul _).add (hb.const_mul _)
  rw [pure_imaginary p a b hp ha hb] at link
  have d := link.mul hv
  simp only [overlap_self _ (hp 0), one_mul] at d
  rw [add_comm]
  exact d

/-- A phase g with derivative i k g shifts the connection by k. -/
theorem frame_shift (p q : Q) (a b g : ℂ) (k : ℝ) (hp : UnitQ p)
    (hg : Complex.normSq g = 1) (h1 : readK q = g * readK p) (h2 : second q = g * second p) :
    frameRate q (g * a + Complex.I * k * g * readK p)
      (g * b + Complex.I * k * g * second p) = frameRate p a b + k := by
  have eg : star g * g = 1 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, hg,
      Complex.ofReal_one]
  have ep : star (readK p) * readK p + star (second p) * second p = 1 := by
    rw [← overlap_self p hp, overlap_pair]
    rfl
  unfold frameRate frameTangent
  rw [h1,h2,star_mul,star_mul]
  have eq : star (readK p) * star g * (g * a + Complex.I * k * g * readK p) +
      star (second p) * star g * (g * b + Complex.I * k * g * second p) =
      star (readK p) * a + star (second p) * b + Complex.I * k := by
    linear_combination (star (readK p) * a + star (second p) * b +
      Complex.I * k * (star (readK p) * readK p + star (second p) * second p)) * eg +
      Complex.I * k * ep
  rw [eq]
  simp

end
end LeanGauge

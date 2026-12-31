/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.RotatingEnergy

/-! # The leading reciprocal onsite work in the native error equations -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex LeanDirac C19Core.CoarseGraining Stage1Native.SharedAction
noncomputable section

/-- Exact matter source split with the same leading interaction as the
    density load in `regulator_source_density_split`. -/
theorem matter_source_interaction_split (p b : Profile CubicSite) (i : CubicSite) :
    matterSource p (fun j => 19 + b j) i =
      -38 * (↑(b i).re : ℂ) * p i -
        (↑(normSq (p i) + normSq (b i)) : ℂ) * p i +
        star (b i) * stencil infiniteC19 p i / 19 +
        stencil infiniteC19 (fun j => b j * p j) i / 19 +
        star (b i) * stencil infiniteC19 (fun j => b j * p j) i / 361 := by
  have hp : (fun j => (19 + b j) * p j) =
      (fun j => 19 * p j + b j * p j) := by
    funext j
    ring
  have hn : normSq (19 + b i) = 361 + 38 * (b i).re + normSq (b i) := by
    simp [Complex.normSq_apply]
    ring
  rw [matterSource, psiForce_explicit, matterFree, hp, stencil_add, stencil_scale, hn]
  simp only [star_add, star_ofNat]
  push_cast
  ring

/-- Local relative potential of the leading reciprocal coupling. The
    reference deviations from the far field are `a,b`, and errors are `u,v`. -/
def leadingRelativePotential (a b u v : ℂ) : ℝ :=
  19 * ((b.re + v.re) * normSq u + 2 * v.re * realPair a u)

private theorem leading_relative_polynomial (a b u v da db du dv : ℂ) :
    let c₁ := -realPair du (-38 * (↑b.re : ℂ) * u - 38 * (↑v.re : ℂ) * (a + u)) -
      realPair dv (-19 * (↑(normSq (a + u) - normSq a) : ℂ)) +
      19 * db.re * normSq u + 38 * v.re * realPair da u
    let c₂ := 19 * ((b.re + v.re) * normSq du +
      2 * (db.re + dv.re) * realPair u du + 2 * v.re * realPair da du +
      2 * dv.re * (realPair da u + realPair a du))
    let c₃ := 19 * ((db.re + dv.re) * normSq du + 2 * dv.re * realPair da du)
    (fun t : ℝ => leadingRelativePotential (a + (t : ℂ) * da)
      (b + (t : ℂ) * db) (u + (t : ℂ) * du) (v + (t : ℂ) * dv)) =
      fun t : ℝ => leadingRelativePotential a b u v + t * c₁ + t ^ 2 * c₂ + t ^ 3 * c₃ := by
  funext t
  simp [leadingRelativePotential, realPair, Complex.mul_re, Complex.mul_im,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

/-- Centering the relative interaction removes its quadratic increment.
    The first two terms pair the error increments with minus the leading
    force differences in the two native rows. The rest is explicit reference
    variation and a cubic remainder. -/
theorem leading_reciprocal_centered_work (a b u v da db du dv : ℂ) :
    (leadingRelativePotential (a + da) (b + db) (u + du) (v + dv) -
      leadingRelativePotential (a - da) (b - db) (u - du) (v - dv)) / 2 =
      -realPair du (-38 * (↑b.re : ℂ) * u - 38 * (↑v.re : ℂ) * (a + u)) -
        realPair dv (-19 * (↑(normSq (a + u) - normSq a) : ℂ)) +
        19 * db.re * normSq u + 38 * v.re * realPair da u +
        19 * ((db.re + dv.re) * normSq du + 2 * dv.re * realPair da du) := by
  have he := leading_relative_polynomial a b u v da db du dv
  have hp := congrFun he 1
  have hm := congrFun he (-1)
  simp only [ofReal_one, one_mul, one_pow] at hp
  simp only [ofReal_neg, ofReal_one, neg_one_mul, ← sub_eq_add_neg] at hm
  norm_num at hm
  rw [hp, hm]
  push_cast
  ring_nf

end
end C19SchrodingerPoisson

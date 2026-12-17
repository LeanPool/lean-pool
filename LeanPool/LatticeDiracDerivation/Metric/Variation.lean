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
public import LeanPool.LatticeDiracDerivation.Metric.Clock
/-! # First variations of the coupling energy -/

@[expose] public section
namespace LeanMetric
open LeanDirac
noncomputable section
variable {S E : Type}

/-- Real inner product on complex amplitudes. -/
def dotC (x y : ℂ) := (x * star y).re

/-- Target-minus-source difference of a complex field across a directed bond. -/
def jump (f : S → ℂ) (e : Bond S) := f e.target - f e.source

/-- Complex exterior-area component of the two fields in the retained coordinates. -/
def area (r p u v : S → ℂ) := fun i => u i * p i - r i * v i

/-- One transverse complex component, allowing both endpoint phases to vary. -/
theorem weak_bond (r p u v a b : S → ℂ) (e : Bond S) :
    let s := fields r p u v
    let q := fields 0 0 a b
    exteriorAreaBondFirstVariation 19 s q e + substrateChiSpringBondFirstVariation s q e =
      e.weight / 361 * dotC (jump (area r p u v) e) (jump (area r p a b) e) +
      e.weight * dotC (jump u e) (jump a e) := by
  simp [fields, exteriorAreaBondFirstVariation, substrateChiSpringBondFirstVariation,
    bondAreaDifference, bondAreaFirstVariation, chiBondDifference, chiBondFirstVariation,
    wedgeFirstVariation, c3RealPair, c3Add, difference, wedge, Fin.sum_univ_succ,
    jump, area, dotC]
  ring

/-- Radial part of the first-field site load as a function of its squared amplitude. -/
def radial (y : ℝ) := 3 * (y - 361) ^ 5 / 19 ^ 8

/-- Linearization of the site-potential first variation in the transverse amplitudes. -/
def localTerm (r p u v a b : ℂ) :=
  (radial (Complex.normSq r) + Complex.normSq p) * dotC u a +
    (Complex.normSq r + Complex.normSq p) * dotC v b

/-- Exact local transverse variation, retaining the nonlinear changes in density. -/
theorem weak_site (r p u v a b : S → ℂ) (i : S) :
    substrateSitePotentialFirstVariation 19 (fields r p u v) (fields 0 0 a b) i =
    (radial (Complex.normSq (r i) + Complex.normSq (u i)) +
      (Complex.normSq (p i) + Complex.normSq (v i))) * dotC (u i) (a i) +
    (Complex.normSq (r i) + Complex.normSq (u i) + Complex.normSq (p i) +
      Complex.normSq (v i)) * dotC (v i) (b i) := by
  simp [substrateSitePotentialFirstVariation, substrateRadialWellFirstVariation, fields,
    density, c3RealPair, Fin.sum_univ_succ, dotC, radial]
  ring

/-- Pointwise multiplication of a complex field by a real perturbation parameter. -/
def scale (t : ℝ) (u : S → ℂ) := fun i => (t : ℂ) * u i

theorem site_linear (r p u v a b : S → ℂ) (i : S) :
    HasDerivAt (fun t => substrateSitePotentialFirstVariation 19
      (fields r p (scale t u) (scale t v)) (fields 0 0 a b) i)
      (localTerm (r i) (p i) (u i) (v i) (a i) (b i)) 0 := by
  have aux (z y : ℂ) (t : ℝ) : dotC (t*z) y = t*dotC z y := by
    simp [dotC, mul_assoc]
  simp_rw [weak_site, scale, aux, map_mul, Complex.normSq_ofReal]
  let f := fun t : ℝ => radial (Complex.normSq (r i) + t*t*Complex.normSq (u i)) +
      (Complex.normSq (p i) + t*t*Complex.normSq (v i))
  let g := fun t : ℝ => Complex.normSq (r i) + t*t*Complex.normSq (u i) +
      Complex.normSq (p i) + t*t*Complex.normSq (v i)
  have hf : DifferentiableAt ℝ f 0 := by unfold f radial; fun_prop
  have hg : DifferentiableAt ℝ g 0 := by unfold g; fun_prop
  convert (hf.hasDerivAt.mul ((hasDerivAt_id' (0:ℝ)).mul_const (dotC (u i) (a i)))).add
    (hg.hasDerivAt.mul ((hasDerivAt_id' (0:ℝ)).mul_const (dotC (v i) (b i)))) using 1
  simp [localTerm, f, g]

/-- Linearization of the bond-energy first variation in the transverse amplitudes. -/
def spatialTerm (r p u v a b : S → ℂ) (e : Bond S) :=
  e.weight / 361 * dotC (jump (area r p u v) e) (jump (area r p a b) e) +
  e.weight * dotC (jump u e) (jump a e)

theorem bond_linear (r p u v a b : S → ℂ) (e : Bond S) :
    HasDerivAt (fun t => exteriorAreaBondFirstVariation 19
        (fields r p (scale t u) (scale t v)) (fields 0 0 a b) e +
      substrateChiSpringBondFirstVariation
        (fields r p (scale t u) (scale t v)) (fields 0 0 a b) e)
      (spatialTerm r p u v a b e) 0 := by
  simp_rw [weak_bond]
  have sc (t : ℝ) : area r p (scale t u) (scale t v) = scale t (area r p u v) := by
    funext i
    unfold area scale
    ring
  have aux (t : ℝ) (f : S → ℂ) (z : ℂ) : dotC (jump (scale t f) e) z =
      t * dotC (jump f e) z := by
    simp [dotC, jump, scale, ← mul_sub, mul_assoc]
  simp_rw [sc, aux]
  convert (((hasDerivAt_id' (0:ℝ)).mul_const (dotC (jump (area r p u v) e)
    (jump (area r p a b) e))).const_mul (e.weight/361)).add
    (((hasDerivAt_id' (0:ℝ)).mul_const (dotC (jump u e) (jump a e))).const_mul e.weight) using 1
  simp [spatialTerm]

/-- Restricted Hessian of the full native potential. Each directed edge appears once.
The arbitrary complex test fields a,b retain both real coordinates. -/
theorem transverse_hessian [Fintype S] [Fintype E] (B : E → Bond S)
    (r p u v a b : S → ℂ) :
    HasDerivAt (fun t => substratePotentialFirstVariation 19
      (fields r p (scale t u) (scale t v)) (fields 0 0 a b) B)
      ((∑ i, localTerm (r i) (p i) (u i) (v i) (a i) (b i)) +
       ∑ e, spatialTerm r p u v a b (B e)) 0 := by
  simp only [substratePotentialFirstVariation, add_assoc, ← Finset.sum_add_distrib]
  apply HasDerivAt.add
  · apply HasDerivAt.fun_sum
    intro i _
    exact site_linear r p u v a b i
  · apply HasDerivAt.fun_sum
    intro e _
    exact bond_linear r p u v a b (B e)

end
end LeanMetric

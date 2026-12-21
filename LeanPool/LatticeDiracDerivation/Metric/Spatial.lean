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
public import LeanPool.LatticeDiracDerivation.Metric.Variation
public import LeanPool.LatticeDiracDerivation.Gauge.FaceForce

/-! # Spatial variation of directed bonds -/

@[expose] public section
namespace LeanMetric
open LeanGauge LeanDirac
noncomputable section
variable {S : Type} [Fintype S]

/-- Both directed orientations enter the native action. -/
def lap (G : C19Lattice S) (f : S → ℂ) (x : S) : ℂ :=
  2 * ∑ n, (c19Weight n : ℂ) * (f (G.neighbor x n) - f x)

/-- Discrete integration by parts for arbitrary complex fields. -/
theorem parts (G : C19Lattice S) (f g : S → ℂ) :
    (∑ e, (c19Bond G e).weight * dotC (jump f (c19Bond G e)) (jump g (c19Bond G e))) =
      ∑ x, -dotC (lap G f x) (g x) := by
  let rev : C19Edge S ≃ C19Edge S :=
    Function.Involutive.toPerm (reverseC19Edge G) (by
      rintro ⟨x,n⟩
      simp [reverseC19Edge, G.neighbor_reverse, c19_reverse_involutive])
  let term := fun e : C19Edge S =>
    c19Weight e.2 * dotC (f e.1 - f (G.neighbor e.1 e.2)) (g e.1)
  have split (e : C19Edge S) :
      (c19Bond G e).weight * dotC (jump f (c19Bond G e)) (jump g (c19Bond G e)) =
      term e + term (rev e) := by
    change _ = term e + term (reverseC19Edge G e)
    simp [term, reverseC19Edge, G.neighbor_reverse, c19_reverse_weight,
      c19Bond, jump, dotC, Complex.mul_re]
    ring
  simp only [split, Finset.sum_add_distrib, Equiv.sum_comp rev term]
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [dotC, RCLike.star_def, Complex.mul_re, Complex.sub_re, Complex.conj_re,
    Complex.sub_im, Complex.conj_im, mul_neg, sub_neg_eq_add, ← Finset.sum_add_distrib,
    lap, Finset.mul_sum, Finset.sum_mul, Complex.re_sum, Complex.re_ofNat, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.im_ofNat, Complex.mul_im, add_zero,
    ← Finset.sum_neg_distrib, neg_add_rev, term]
  apply Finset.sum_congr rfl
  intro n _
  ring

/-- First variation of the complex area component under the state variation `d`. -/
def alter (r p u v : S → ℂ) (d : State S) (i : S) :=
  d.chi i 0 * p i - d.chi i 2 * v i + (u i * d.psi i 2 - r i * d.psi i 0)

omit [Fintype S] in
theorem split_bonds (r p u v : S → ℂ) (d : State S) (e : Bond S) :
    exteriorAreaBondFirstVariation 19 (fields r p u v) d e +
    substrateChiSpringBondFirstVariation (fields r p u v) d e =
      e.weight * dotC (jump (area r p u v) e) (jump (alter r p u v d) e) / 361 +
      e.weight * dotC (jump u e) (jump (fun i => d.chi i 0) e) +
      e.weight * dotC (jump r e) (jump (fun i => d.chi i 2) e) := by
  simp [fields, exteriorAreaBondFirstVariation, substrateChiSpringBondFirstVariation,
    bondAreaDifference, bondAreaFirstVariation, chiBondDifference, chiBondFirstVariation,
    wedgeFirstVariation, c3RealPair, c3Add, difference, wedge, Fin.sum_univ_succ,
    jump, area, alter, dotC]
  ring

/-- Site-potential load of the first field, including its nonlinear radial contribution. -/
def loadR (r p u v : ℂ) :=
  radial (Complex.normSq r + Complex.normSq u) + (Complex.normSq p + Complex.normSq v)

/-- Site-potential load of the second field, equal to the total local squared amplitude. -/
def loadP (r p u v : ℂ) :=
  Complex.normSq r + Complex.normSq u + Complex.normSq p + Complex.normSq v

omit [Fintype S] in
theorem split_site (r p u v : S → ℂ) (d : State S) (i : S) :
    substrateSitePotentialFirstVariation 19 (fields r p u v) d i =
    loadR (r i) (p i) (u i) (v i) * (dotC (u i) (d.chi i 0) + dotC (r i) (d.chi i 2)) +
    loadP (r i) (p i) (u i) (v i) * (dotC (v i) (d.psi i 0) + dotC (p i) (d.psi i 2)) := by
  simp [substrateSitePotentialFirstVariation, substrateRadialWellFirstVariation, fields,
    density, c3RealPair, Fin.sum_univ_succ, dotC, radial, loadR, loadP]
  ring

end
end LeanMetric

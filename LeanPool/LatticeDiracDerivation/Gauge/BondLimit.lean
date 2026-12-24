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
public import LeanPool.LatticeDiracDerivation.Gauge.FrameCurvature

/-! # Native spatial energy and its directional refinement limit -/

@[expose] public section
namespace LeanGauge
open LeanDirac
noncomputable section

open Filter Topology

/-- A single scalar amplitude in a changing frame. The second summand is the
component lost by retaining only the complex projection. -/
def bondForm (p q : Q) (x y : ℂ) :=
  Complex.normSq (overlap p q * y - x) +
    Complex.normSq (horizontal p (readK q) (second q) * y)

theorem bond_expand (p q : Q) (hp : UnitQ p) (hq : UnitQ q) (x y : ℂ) :
    bondForm p q x y = Complex.normSq x + Complex.normSq y -
      2 * (star x * overlap p q * y).re := by
  have gap := overlap_gap hp hq
  change Complex.normSq (overlap p q) + Complex.normSq (horizontal p (readK q) (second q)) =
    1 at gap
  unfold bondForm
  rw [map_mul, show Complex.normSq (horizontal p (readK q) (second q)) =
    1 - Complex.normSq (overlap p q) by linarith]
  simp [Complex.normSq_apply]
  ring

variable {S : Type}

/-- The spring and matter wedge both use the full overlap with different amplitudes. -/
theorem native_bonds (R : S → ℝ) (p : S → Q) (u : S → ℂ) (e : Bond S)
    (hp : ∀ x, UnitQ (p x)) :
    let v := fun x => (R x : ℂ) * u x / 19
    let s := breathing R p u
    substrateChiSpringBond s e + exteriorAreaBond 19 s e =
      e.weight / 2 * (bondForm (p e.source) (p e.target) (R e.source) (R e.target) +
        bondForm (p e.source) (p e.target) (v e.source) (v e.target)) := by
  have aux : substrateChiSpringBond (breathing R p u) e =
      exteriorAreaBond 19 (breathing R p (fun _ => 19)) e := by
    simp [substrateChiSpringBond, exteriorAreaBond, density, difference, wedge, breathing,
      Fin.sum_univ_succ, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  dsimp only
  rw [aux, breathing_overlap _ _ _ _ hp, breathing_overlap _ _ _ _ hp,
    bond_expand _ _ (hp _) (hp _), bond_expand _ _ (hp _) (hp _)]
  simp [mul_add]

private theorem norm_slope (f : ℝ → ℂ) (d : ℂ) (hf : HasDerivAt f d 0) :
    Tendsto (fun t : ℝ => Complex.normSq (f t - f 0) / t^2)
      (𝓝[≠] 0) (𝓝 (Complex.normSq d)) := by
  have h := (Complex.continuous_normSq.tendsto d).comp hf.tendsto_slope_zero
  simpa [Function.comp_def, Complex.real_smul, Complex.normSq_ofReal, div_eq_mul_inv,
    sq, mul_inv, mul_comm] using h

/-- Smooth samples only. A single directed bond has two surviving derivative terms. -/
theorem bond_limit (p : ℝ → Q) (a b : ℂ) (hp : ∀ t, UnitQ (p t))
    (ha : HasDerivAt (fun t => readK (p t)) a 0)
    (hb : HasDerivAt (fun t => second (p t)) b 0)
    (v : ℝ → ℂ) (dv : ℂ) (hv : HasDerivAt v dv 0) :
    Tendsto (fun t => bondForm (p 0) (p t) (v 0) (v t) / t^2) (𝓝[≠] 0)
      (𝓝 (Complex.normSq (dv + Complex.I * frameRate (p 0) a b * v 0) +
        Complex.normSq (horizontal (p 0) a b * v 0))) := by
  have h : HasDerivAt (fun t => horizontal (p 0) (readK (p t)) (second (p t)))
      (horizontal (p 0) a b) 0 := (hb.const_mul _).sub (ha.const_mul _)
  have zero : horizontal (p 0) (readK (p 0)) (second (p 0)) = 0 := by
    unfold horizontal
    ring
  have h1 := norm_slope _ _ (native_connection p a b hp ha hb v dv hv)
  have h2 := norm_slope _ _ (h.mul hv)
  simpa only [bondForm, add_div, Pi.mul_apply, zero, zero_mul, add_zero,
    sub_zero, overlap_self _ (hp 0), one_mul] using h1.add h2

end
end LeanGauge

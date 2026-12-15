/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BoundedPathLaplaceResolvent
public import LeanPool.C187.C187ConfigFreeWeakCoordinates

/-! The exact bounded path Laplace transform against native weak tests. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace C187.PassB

variable {L : ℕ}

local notation "X" => KatoConfiguration L
local notation "Y" => KatoEuclideanConfiguration L
local notation "ι" => (Fin L ⊕ Fin L)

attribute [local irreducible] configTerminalOccupationLaplace in
/-- The actual bounded positive path transform has square-integrable weak
derivatives and satisfies the shifted free form with the exact multiplied
forcing. The equality tests against every real weak H¹ state. -/
theorem bounded_configTerminalOccupationLaplace_weak_form {q : ℝ} (hq : 0 < q)
    {D F : X → ℝ≥0∞} (hD : Measurable D) (hF : Measurable F) {M B : ℝ≥0∞}
    (hM : M ≠ ∞) (hB : B ≠ ∞) (hbound : ∀ x, D x ≤ M) (hFbound : ∀ x, F x ≤ B)
    (hFint : (∫⁻ x, F x) ≠ ∞) (hsmall : M * ENNReal.ofReal q⁻¹ < 1) :
    let e := katoEuclideanEquiv L
    let U := configTerminalOccupationLaplace D F q
    let u (x : Y) := (U (e.symm x)).toReal
    let g (x : Y) := (F (e.symm x) + D (e.symm x) * U (e.symm x)).toReal
    ∃ hu : MemLp u 2 volume, ∃ hg : MemLp g 2 volume, ∃ Du : ι → Y → ℝ,
      ∃ hDu : ∀ i, MemLp (Du i) 2 volume, HasWeakPartials u Du ∧
        ∀ {v : Y → ℝ} {Dv : ι → Y → ℝ} (hv : MemLp v 2 volume)
          (hDv : ∀ i, MemLp (Dv i) 2 volume) (_hWv : HasWeakPartials v Dv),
          freeMixedWeakForm q hu hv hDu hDv = ⟪hg.toLp g, hv.toLp v⟫_ℝ := by
  intro e U u g
  let uc (x : X) := (U x).toReal
  let gc (x : X) := (F x + D x * U x).toReal
  obtain ⟨huc, hgc, hres⟩ :=
    bounded_configTerminalOccupationLaplace_eq_realResolvent
      hq hD hF hM hB hbound hFbound hFint hsmall
  have he := (volume_preserving_katoEuclideanEquiv L).symm
  let hu : MemLp u 2 volume := huc.comp_measurePreserving he
  let hg : MemLp g 2 volume := hgc.comp_measurePreserving he
  let S := freeKineticInvSqrt (E := Y) hq
  let u₀ (x : Y) := (S (S (complexifyL2 hg)) x).re
  have hup : u =ᵐ[volume] u₀ := by
    filter_upwards [he.quasiMeasurePreserving.ae huc.coeFn_toLp,
      ae_configFreeRealResolvent_euclidean hq hgc] with y hy hy'
    change (huc.toLp uc) (e.symm y) = u y at hy
    change configFreeRealResolvent L hq (hgc.toLp gc) (e.symm y) = u₀ y at hy'
    rw [hres] at hy'
    exact hy.symm.trans hy'
  obtain ⟨hu₀, Du, hWu₀, hDu⟩ :=
    freeSquaredMultiplier_re_hasWeakPartials hq (complexifyL2 hg)
  have hWu : HasWeakPartials u Du := by
    intro i φ hφ hc
    have heq : (∫ x, u x * fderiv ℝ φ x (EuclideanSpace.basisFun ι ℝ i)) =
        ∫ x, u₀ x * fderiv ℝ φ x (EuclideanSpace.basisFun ι ℝ i) :=
      integral_congr_ae (hup.mono fun x hx => congrArg (· * fderiv ℝ φ x
        (EuclideanSpace.basisFun ι ℝ i)) hx)
    rw [heq]
    exact hWu₀ i φ hφ hc
  have hstate : hu.toLp u = hu₀.toLp u₀ := by
    apply Lp.ext
    exact hu.coeFn_toLp.trans (hup.trans hu₀.coeFn_toLp.symm)
  refine ⟨hu, hg, Du, hDu, hWu, ?_⟩
  intro v Dv hv hDv hWv
  unfold freeMixedWeakForm
  rw [hstate]
  exact actual_freeSquaredMultiplier_weak_resolvent hq hg hv hDu hDv hWu₀ hWv

end C187.PassB

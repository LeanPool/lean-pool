/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187FreeHeatFourier
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Kato euclidean L2 -/

@[expose] public section

open MeasureTheory

namespace C187.PassB

private theorem katoEuclideanEquiv_sub {L : ℕ} (x y : KatoConfiguration L) :
    katoEuclideanEquiv L (x - y) = katoEuclideanEquiv L x - katoEuclideanEquiv L y := by
  ext i
  cases i <;> rfl

theorem katoEuclideanEquiv_symm_sub {L : ℕ} (x y : KatoEuclideanConfiguration L) :
    (katoEuclideanEquiv L).symm (x - y) =
      (katoEuclideanEquiv L).symm x - (katoEuclideanEquiv L).symm y := by
  apply (katoEuclideanEquiv L).injective
  rw [katoEuclideanEquiv_sub]
  simp only [MeasurableEquiv.apply_symm_apply]

/-- The Lebesgue-preserving coordinate transport on the labeled L² space. -/
noncomputable def configEuclideanL2 (L : ℕ) :
    Lp (α := KatoConfiguration L) ℂ 2 ≃ₗᵢ[ℂ] Lp (α := KatoEuclideanConfiguration L) ℂ 2 := by
  let e := katoEuclideanEquiv L
  let h := volume_preserving_katoEuclideanEquiv L
  let h' := h.symm
  refine LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ (p := 2) ℂ e.symm h') ?_
  intro f
  refine ⟨Lp.compMeasurePreserving e h f, ?_⟩
  change Lp.compMeasurePreserving e.symm h' (Lp.compMeasurePreserving e h f) = f
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving e h f) h',
    h'.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f h)] with x hx hxf
  change Lp.compMeasurePreserving e.symm h' (Lp.compMeasurePreserving e h f) x =
    Lp.compMeasurePreserving e h f (e.symm x) at hx
  change Lp.compMeasurePreserving e h f (e.symm x) = f (e (e.symm x)) at hxf
  rw [hx, hxf, e.apply_symm_apply]

theorem coeFn_configEuclideanL2 {L : ℕ} (f : Lp (α := KatoConfiguration L) ℂ 2) :
    configEuclideanL2 L f =ᵐ[(volume : Measure (KatoEuclideanConfiguration L))]
      (fun x ↦ f ((katoEuclideanEquiv L).symm x)) :=
  Lp.coeFn_compMeasurePreserving f (volume_preserving_katoEuclideanEquiv L).symm

end C187.PassB

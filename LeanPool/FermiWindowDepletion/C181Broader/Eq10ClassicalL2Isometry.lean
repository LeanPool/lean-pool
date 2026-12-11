/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10GlobalInversePlancherel
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! # Global classical L² Fourier synthesis

The positive-sign inverse integral preserves mass on integrable L² representatives.
Density extends it to a complex-linear isometry on the whole L² space. -/
public section
noncomputable section
open MeasureTheory Filter Set
open scoped FourierTransform ENNReal
namespace C181Broader
namespace ClassicalSynthesis
variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V]
local notation "H" => Lp ℂ 2 (volume : Measure V)

private def domain : Submodule ℂ H where
  carrier := {f | Integrable (⇑f) volume}
  add_mem' := fun {a b} ha hb => (ha.add hb).congr (Lp.coeFn_add a b).symm
  zero_mem' := (integrable_zero _ _ _).congr (Lp.coeFn_zero ℂ 2 (volume : Measure V)).symm
  smul_mem' := fun c a ha => (ha.smul c).congr (Lp.coeFn_smul c a).symm

private theorem dense_domain : DenseRange (domain V).subtype := by
  apply denseRange_subtype_val.mpr
  apply Dense.mono _ (Lp.simpleFunc.dense (E:=ℂ) (μ:=(volume : Measure V)) (p:=2)
    ENNReal.ofNat_ne_top)
  intro f hf
  let s : Lp.simpleFunc ℂ 2 (volume : Measure V) := ⟨f, hf⟩
  exact ((SimpleFunc.memLp_iff_integrable (by norm_num) ENNReal.ofNat_ne_top).mp
    (Lp.simpleFunc.memLp s)).congr (Lp.simpleFunc.toSimpleFunc_eq_toFun s)

private theorem dom_integrable (f : domain V) : Integrable (⇑f.val) volume := f.property

private def incOne : domain V →ₗ[ℂ] Lp ℂ 1 (volume : Measure V) where
  toFun f := (dom_integrable V f).toL1 ⇑f.val
  map_add' f g := by
    apply Lp.ext
    exact (dom_integrable V (f + g)).coeFn_toL1.trans ((Lp.coeFn_add f.val g.val).trans
      ((((dom_integrable V f).coeFn_toL1.symm.add (dom_integrable V g).coeFn_toL1.symm)).trans
       (Lp.coeFn_add _ _).symm))
  map_smul' c f := by
    apply Lp.ext
    exact (dom_integrable V (c • f)).coeFn_toL1.trans ((Lp.coeFn_smul c f.val).trans
      (((dom_integrable V f).coeFn_toL1.symm.const_smul c).trans (Lp.coeFn_smul c _).symm))

private def raw := (Real.Lp.fourierTransformInvCLM V ℂ).toLinearMap.comp (incOne V)

private theorem raw_read (f : domain V) (x : V) :
    (raw V f) x = (𝓕⁻ (⇑f.val) : V → ℂ) x := by
  change (Real.Lp.fourierTransformInvCLM V ℂ ((incOne V) f)) x = _
  rw [Real.Lp.fourierTransformInvCLM_apply, Real.Lp.fourierTransformInv_apply]
  exact Real.fourierInv_congr_ae (dom_integrable V f).coeFn_toL1 x

private def rawInH (f : domain V) : H :=
  (eq10Classical_inverse_global_mass f.val (dom_integrable V f)).1.toLp (𝓕⁻ (⇑f.val))

private theorem rawInH_read (f : domain V) : ⇑(rawInH V f) =ᵐ[volume] (raw V f : V → ℂ) :=
  (eq10Classical_inverse_global_mass f.val (dom_integrable V f)).1.coeFn_toLp.trans
    (Eventually.of_forall fun x => (raw_read V f x).symm)

private def rawLinear : domain V →ₗ[ℂ] H where
  toFun := rawInH V
  map_add' f g := by
    apply Lp.ext
    filter_upwards [rawInH_read V (f + g), rawInH_read V f, rawInH_read V g,
      Lp.coeFn_add (rawInH V f) (rawInH V g)] with x ha hb hc hd
    simp only [ha, map_add, hd, Pi.add_apply, hb, hc, add_apply]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [rawInH_read V (c • f), rawInH_read V f,
      Lp.coeFn_smul c (rawInH V f)] with x ha hb hc
    simp only [ha, map_smul, hc, Pi.smul_apply, hb, smul_apply, RingHom.id_apply]

private theorem rawLinear_norm (f : domain V) : ‖rawLinear V f‖ = ‖(domain V).subtype f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := (eq10Classical_inverse_global_mass f.val (dom_integrable V f)).2
  apply Eq.trans _ h
  let v := rawInH V f
  change ‖v‖^2 = _
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜:=ℂ) v v)]
  apply integral_congr_ae
  filter_upwards [(eq10Classical_inverse_global_mass f.val (dom_integrable V f)).1.coeFn_toLp]
    with x hx
  change RCLike.re (inner ℂ (v x) (v x)) = _
  change v x = _ at hx
  rw [hx]
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ) _).symm

/-- The isometric extension of the positive-sign inverse Fourier integral from integrable L²
functions. -/
def inverse : H →ₗᵢ[ℂ] H :=
  (rawLinear V).extendOfIsometry (dense_domain V) (rawLinear_norm V)

theorem inverse_read (f : H) (hf : Integrable (⇑f) volume) :
    ⇑(inverse V f) =ᵐ[volume] (𝓕⁻ (⇑f) : V → ℂ) := by
  let q : domain V := ⟨f, hf⟩
  change ⇑((rawLinear V).extendOfIsometry _ _ ((domain V).subtype q)) =ᵐ[volume] _
  rw [LinearMap.extendOfIsometry_eq]
  exact (eq10Classical_inverse_global_mass f hf).1.coeFn_toLp

end ClassicalSynthesis
end C181Broader

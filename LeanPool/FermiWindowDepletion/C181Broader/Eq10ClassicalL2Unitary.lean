/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10ClassicalL2Isometry
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! Both actual signs extend to inverse complex unitaries. Real antipodal transport plus Fubini
gives the adjoint pairing first on L¹∩L², then on the entire plane. No Schwartz transform or
Fourier.LpSpace import, and no surjectivity/uniqueness/adjoint hypothesis. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform ENNReal ComplexInnerProductSpace
namespace C181Broader.ClassicalSynthesis
variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V]
local notation "H" => Lp ℂ 2 (volume : Measure V)

/-- The forward Fourier isometry obtained by reflecting the variable after classical synthesis. -/
def forward : H →ₗᵢ[ℂ] H :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : V => -x) (Measure.measurePreserving_neg volume)).comp
    (inverse V)

theorem forward_read (f : H) (hf : Integrable (⇑f) volume) :
    ⇑(forward V f) =ᵐ[volume] (𝓕 (⇑f) : V → ℂ) := by
  let n := fun x : V => -x
  have hn : MeasurePreserving n volume volume := Measure.measurePreserving_neg volume
  have hr := Lp.coeFn_compMeasurePreserving (inverse V f) hn
  have h := hn.quasiMeasurePreserving.tendsto_ae.eventually (inverse_read V f hf)
  filter_upwards [hr, h] with x hx hy
  change (forward V f) x = (inverse V f) (-x) at hx
  change (inverse V f) (-x) = (𝓕⁻ (⇑f) : V → ℂ) (-x) at hy
  rw [hx, hy, Real.fourierInv_eq_fourier_neg, neg_neg]

private theorem simple_int (f : Lp.simpleFunc ℂ 2 (volume : Measure V)) :
    Integrable (⇑(f : H)) volume :=
  ((SimpleFunc.memLp_iff_integrable (by norm_num) ENNReal.ofNat_ne_top).mp
    (Lp.simpleFunc.memLp f)).congr (Lp.simpleFunc.toSimpleFunc_eq_toFun f)

theorem adjoint_pair (f g : H) :
    inner ℂ (forward V f) g = inner ℂ f (inverse V g) := by
  apply (Lp.simpleFunc.denseRange (E:=ℂ) (μ:=(volume : Measure V)) (p:=2)
    ENNReal.ofNat_ne_top).induction_on₂ (p:=fun f g : H =>
      inner ℂ (forward V f) g = inner ℂ f (inverse V g)) ?_ ?_ f g
  · exact isClosed_eq (((forward V).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner ((inverse V).continuous.comp continuous_snd))
  · intro a b
    have ha := simple_int V a
    have hb := simple_int V b
    rw [L2.inner_def, L2.inner_def]
    calc
      _ = ∫ x : V, inner ℂ ((𝓕 (⇑(a : H)) : V → ℂ) x) ((b : H) x) := by
        apply integral_congr_ae
        filter_upwards [forward_read V a ha] with x hx
        rw [hx]
      _ = ∫ x : V, inner ℂ ((a : H) x) ((𝓕⁻ (⇑(b : H)) : V → ℂ) x) := by
        simpa only [flip_innerₗ] using! VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip
          (innerSL ℂ)
          (L:=innerₗ V) (μ:=volume) (ν:=volume) Real.continuous_fourierChar continuous_inner ha hb
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [inverse_read V b hb] with x hx
        rw [hx]

theorem inverse_forward (x : H) : inverse V (forward V x) = x := by
  apply ext_inner_left ℂ
  intro y
  exact (adjoint_pair V y (forward V x)).symm.trans ((forward V).inner_map_map y x)

theorem forward_inverse (x : H) : forward V (inverse V x) = x := by
  apply ext_inner_right ℂ
  intro y
  exact (adjoint_pair V (inverse V x) y).trans ((inverse V).inner_map_map x y)

/-- The mutually inverse forward and inverse Fourier isometries on the whole L² space. -/
def unitary : H ≃ₗᵢ[ℂ] H := LinearIsometryEquiv.ofLinearIsometry (forward V) (inverse
  V).toLinearMap
  (LinearMap.ext fun x => forward_inverse V x) (LinearMap.ext fun x => inverse_forward V x)

theorem unitary_reads_both (f : H) (hf : Integrable (⇑f) volume) :
    (⇑(unitary V f) =ᵐ[volume] (𝓕 (⇑f) : V → ℂ)) ∧
    (⇑((unitary V).symm f) =ᵐ[volume] (𝓕⁻ (⇑f) : V → ℂ)) :=
  ⟨forward_read V f hf, inverse_read V f hf⟩
end C181Broader.ClassicalSynthesis

/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201PhysicalModel

public import LeanPool.TwoHarmonicPrice.MidpointRN
public import Mathlib.Probability.Kernel.Composition.RadonNikodym
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous

import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Midpoint doubling with a shared center

Sample the center from π once. Conditional on it, the forward split law has
reversed-past kernel L and future kernel K. The reverse split law interchanges
the two kernels. The law of each half, with its center, is a composition product.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace C201.AppendixB

variable {E α β : Type*} [MeasurableSpace E] [MeasurableSpace α] [MeasurableSpace β]

/-- A jointly measurable version of the conditional signed half-log-likelihood. -/
def midpointKernelLog [MeasurableSpace.CountableOrCountablyGenerated E α] (K L : Kernel E α)
    (p : E × α) : ℝ :=
  Real.log (K.rnDeriv L p.1 p.2).toReal / 2

@[fun_prop]
theorem measurable_midpointKernelLog [MeasurableSpace.CountableOrCountablyGenerated E α]
    (K L : Kernel E α) : Measurable (midpointKernelLog K L) :=
  ((K.measurable_rnDeriv L).ennreal_toReal.log).div_const 2

theorem midpointKernelAverage_apply (K L : Kernel E α) [IsMarkovKernel K] [IsMarkovKernel L]
    (e : E) : midpointKernelAverage K L e = ENNReal.ofReal (1 / 2 : ℝ) • (K e + L e) := by
  rw [midpointKernelAverage, Kernel.withDensity_apply _ measurable_const, withDensity_const,
    add_apply]

instance (K L : Kernel E α) [IsMarkovKernel K] [IsMarkovKernel L] :
    IsMarkovKernel (midpointKernelAverage K L) := by
  constructor
  intro e
  constructor
  rw [midpointKernelAverage_apply, smul_apply, smul_eq_mul, add_apply, measure_univ,
    measure_univ]
  simp only [← ENNReal.ofReal_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ←
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

theorem midpointKernelAverage_compProd (π : Measure E) [IsFiniteMeasure π] (K L : Kernel E α)
    [IsMarkovKernel K] [IsMarkovKernel L] :
    π.compProd (midpointKernelAverage K L) =
      ENNReal.ofReal (1 / 2 : ℝ) • (π.compProd K + π.compProd L) := by
  have hDensity :
    IsSFiniteKernel ((K + L).withDensity (fun _ _ => ENNReal.ofReal (1 / 2 : ℝ))) :=
    show IsSFiniteKernel (midpointKernelAverage K L) from inferInstance
  rw [midpointKernelAverage, Measure.compProd_withDensity measurable_const, withDensity_const,
    Measure.compProd_add_right]

private theorem midpointKernelLog_slice [MeasurableSpace.CountableOrCountablyGenerated E α]
    (K L : Kernel E α) [IsMarkovKernel K] [IsMarkovKernel L] (e : E) (hKL : K e ≪ L e) :
    ((fun a => midpointKernelLog K L (e, a)) =ᵐ[K e] midpointRNLog (K e) (L e)) ∧
      ((fun a => midpointKernelLog K L (e, a)) =ᵐ[L e] midpointRNLog (K e) (L e)) := by
  have h : (fun a => midpointKernelLog K L (e, a)) =ᵐ[L e] midpointRNLog (K e) (L e) := by
    filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := L) (a := e)] with a ha
    rw [midpointKernelLog, midpointRNLog, llr, ha]
  exact ⟨hKL.ae_le h, h⟩

/-- The kernel log agrees with its slice likelihood almost everywhere
under the average of the two slice laws. -/
theorem midpointKernelLog_average_slice [MeasurableSpace.CountableOrCountablyGenerated E α]
    (K L : Kernel E α) [IsMarkovKernel K] [IsMarkovKernel L] (e : E) (hKL : K e ≪ L e) :
    (fun a => midpointKernelLog K L (e, a)) =ᵐ[midpointKernelAverage K L e]
      midpointRNLog (K e) (L e) := by
  obtain ⟨hK, hL⟩ := midpointKernelLog_slice K L e hKL
  rw [midpointKernelAverage_apply]
  exact Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨hK, hL⟩) _

/-- The full composition-product likelihood, evaluated on the symmetric law,
is the jointly measurable conditional half-log-likelihood. -/
theorem midpointKernelLog_compProd [MeasurableSpace.CountableOrCountablyGenerated E α]
    (π : Measure E) [IsFiniteMeasure π] (K L : Kernel E α) [IsMarkovKernel K]
    [IsMarkovKernel L] (hKL : ∀ᵐ e ∂π, K e ≪ L e) :
    midpointRNLog (π.compProd K) (π.compProd L) =ᵐ[π.compProd (midpointKernelAverage K L)]
      midpointKernelLog K L := by
  have h :
    midpointRNLog (π.compProd K) (π.compProd L) =ᵐ[π.compProd L] midpointKernelLog K L := by
    filter_upwards [rnDeriv_measure_compProd_right π K L] with a ha
    rw [midpointRNLog, llr, midpointKernelLog, ha]
  rw [midpointKernelAverage_compProd]
  exact
    Measure.ae_smul_measure
      (ae_add_measure_iff.mpr ⟨(Measure.AbsolutelyContinuous.compProd_right hKL).ae_le h, h⟩)
      _

private theorem midpointKernelLog_nativeProd_slice [MeasurableSpace.CountablyGenerated α]
    (K L : Kernel E α) [IsMarkovKernel K] [IsMarkovKernel L] (e : E) (hKL : K e ≪ L e)
    (hLK : L e ≪ K e) :
    (fun a =>
        midpointKernelLog (L.prod K) (K.prod L)
          (e, a)) =ᵐ[midpointKernelAverage (L.prod K) (K.prod L) e]
      midpointRNLog ((L e).prod (K e)) ((K e).prod (L e)) := by
  have hprod : (L.prod K) e ≪ (K.prod L) e := by
    simpa only [Kernel.prod_apply] using hLK.prod hKL
  simpa only [Kernel.prod_apply] using
    (midpointKernelLog_average_slice (L.prod K) (K.prod L) e hprod)

private theorem midpointKernelLog_product_slice [MeasurableSpace.CountablyGenerated α]
    (K L : Kernel E α) [IsMarkovKernel K] [IsMarkovKernel L] (e : E) (hKL : K e ≪ L e)
    (hLK : L e ≪ K e) :
    ((fun a =>
        midpointKernelLog (L.prod K) (K.prod L)
          (e, a)) =ᵐ[midpointKernelAverage (L.prod K) (K.prod L) e]
      fun a => midpointKernelLog K L (e, a.2) - midpointKernelLog K L (e, a.1)) := by
  refine (midpointKernelLog_nativeProd_slice K L e hKL hLK).trans ?_
  rw [midpointKernelAverage_apply, Kernel.prod_apply, Kernel.prod_apply]
  refine (midpointRNLog_prod (K e) (L e) hKL hLK).trans ?_
  obtain ⟨hK, hL⟩ := midpointKernelLog_slice K L e hKL
  apply Measure.ae_smul_measure
  apply ae_add_measure_iff.mpr
  constructor
  · have hp :=
      (measurePreserving_fst (μ := L e) (ν := K e)).quasiMeasurePreserving.ae_eq_comp hL
    have hf :=
      (measurePreserving_snd (μ := L e) (ν := K e)).quasiMeasurePreserving.ae_eq_comp hK
    filter_upwards [hp, hf] with a hp hf
    exact congrArg₂ (· - ·) hf.symm hp.symm
  · have hp :=
      (measurePreserving_fst (μ := K e) (ν := L e)).quasiMeasurePreserving.ae_eq_comp hK
    have hf :=
      (measurePreserving_snd (μ := K e) (ν := L e)).quasiMeasurePreserving.ae_eq_comp hL
    filter_upwards [hp, hf] with a hp hf
    exact congrArg₂ (· - ·) hf.symm hp.symm

/-- For the same-center split laws the actual joint signed half-log-likelihood is
the future conditional likelihood minus the reversed-past likelihood. -/
theorem midpointKernelLog_split [MeasurableSpace.CountablyGenerated α] (π : Measure E)
    [IsFiniteMeasure π] (K L : Kernel E α) [IsMarkovKernel K] [IsMarkovKernel L]
    (hKL : ∀ᵐ e ∂π, K e ≪ L e) (hLK : ∀ᵐ e ∂π, L e ≪ K e) :
    midpointRNLog (π.compProd (L.prod K))
        (π.compProd (K.prod L)) =ᵐ[π.compProd (midpointKernelAverage (L.prod K) (K.prod L))]
      fun p => midpointKernelLog K L (p.1, p.2.2) - midpointKernelLog K L (p.1, p.2.1) := by
  have hprod : ∀ᵐ e ∂π, (L.prod K) e ≪ (K.prod L) e := by
    filter_upwards [hKL, hLK] with e hk hl
    simpa only [Kernel.prod_apply] using hl.prod hk
  refine (midpointKernelLog_compProd π (L.prod K) (K.prod L) hprod).trans ?_
  apply Measure.ae_compProd_of_ae_ae
  · exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
  filter_upwards [hKL, hLK] with e hk hl
  exact midpointKernelLog_product_slice K L e hk hl

private theorem midpoint_pairMeasurePreserving_fst (π : Measure E) [IsFiniteMeasure π]
    (K : Kernel E α) (L : Kernel E β) [IsMarkovKernel K] [IsMarkovKernel L] :
    MeasurePreserving (fun p : E × (α × β) => (p.1, p.2.1)) (π.compProd (K.prod L))
      (π.compProd K) := by
  have hm : Measurable (fun p : E × (α × β) => (p.1, p.2.1)) := by fun_prop
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs]
  congr with e
  rw [Kernel.prod_apply]
  change (K e).prod (L e) (Prod.fst ⁻¹' (Prod.mk e ⁻¹' s)) = K e (Prod.mk e ⁻¹' s)
  rw [← Measure.map_apply measurable_fst (measurable_prodMk_left hs), Measure.map_fst_prod,
    measure_univ, one_smul]

private theorem midpoint_pairMeasurePreserving_snd (π : Measure E) [IsFiniteMeasure π]
    (K : Kernel E α) (L : Kernel E β) [IsMarkovKernel K] [IsMarkovKernel L] :
    MeasurePreserving (fun p : E × (α × β) => (p.1, p.2.2)) (π.compProd (K.prod L))
      (π.compProd L) := by
  have hm : Measurable (fun p : E × (α × β) => (p.1, p.2.2)) := by fun_prop
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs]
  congr with e
  rw [Kernel.prod_apply]
  change (K e).prod (L e) (Prod.snd ⁻¹' (Prod.mk e ⁻¹' s)) = L e (Prod.mk e ⁻¹' s)
  rw [← Measure.map_apply measurable_snd (measurable_prodMk_left hs), Measure.map_snd_prod,
    measure_univ, one_smul]

private theorem integrable_midpoint_split_sq (π : Measure E) [IsFiniteMeasure π]
    (K L : Kernel E α) [IsMarkovKernel K] [IsMarkovKernel L] (Z : E × α → ℝ)
    (hZ : Measurable Z) (hK : Integrable (fun p => Z p ^ 2) (π.compProd K))
    (hL : Integrable (fun p => Z p ^ 2) (π.compProd L)) :
    Integrable (fun p : E × (α × α) => (Z (p.1, p.2.2) - Z (p.1, p.2.1)) ^ 2)
      (π.compProd (K.prod L)) := by
  have hp : Integrable (fun p : E × (α × α) => Z (p.1, p.2.1) ^ 2) (π.compProd (K.prod L)) :=
    (midpoint_pairMeasurePreserving_fst π K L).integrable_comp_of_integrable hK
  have hf : Integrable (fun p : E × (α × α) => Z (p.1, p.2.2) ^ 2) (π.compProd (K.prod L)) :=
    (midpoint_pairMeasurePreserving_snd π K L).integrable_comp_of_integrable hL
  have hm : Measurable (fun p : E × (α × α) => (Z (p.1, p.2.2) - Z (p.1, p.2.1)) ^ 2) := by
    fun_prop
  exact
    ((hp.add hf).const_mul 2).mono_nonneg hm.aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun p => by
        change
          (Z (p.1, p.2.2) - Z (p.1, p.2.1)) ^ 2 ≤
            2 * (Z (p.1, p.2.1) ^ 2 + Z (p.1, p.2.2) ^ 2)
        nlinarith [sq_nonneg (Z (p.1, p.2.1) + Z (p.1, p.2.2))])

private theorem integrable_midpointWeight_mul_sq {δ : Type*} [MeasurableSpace δ]
    {μ : Measure δ} {N Z : δ → ℝ} (hN : Measurable N) (hZ : Measurable Z)
    (hZ₂ : Integrable (fun p => Z p ^ 2) μ) :
    Integrable (fun p => midpointWeight (N p) * Z p ^ 2) μ :=
  hZ₂.mono_nonneg
    ((continuous_midpointWeight.measurable.comp hN).mul (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun _ => mul_nonneg (midpointWeight_nonneg _) (sq_nonneg _))
    (Eventually.of_forall fun p => by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (midpointWeight_le_one (N p)) (sq_nonneg (Z p)))

private theorem integrable_nonnegative_kernelIntegral (π : Measure E) [IsFiniteMeasure π]
    (K : Kernel E α) [IsMarkovKernel K] {f : E × α → ℝ} (hf : Integrable f (π.compProd K))
    (hnonneg : ∀ p, 0 ≤ f p) : Integrable (fun e => ∫ a, f (e, a) ∂(K e)) π := by
  have h := ((Measure.integrable_compProd_iff hf.aestronglyMeasurable).mp hf).2
  refine h.congr (Eventually.of_forall fun e => integral_congr_ae ?_)
  exact
    Eventually.of_forall fun a => by
      change ‖f (e, a)‖ = f (e, a)
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg (e, a))]

/-- The actual midpoint weighted moment on the split experiment, with the
conditional weighted first-moment correction. Both legs share the one center. -/
theorem midpointDoubling_sharedCenter [MeasurableSpace.CountablyGenerated α] (π : Measure E)
    [IsProbabilityMeasure π] (K L : Kernel E α) [IsMarkovKernel K] [IsMarkovKernel L]
    (hKL : ∀ᵐ e ∂π, K e ≪ L e) (hLK : ∀ᵐ e ∂π, L e ≪ K e) (Z : E × α → ℝ) (hZ : Measurable Z)
    (hZ₂ : Integrable (fun p => Z p ^ 2) (π.compProd (midpointKernelAverage K L))) :
    (∫ p : E × (α × α),
        midpointWeight (midpointRNLog (π.compProd (L.prod K)) (π.compProd (K.prod L)) p) *
          (Z (p.1, p.2.2) - Z (p.1, p.2.1)) ^
            2 ∂(π.compProd (midpointKernelAverage (L.prod K) (K.prod L)))) ≤
      2 *
          (∫ p : E × α,
            midpointWeight (midpointRNLog (π.compProd K) (π.compProd L) p) *
              Z p ^ 2 ∂(π.compProd (midpointKernelAverage K L))) -
        2 *
          (∫ e,
            (∫ a,
                midpointWeight (midpointKernelLog K L (e, a)) *
                  Z (e, a) ∂(midpointKernelAverage K L e)) ^
              2 ∂π) := by
  let A := midpointKernelAverage K L
  let B := midpointKernelAverage (L.prod K) (K.prod L)
  let N : E × α → ℝ := midpointKernelLog K L
  let N₂ : E × (α × α) → ℝ := midpointKernelLog (L.prod K) (K.prod L)
  let Z₂ : E × (α × α) → ℝ := fun p => Z (p.1, p.2.2) - Z (p.1, p.2.1)
  let f : E × α → ℝ := fun p => midpointWeight (N p) * Z p ^ 2
  let g : E × (α × α) → ℝ := fun p => midpointWeight (N₂ p) * Z₂ p ^ 2
  let m : E × α → ℝ := fun p => midpointWeight (N p) * Z p
  let F : E → ℝ := fun e => ∫ a, f (e, a) ∂(A e)
  let G : E → ℝ := fun e => ∫ a, g (e, a) ∂(B e)
  let M : E → ℝ := fun e => ∫ a, m (e, a) ∂(A e)
  have hN : Measurable N := measurable_midpointKernelLog _ _
  have hN₂ : Measurable N₂ := measurable_midpointKernelLog _ _
  have hZ₂m : Measurable Z₂ := by dsimp [Z₂]; fun_prop
  change Integrable (fun p => Z p ^ 2) (π.compProd A) at hZ₂
  have hf : Integrable f (π.compProd A) := integrable_midpointWeight_mul_sq hN hZ hZ₂
  have hAfib := (Measure.integrable_compProd_iff hZ₂.aestronglyMeasurable).mp hZ₂
  have hZ₂split : Integrable (fun p => Z₂ p ^ 2) (π.compProd B) := by
    have hZ₂add := hZ₂
    change Integrable (fun p => Z p ^ 2) (π.compProd (midpointKernelAverage K L)) at hZ₂add
    rw [midpointKernelAverage_compProd,
      integrable_smul_measure (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
        ENNReal.ofReal_ne_top,
      integrable_add_measure] at hZ₂add
    change
      Integrable (fun p => Z₂ p ^ 2)
        (π.compProd (midpointKernelAverage (L.prod K) (K.prod L)))
    rw [midpointKernelAverage_compProd]
    exact
      ((integrable_midpoint_split_sq π L K Z hZ hZ₂add.2 hZ₂add.1).add_measure
            (integrable_midpoint_split_sq π K L Z hZ hZ₂add.1 hZ₂add.2)).smul_measure
        ENNReal.ofReal_ne_top
  have hg : Integrable g (π.compProd B) := integrable_midpointWeight_mul_sq hN₂ hZ₂m hZ₂split
  have hF : Integrable F π :=
    integrable_nonnegative_kernelIntegral π A hf fun _ =>
      mul_nonneg (midpointWeight_nonneg _) (sq_nonneg _)
  have hG : Integrable G π :=
    integrable_nonnegative_kernelIntegral π B hg fun _ =>
      mul_nonneg (midpointWeight_nonneg _) (sq_nonneg _)
  have hm : Measurable m := (continuous_midpointWeight.measurable.comp hN).mul hZ
  have hMmeas : StronglyMeasurable M :=
    hm.stronglyMeasurable.integral_kernel_prod_right' (κ := A)
  have hPoint : ∀ᵐ e ∂π, G e ≤ 2 * F e - 2 * M e ^ 2 := by
    filter_upwards [hKL, hLK, hAfib.1] with e hk hl hz
    have hAeq : A e = ENNReal.ofReal (1 / 2 : ℝ) • (K e + L e) :=
      midpointKernelAverage_apply K L e
    have hBeq : B e = ENNReal.ofReal (1 / 2 : ℝ) • ((L e).prod (K e) + (K e).prod (L e)) := by
      simp only [B, midpointKernelAverage_apply, Kernel.prod_apply]
    have heZ : Measurable (fun a => Z (e, a)) := hZ.comp measurable_prodMk_left
    rw [hAeq] at hz
    have h := midpointDoubling_nativeLaws (K e) (L e) hk hl (fun a => Z (e, a)) heZ hz
    obtain ⟨hkSlice, hlSlice⟩ := midpointKernelLog_slice K L e hk
    have hSlice : (fun a => N (e, a)) =ᵐ[A e] midpointRNLog (K e) (L e) := by
      rw [hAeq]
      exact Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨hkSlice, hlSlice⟩) _
    have h₂slice :
      (fun a => N₂ (e, a)) =ᵐ[B e] fun a =>
        midpointRNLog (K e) (L e) a.2 - midpointRNLog (K e) (L e) a.1 := by
      refine (midpointKernelLog_nativeProd_slice K L e hk hl).trans ?_
      rw [hBeq]
      exact midpointRNLog_prod (K e) (L e) hk hl
    have hFread :
      F e = ∫ a, midpointWeight (midpointRNLog (K e) (L e) a) * Z (e, a) ^ 2 ∂(A e) :=
      integral_congr_ae
        (hSlice.mono fun a ha => by
          dsimp [f]
          exact congrArg (fun t => midpointWeight t * Z (e, a) ^ 2) ha)
    have hMread : M e = ∫ a, midpointWeight (midpointRNLog (K e) (L e) a) * Z (e, a) ∂(A e) :=
      integral_congr_ae
        (hSlice.mono fun a ha => by
          dsimp [m]
          exact congrArg (fun t => midpointWeight t * Z (e, a)) ha)
    have hGread :
      G e =
        ∫ a,
          midpointWeight (midpointRNLog (K e) (L e) a.2 - midpointRNLog (K e) (L e) a.1) *
            (Z (e, a.2) - Z (e, a.1)) ^ 2 ∂(B e) :=
      integral_congr_ae
        (h₂slice.mono fun a ha =>
          congrArg (fun t => midpointWeight t * (Z (e, a.2) - Z (e, a.1)) ^ 2) ha)
    rw [hFread, hMread, hGread, hAeq, hBeq]
    exact h
  have hM₂ : Integrable (fun e => M e ^ 2) π :=
    hF.mono_nonneg (hMmeas.measurable.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _)
      (hPoint.mono fun e he => by
        have hgPos : 0 ≤ G e :=
          integral_nonneg fun _ => mul_nonneg (midpointWeight_nonneg _) (sq_nonneg _)
        linarith)
  have hbound : (∫ e, G e ∂π) ≤ ∫ e, 2 * F e - 2 * M e ^ 2 ∂π :=
    integral_mono_ae hG ((hF.const_mul 2).sub (hM₂.const_mul 2)) hPoint
  have hFcomp : (∫ e, F e ∂π) = ∫ p, f p ∂(π.compProd A) :=
    (Measure.integral_compProd hf).symm
  have hGcomp : (∫ e, G e ∂π) = ∫ p, g p ∂(π.compProd B) :=
    (Measure.integral_compProd hg).symm
  rw [integral_sub (hF.const_mul 2) (hM₂.const_mul 2), integral_const_mul, integral_const_mul,
    hFcomp, hGcomp] at hbound
  have hFglobal :
    (∫ p,
        midpointWeight (midpointRNLog (π.compProd K) (π.compProd L) p) *
          Z p ^ 2 ∂(π.compProd A)) =
      ∫ p, f p ∂(π.compProd A) :=
    integral_congr_ae
      ((midpointKernelLog_compProd π K L hKL).mono fun p hp =>
        congrArg (fun t => midpointWeight t * Z p ^ 2) hp)
  have hGglobal :
    (∫ p,
        midpointWeight (midpointRNLog (π.compProd (L.prod K)) (π.compProd (K.prod L)) p) *
          Z₂ p ^ 2 ∂(π.compProd B)) =
      ∫ p, g p ∂(π.compProd B) := by
    have hprod : ∀ᵐ e ∂π, (L.prod K) e ≪ (K.prod L) e := by
      filter_upwards [hKL, hLK] with e hk hl
      simpa only [Kernel.prod_apply] using hl.prod hk
    exact
      integral_congr_ae
        ((midpointKernelLog_compProd π (L.prod K) (K.prod L) hprod).mono fun p hp =>
          congrArg (fun t => midpointWeight t * Z₂ p ^ 2) hp)
  change
    (∫ p,
        midpointWeight (midpointRNLog (π.compProd (L.prod K)) (π.compProd (K.prod L)) p) *
          Z₂ p ^ 2 ∂(π.compProd B)) ≤
      2 *
          (∫ p,
            midpointWeight (midpointRNLog (π.compProd K) (π.compProd L) p) *
              Z p ^ 2 ∂(π.compProd A)) -
        2 * (∫ e, M e ^ 2 ∂π)
  rw [hFglobal, hGglobal]
  exact hbound

end C201.AppendixB

/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173NativeHarmonicPathKernel
public import LeanPool.C173.C173GaussianFiniteMomentReadback

/-! # Actual conditional Gaussian occurrence moments on the physical window -/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace C173

open Pathwise

noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {J : Type} {P : Measure Ω}

/-- A finite collection of literal path evaluations followed by physical
spatial linear forms. Every index names one occurrence. -/
def nativePathLegs {H : ℝ} (a : J → ι → ℝ) (t : J → Horizon H) (x : StatePath ι H) (j : J) : ℝ :=
  Call27.linearMode (a j) (x (t j))

private theorem nativePathLegs_measurable {H : ℝ} (a : J → ι → ℝ) (t : J → Horizon H) :
    Measurable (nativePathLegs a t) := by
  apply Measurable.of_eval
  intro j
  have hf : Measurable (Call27.linearMode (a j)) :=
    Finset.univ.measurable_fun_sum fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
  exact hf.comp (ContinuousMap.measurable_eval (t j))

private theorem nativePathLegs_add {H : ℝ} (a : J → ι → ℝ) (t : J → Horizon H)
    (x z : StatePath ι H) : nativePathLegs a t (x + z) = nativePathLegs a t x +
      nativePathLegs a t z := by
  ext j
  simp [nativePathLegs, Call27.linearMode, mul_add, Finset.sum_add_distrib]

private theorem nativePathLegs_dark {H : ℝ} (a : J → ι → ℝ) (t : J → Horizon H)
    (x : StatePath ι H) (j : J) :
    nativePathLegs a t (Call34.darkProject x) j =
      Call27.linearMode (fun i ↦ a j i - (∑ k, a j k) / (Fintype.card ι : ℝ)) (x (t j)) := by
  change (∑ i, a j i * (x (t j) i - (∑ k, x (t j) k) / (Fintype.card ι : ℝ))) =
    ∑ i, (a j i - (∑ k, a j k) / (Fintype.card ι : ℝ)) * x (t j) i
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

variable [DecidableEq ι] [Fintype J]

omit [DecidableEq ι] [Fintype J] in
/-- For every actual scalar path input, the explicit shifted-dark kernel
makes the specified physical legs jointly Gaussian. -/
theorem native_harmonic_conditional_legs_gaussian [Finite J] [IsProbabilityMeasure P]
    (K : Matrix ι ι ℝ) (hK : K.PosDef) {T : ℝ} (hT : 0 < T)
    (path : GibbsQuarticPath P K 0 0 T) (hind : path.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (y : Call34.BrightPath H)
    (a : J → ι → ℝ) (t : J → Horizon (H : ℝ)) :
    HasGaussianLaw (nativePathLegs a t)
      (Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y) := by
  classical
  let : Fintype J := Fintype.ofFinite J
  let X := path.stateSegment H
  let D := P.map (Call34.darkProject ∘ X)
  let L := nativePathLegs a t
  let c := L (Call34.brightLift y)
  let a₀ (j : J) (i : ι) := a j i - (∑ k, a j k) / (Fintype.card ι : ℝ)
  have hHp : 0 < (H : ℝ) := NNReal.coe_pos.mpr hH
  have hProject : Continuous (Call34.darkProject (ι := ι) (H := H)) := by
    have hlift : Continuous (Call34.brightLift (ι := ι) (H := H)) :=
      ContinuousMap.continuous_postcomp _
    have hobs : Continuous (Call34.observe (ι := ι) (H := H)) :=
      ContinuousMap.continuous_postcomp _
    exact continuous_id.sub (hlift.comp hobs)
  have hD : IsGaussian (D.map L) := by
    have h0 := native_harmonic_linear_block K hK hT path hind hH a₀
      (fun j ↦ (t j).val) (fun j ↦ (t j).property)
    have he : (fun w j ↦ Call27.linearMode (a₀ j) (path.state (t j).val w)) =ᵐ[P]
        L ∘ Call34.darkProject ∘ X := by
      filter_upwards [path.stateSegment_ae_extend hHp] with w hw
      ext j
      have h := hw (t j).val (t j).property
      rw [Pathwise.extendPath, projIcc_of_mem hHp.le (t j).property] at h
      change Call27.linearMode (a₀ j) (path.state (t j).val w) =
        nativePathLegs a t (Call34.darkProject (X w)) j
      rw [nativePathLegs_dark, show X w (t j) = path.state (t j).val w from h]
    have hGauss := h0.congr he
    have hMeas : AEMeasurable (Call34.darkProject ∘ X) P :=
      hProject.measurable.comp_aemeasurable (path.stateSegment_aemeasurable hHp)
    change IsGaussian ((P.map (Call34.darkProject ∘ X)).map L)
    rw [AEMeasurable.map_map_of_aemeasurable (nativePathLegs_measurable a t).aemeasurable hMeas]
    exact hGauss.isGaussian_map
  have hL : Measurable L := nativePathLegs_measurable a t
  change HasGaussianLaw L (Call34.shiftedDarkKernel D y)
  rw [Call34.shiftedDarkKernel_apply]
  refine ⟨hL.aemeasurable, ?_⟩
  have hAdd : Measurable (fun z : StatePath ι H ↦ z + Call34.brightLift y) :=
    measurable_id.add_const _
  rw [Measure.map_map hL hAdd]
  have hcomp : L ∘ (fun z : StatePath ι H ↦ z + Call34.brightLift y) =
      (fun x : J → ℝ ↦ x + c) ∘ L := by
    funext z
    exact nativePathLegs_add a t z (Call34.brightLift y)
  have hc : Measurable (fun x : J → ℝ ↦ x + c) := measurable_id.add_const _
  rw [hcomp, ← Measure.map_map hc hL]
  infer_instance

variable [DecidableEq J]

omit [DecidableEq ι] [Fintype J] [DecidableEq J] in
/-- The actual conditional occurrence-product integral equals Wick's
polynomial in the actual conditional means and covariances. The explicit
kernel supplies this formula at every observation path. -/
theorem native_harmonic_conditional_occurrence [Finite J] [IsProbabilityMeasure P]
    (K : Matrix ι ι ℝ) (hK : K.PosDef) {T : ℝ} (hT : 0 < T)
    (path : GibbsQuarticPath P K 0 0 T) (hind : path.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (y : Call34.BrightPath H)
    (a : J → ι → ℝ) (t : J → Horizon (H : ℝ)) (xs : List J) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
    let X := nativePathLegs a t
    let m := fun j ↦ ∫ x, X x j ∂μ
    let S : Matrix J J ℝ := fun j k ↦ cov[fun x ↦ X x j, fun x ↦ X x k; μ]
    (∫ x, Call29.occurrenceProduct (X x) xs ∂μ) = Call17.wickFuel m S xs.length xs := by
  classical
  let : Fintype J := Fintype.ofFinite J
  exact gaussian_native_occurrence_eq_wick (native_harmonic_conditional_legs_gaussian K hK hT path
    hind hH y a t) xs

end
end C173

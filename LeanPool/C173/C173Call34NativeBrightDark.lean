/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173SolutionGraph
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.Prod

/-! # Native bright and dark continuous path laws

The upstream input is a scalarized joint Gaussian process and its exact
cross covariances, not a new initial law or any likelihood identity.
-/

@[expose] public section
noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal

namespace C173.Call34
open C173.Pathwise

variable {ι : Type*} [Fintype ι] {H : ℝ}

/-- Scalar continuous paths on the same horizon as the full native path. -/
abbrev BrightPath (H : ℝ) := C(Horizon H, ℝ)

/-- Evaluate at the actual time labels of the scalar path. -/
def brightCode (y : BrightPath H) : Horizon H → ℝ := fun t => y t

/-- Evaluate the vector path at an actual time and site, allowing all repeats. -/
def darkCode (z : StatePath ι H) : Horizon H × ι → ℝ := fun j => z j.1 j.2

/-- Scalar path evaluations generate its actual Borel sigma-algebra. -/
theorem brightCode_comap :
    (inferInstance : MeasurableSpace (Horizon H → ℝ)).comap brightCode =
      (inferInstance : MeasurableSpace (BrightPath H)) := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp, Function.comp_def, brightCode]

omit [Fintype ι] in
/-- The time/site scalar evaluations generate the full vector-path Borel
sigma-algebra. This uses continuous-path evaluation generation as in Call 22. -/
theorem darkCode_comap [Finite ι] :
    (inferInstance : MeasurableSpace (Horizon H × ι → ℝ)).comap darkCode =
      (inferInstance : MeasurableSpace (StatePath ι H)) := by
  let : Fintype ι := Fintype.ofFinite ι
  have hD : Measurable (darkCode (ι := ι) (H := H)) := by
    apply Measurable.of_eval
    intro j
    exact (measurable_pi_apply j.2).comp (ContinuousMap.measurable_eval j.1)
  apply le_antisymm hD.comap_le
  let m : MeasurableSpace (StatePath ι H) :=
    (inferInstance : MeasurableSpace (Horizon H × ι → ℝ)).comap darkCode
  have hcode : Measurable[m] (darkCode (ι := ι) (H := H)) :=
    comap_measurable _
  change ContinuousMap.measurableSpace ≤ m
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  refine iSup_le fun t ↦ ?_
  have heval : Measurable[m] (fun z : StatePath ι H ↦ z t) :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply (t, i)).comp hcode
  exact heval.comap_le

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

omit [Fintype ι] in
/-- Finite scalarized joint Gaussian blocks and zero cross covariances give
independence of both full continuous paths, not just paired-time independence. -/
theorem path_indep_of_gaussian_blocks [Finite ι]
    {Y : Ω → BrightPath H} {Z : Ω → StatePath ι H}
    (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hG : IsGaussianProcess
      (Sum.elim (fun t ω => Y ω t) (fun j : Horizon H × ι => fun ω => Z ω j.1 j.2)) P)
    (hC : ∀ t s i, cov[fun ω => Y ω t, fun ω => Z ω s i; P] = 0) :
    IndepFun Y Z P := by
  let : Fintype ι := Fintype.ofFinite ι
  have hcodes := hG.indepFun_of_covariance_eq_zero
    (fun t => (ContinuousMap.measurable_eval t).comp_aemeasurable hY)
    (fun j : Horizon H × ι =>
      ((measurable_pi_apply j.2).comp (ContinuousMap.measurable_eval j.1)).comp_aemeasurable hZ)
    (fun t j => hC t j.1 j.2)
  have hi := (IndepFun_iff_Indep _ _ _).1 hcodes
  change Indep ((inferInstance : MeasurableSpace (Horizon H → ℝ)).comap (brightCode ∘ Y))
    ((inferInstance : MeasurableSpace (Horizon H × ι → ℝ)).comap (darkCode ∘ Z)) P at hi
  rw [← MeasurableSpace.comap_comp, ← MeasurableSpace.comap_comp,
    brightCode_comap, darkCode_comap] at hi
  exact (IndepFun_iff_Indep _ _ _).2 hi

/-- The actual observation is the unweighted sum of full path coordinates. -/
def observe (x : StatePath ι H) : BrightPath H := unweightedReadout.comp x

/-- Lift the scalar path into the constant-vector line using the true inverse
site count. Site count positivity is needed for interpreting this as projection. -/
def brightLift (y : BrightPath H) : StatePath ι H :=
  (⟨fun r : ℝ => fun _ : ι => r / (Fintype.card ι : ℝ),
     continuous_pi (fun _ => continuous_id.div_const _)⟩ : C(ℝ, ι → ℝ)).comp y

/-- Bright lifting and dark translation reconstruct a full path. -/
def translatePath (p : BrightPath H × StatePath ι H) : StatePath ι H :=
  p.2 + brightLift p.1

/-- The fixed dark law translated by the observed bright path, as an actual kernel. -/
def shiftedDarkKernel (ν : Measure (StatePath ι H)) : Kernel (BrightPath H) (StatePath ι H) :=
  (Kernel.id ×ₖ Kernel.const (BrightPath H) ν).map translatePath

private theorem measurable_translatePath :
    Measurable (translatePath (ι := ι) (H := H)) := by
  have hL : Continuous (brightLift (ι := ι) (H := H)) :=
    ContinuousMap.continuous_postcomp _
  exact (continuous_snd.add (hL.comp continuous_fst)).measurable

/-- The shifted kernel has the literal translation formula at every scalar
path, even for paths outside an a.e. canonical version's defining set. -/
theorem shiftedDarkKernel_apply (ν : Measure (StatePath ι H)) [IsFiniteMeasure ν]
    (y : BrightPath H) :
    shiftedDarkKernel ν y = ν.map (fun z => z + brightLift y) := by
  rw [shiftedDarkKernel, Kernel.map_apply _ measurable_translatePath,
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map measurable_translatePath measurable_prodMk_left]
  rfl

/-- Joint independence and exact reconstruction identify the canonical
conditional law of the actual full path, up to the correct observed null set. -/
theorem condDistrib_eq_shiftedDarkKernel [IsProbabilityMeasure P]
    {X : Ω → StatePath ι H} {Y : Ω → BrightPath H} {Z : Ω → StatePath ι H}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hYZ : IndepFun Y Z P) (hrec : X =ᵐ[P] fun ω => translatePath (Y ω, Z ω)) :
    condDistrib X Y P =ᵐ[P.map Y] shiftedDarkKernel (P.map Z) := by
  let : CompleteSpace (StatePath ι H) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (Horizon H) (ι → ℝ)).completeSpace
  let : PolishSpace (StatePath ι H) := inferInstance
  let ν := P.map Z
  let F : (BrightPath H × StatePath ι H) → (BrightPath H × StatePath ι H) :=
    fun p => (p.1, translatePath p)
  have hF : Measurable F := measurable_fst.prodMk measurable_translatePath
  have hK : IsFiniteKernel (shiftedDarkKernel ν) := by
    unfold shiftedDarkKernel
    infer_instance
  let : IsFiniteKernel (shiftedDarkKernel ν) := hK
  apply condDistrib_ae_eq_of_measure_eq_compProd hY hX
  calc
    P.map (fun ω => (Y ω, X ω)) = (P.map (fun ω => (Y ω, Z ω))).map F := by
      rw [AEMeasurable.map_map_of_aemeasurable hF.aemeasurable (hY.prodMk hZ)]
      apply Measure.map_congr
      filter_upwards [hrec] with ω hω
      exact Prod.ext rfl hω
    _ = ((P.map Y).prod ν).map F := by rw [hYZ.map_prod_eq_prod_map_map hY hZ]
    _ = (P.map Y) ⊗ₘ shiftedDarkKernel ν := by
      ext s hs
      rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs), Measure.compProd_apply hs]
      apply lintegral_congr
      intro y
      rw [shiftedDarkKernel_apply]
      have hTranslate : Measurable (fun z : StatePath ι H ↦ z + brightLift y) :=
        measurable_translatePath.comp measurable_prodMk_left
      exact (Measure.map_apply hTranslate (measurable_prodMk_left hs)).symm

/-- Subtract the native constant-line lift pointwise from the full path. -/
def darkProject (x : StatePath ι H) : StatePath ι H :=
  x - brightLift (observe x)

/-- The native full-path law uses its own literal scalar readout, and its
canonical conditional kernel is the translated actual dark path marginal. -/
theorem nativeState_condDistrib_of_blocks [IsProbabilityMeasure P]
    {X : Ω → StatePath ι H} (hX : AEMeasurable X P)
    (hG : IsGaussianProcess
      (Sum.elim (fun t ω => observe (X ω) t)
        (fun j : Horizon H × ι => fun ω => darkProject (X ω) j.1 j.2)) P)
    (hC : ∀ t s i, cov[fun ω => observe (X ω) t,
      fun ω => darkProject (X ω) s i; P] = 0) :
    condDistrib id (observe (ι := ι) (H := H)) (P.map X) =ᵐ[(P.map X).map observe]
      shiftedDarkKernel (P.map (darkProject ∘ X)) := by
  let : CompleteSpace (StatePath ι H) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (Horizon H) (ι → ℝ)).completeSpace
  let : PolishSpace (StatePath ι H) := inferInstance
  have hobs : Continuous (observe (ι := ι) (H := H)) :=
    ContinuousMap.continuous_postcomp _
  have hlift : Continuous (brightLift (ι := ι) (H := H)) :=
    ContinuousMap.continuous_postcomp _
  have hproj : Continuous (darkProject (ι := ι) (H := H)) :=
    continuous_id.sub (hlift.comp hobs)
  have hY := hobs.measurable.comp_aemeasurable hX
  have hZ := hproj.measurable.comp_aemeasurable hX
  have hi := path_indep_of_gaussian_blocks hY hZ hG hC
  have hr : X =ᵐ[P] fun ω => translatePath ((observe ∘ X) ω, (darkProject ∘ X) ω) :=
    Filter.Eventually.of_forall fun ω => by
      simp only [translatePath, darkProject, Function.comp_apply, sub_add_cancel]
  have hk := condDistrib_eq_shiftedDarkKernel hX hY hZ hi hr
  rw [AEMeasurable.map_map_of_aemeasurable hobs.measurable.aemeasurable hX]
  exact (condDistrib_map (ν := P) (X := observe) (Y := id)
    hobs.measurable.aemeasurable measurable_id.aemeasurable hX).trans hk

end C173.Call34

/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

import LeanPool.AnomalousRegularization.Velocity.Port.Section2JointInduction
import LeanPool.AnomalousDiffusion.AVenhance.Infra.Flow.JointSmoothFromFixedStart
public import LeanPool.AnomalousRegularization.Velocity.Port.AppB2Smoothness
import LeanPool.AnomalousDiffusion.AVenhance.Infra.FaaDiBruno.FlowDnInduction.SmallTime
import LeanPool.AnomalousDiffusion.AVenhance.Infra.Construction.StreamAdmissible
import LeanPool.AnomalousDiffusion.AVenhance.Infra.FaaDiBruno.TransportSharpEstimate
import LeanPool.AnomalousDiffusion.AVenhance.Infra.FaaDiBruno.TransportTimeAnalyticity
import LeanPool.AnomalousDiffusion.AVenhance.Infra.Flow.GradientDeviation
import LeanPool.AnomalousDiffusion.AVenhance.Statements.FlowDefs.FlowIsFlow
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Tactic.Monotonicity.Lemmas

/-! Smooth flow identities for the OC stream velocity.

This port establishes the qualitative joint smoothness and spatial Jacobian
regularity used by the source core. Scale uniform quantitative bounds remain
separate and require the stream and material induction.
-/

@[expose] public section

open Homogenization MeasureTheory AVenhance
open scoped ContDiff

namespace AVRegularity.Velocity.Port.Section2FlowRegularityCore

open AVRegularity.Velocity.Port.Section2FlowIdentities
open AVRegularity.Velocity.Port.AppB2FieldBounds
open AVRegularity.Velocity.Port.Section2Induction

/-- The maximum component derivative bound of the flow Jacobian through the chosen order. -/
noncomputable def flowJacobianBarNorm (n : ℕ) (R : ℝ)
    (J : Vec 2 → Vec 2 →L[ℝ] Vec 2) : ENNReal :=
  ⨆ i : Fin 2, ⨆ j : Fin 2,
    AVenhance.barNorm n R (fun x : Vec 2 => J x (basisVec j) i)

theorem derivativeSup_postCLM_le
    {n : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (f : Vec 2 → F) (hf : ContDiff ℝ n f)
    (hL : ‖L‖ ≤ 1) :
    FaaDiBruno.derivativeSup n (fun x => L (f x)) ≤
      FaaDiBruno.derivativeSup n f :=
  AVRegularity.Velocity.Port.AppB2FieldBounds.derivativeSup_postCLM_le L f hf hL

theorem snorm_postCLM_le {n : ℕ} {R : ℝ} {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (f : Vec 2 → F) (hf : ContDiff ℝ n f)
    (hL : ‖L‖ ≤ 1) :
    FaaDiBruno.snorm (fun x => L (f x)) n R ≤ FaaDiBruno.snorm f n R := by
  unfold FaaDiBruno.snorm
  gcongr
  exact derivativeSup_postCLM_le L f hf hL

theorem snorm_neg_eq_vec {n : ℕ} {R : ℝ} (f : Vec 2 → Vec 2) :
    FaaDiBruno.snorm (fun x => -f x) n R = FaaDiBruno.snorm f n R := by
  open FaaDiBruno in
  have hpartial (I : Fin n → Fin 2) :
      partialSup n (fun x => -f x) I = partialSup n f I := by
    unfold partialSup
    rw [eLpNormEssSup_eq_essSup_eNorm, eLpNormEssSup_eq_essSup_eNorm]
    apply essSup_congr_ae
    filter_upwards with x
    have h : orderedPartial n (fun x => -f x) x I = -orderedPartial n f x I := by
      change iteratedFDeriv ℝ n
        (fun z : VecOne 2 => -f ((vecOneEquiv 2) z)) (WithLp.toLp 1 x)
          (fun j => coordinateVectorOne 2 (I j)) =
        -iteratedFDeriv ℝ n
          (fun z : VecOne 2 => f ((vecOneEquiv 2) z)) (WithLp.toLp 1 x)
            (fun j => coordinateVectorOne 2 (I j))
      rw [show (fun z : VecOne 2 => -f ((vecOneEquiv 2) z)) =
        -(fun z : VecOne 2 => f ((vecOneEquiv 2) z)) by rfl, iteratedFDeriv_neg]
      rfl
    rw [h]
    simp
  have hderiv : FaaDiBruno.derivativeSup n (fun x => -f x) =
      FaaDiBruno.derivativeSup n f := by
    unfold FaaDiBruno.derivativeSup
    apply le_antisymm
    · refine iSup_le fun I => ?_
      rw [hpartial I]
      exact le_iSup_of_le I le_rfl
    · refine iSup_le fun I => ?_
      rw [← hpartial I]
      exact le_iSup_of_le I le_rfl
  unfold FaaDiBruno.snorm
  rw [hderiv]

/-- Project a flow derivative matrix to the indicated entry. -/
noncomputable def flowMatrixEntryCLM (i j : Fin 2) :
    FaaDiBruno.FlowMatrix →L[ℝ] ℝ :=
  ContinuousLinearMap.mk
    { toFun := fun A => A i j
      map_add' := by intro A B; rfl
      map_smul' := by intro c A; rfl }
    (by fun_prop)

theorem flowMatrixEntryCLM_norm_le (i j : Fin 2) :
    ‖flowMatrixEntryCLM i j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro A
  calc
    ‖flowMatrixEntryCLM i j A‖ = ‖A i j‖ := rfl
    _ ≤ ‖A i‖ := norm_le_pi_norm _ _
    _ ≤ ‖A‖ := norm_le_pi_norm _ _
    _ = 1 * ‖A‖ := by ring

theorem flowMatrixBarNorm_le_snorm
    (F : Vec 2 → FaaDiBruno.FlowMatrix) (n : ℕ) (R B : ℝ)
    (hF : ContDiff ℝ n F)
    (hbound : FaaDiBruno.snorm F n R ≤ ENNReal.ofReal B) :
    (⨆ i : Fin 2, ⨆ j : Fin 2,
      AVenhance.barNorm n R (fun x => F x i j)) ≤ ENNReal.ofReal B := by
  refine iSup_le fun i => iSup_le fun j => ?_
  let L := flowMatrixEntryCLM i j
  let g : Vec 2 → ℝ := fun x => L (F x)
  have hg : ContDiff ℝ n g := L.contDiff.comp hF
  have hfun : (fun x : Vec 2 => F x i j) = g := by
    funext x
    rfl
  calc
    AVenhance.barNorm n R (fun x => F x i j) = FaaDiBruno.snorm g n R := by
      rw [hfun]
      exact AVRegularity.Velocity.Port.ExplicitBarNorm.barNorm_eq_snorm (f := g) hg
    _ ≤ FaaDiBruno.snorm F n R :=
      snorm_postCLM_le L F hF (flowMatrixEntryCLM_norm_le i j)
    _ ≤ ENNReal.ofReal B := hbound

theorem flowJacobianBarNorm_le_spatialGradient_snorm
    (f : Vec 2 → Vec 2) (n : ℕ) (R B : ℝ)
    (hGrad : ContDiff ℝ n (FaaDiBruno.spatialGradientMatrix f))
    (hbound : FaaDiBruno.snorm (FaaDiBruno.spatialGradientMatrix f) n R ≤
      ENNReal.ofReal B) :
    flowJacobianBarNorm n R (fun x => fderiv ℝ f x) ≤ ENNReal.ofReal B := by
  unfold flowJacobianBarNorm
  refine iSup_le fun i => iSup_le fun j => ?_
  let L := flowMatrixEntryCLM i j
  let S : Vec 2 → FaaDiBruno.FlowMatrix := FaaDiBruno.spatialGradientMatrix f
  let g : Vec 2 → ℝ := fun x => L (S x)
  have hg : ContDiff ℝ n g := L.contDiff.comp hGrad
  have hentry (x : Vec 2) : g x = (fderiv ℝ f x (basisVec j)) i := by
    simp [g, S, L, flowMatrixEntryCLM, FaaDiBruno.spatialGradientMatrix,
      FaaDiBruno.coordinateVector, Homogenization.basisVec]
  calc
    AVenhance.barNorm n R (fun x => (fderiv ℝ f x (basisVec j)) i) =
        FaaDiBruno.snorm g n R := by
          have hfun : (fun x => (fderiv ℝ f x (basisVec j)) i) = g := by
            funext x
            exact (hentry x).symm
          rw [hfun]
          exact AVRegularity.Velocity.Port.ExplicitBarNorm.barNorm_eq_snorm (f := g) hg
    _ ≤ FaaDiBruno.snorm S n R := snorm_postCLM_le L S hGrad
      (flowMatrixEntryCLM_norm_le i j)
    _ ≤ ENNReal.ofReal B := hbound

theorem partialFDeriv_joint_contDiff
    {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : P × E → F) (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun z : P × E => fderiv ℝ (fun y : E => G (z.1, y)) z.2) := by
  let D : P × E → E →L[ℝ] F := fun z =>
    (fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ P E)
  have hD : ContDiff ℝ (⊤ : ℕ∞) D := by
    exact (hG.fderiv_right (by simp)).clm_comp contDiff_const
  have hEq (z : P × E) :
      fderiv ℝ (fun y : E => G (z.1, y)) z.2 = D z := by
    rcases z with ⟨p, x⟩
    have htotal : HasFDerivAt G (fderiv ℝ G (p, x)) (p, x) :=
      (hG.differentiable (by simp) (p, x)).hasFDerivAt
    have hcomp := htotal.comp x (hasFDerivAt_prodMk_right p x)
    have hslice : HasFDerivAt (fun y : E => G (p, y)) (D (p, x)) x := by
      simpa [D, Function.comp_def] using hcomp
    simpa using hslice.fderiv
  simpa only [hEq] using hD

/-- All joint derivatives of the forward flow exist for an admissible
stream velocity. -/
theorem streamFlow_joint_smooth {φ : ℝ → Vec 2 → ℝ}
    (hφ : IsAdmissibleStream φ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec 2 × ℝ => streamFlow φ hφ p.1 p.2.1 p.2.2) := by
  let b : ℝ → Vec 2 → Vec 2 := streamVel φ
  let X : ℝ → Vec 2 → ℝ → Vec 2 := streamFlow φ hφ
  have hb : Infra.Flow.SmoothPeriodicField b :=
    AVenhance.Infra.Construction.smoothPeriodic_streamVel hφ
  have hX : IsFlow b X := by
    dsimp [X, b, streamFlow]
    exact AVenhance.flow_isFlow (streamVel φ) hφ.vel_continuous hφ.vel_lipschitz
  simpa [X] using Infra.Flow.flow_joint_contDiff_infty hb hX

/-- All joint derivatives of the reverse flow exist for an admissible
stream velocity. -/
theorem streamFlowInv_joint_smooth {φ : ℝ → Vec 2 → ℝ}
    (hφ : IsAdmissibleStream φ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec 2 × ℝ => streamFlowInv φ hφ p.1 p.2.1 p.2.2) := by
  let b : ℝ → Vec 2 → Vec 2 := streamVel φ
  let X : ℝ → Vec 2 → ℝ → Vec 2 := streamFlow φ hφ
  have hb : Infra.Flow.SmoothPeriodicField b :=
    AVenhance.Infra.Construction.smoothPeriodic_streamVel hφ
  have hX : IsFlow b X := by
    dsimp [X, b, streamFlow]
    exact AVenhance.flow_isFlow (streamVel φ) hφ.vel_continuous hφ.vel_lipschitz
  have hInv := Infra.Flow.flow_inverse_joint_contDiff_infty hb hX
  have heq :
      (fun p : ℝ × Vec 2 × ℝ => streamFlowInv φ hφ p.1 p.2.1 p.2.2) =
        (fun p => X p.2.2 p.2.1 p.1) := by
    funext p
    simp [streamFlowInv, streamFlow, AVenhance.flowInv, X]
  rw [heq]
  exact hInv

/-- The forward flow Jacobian is jointly smooth in start time, offset, and
evaluation point. -/
theorem streamFlowJacobian_joint_smooth {φ : ℝ → Vec 2 → ℝ}
    (hφ : IsAdmissibleStream φ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × Vec 2 =>
        streamFlowJacobian φ hφ p.1.2 p.1.1 p.2) := by
  have hX := streamFlow_joint_smooth hφ
  let G : (ℝ × ℝ) × Vec 2 → Vec 2 := fun p =>
    streamFlow φ hφ (p.1.1 + p.1.2) p.2 p.1.1
  have hmap : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × Vec 2 => (p.1.1 + p.1.2, p.2, p.1.1)) := by
    fun_prop
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := by
    have hcomp := hX.comp hmap
    simpa [G, Function.comp_def] using hcomp
  have hpartial := partialFDeriv_joint_contDiff G hG
  simpa [G, streamFlowJacobian] using hpartial

/-- The reverse flow Jacobian is jointly smooth in start time, offset, and
evaluation point. -/
theorem streamFlowInvJacobian_joint_smooth {φ : ℝ → Vec 2 → ℝ}
    (hφ : IsAdmissibleStream φ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × Vec 2 =>
        streamFlowInvJacobian φ hφ p.1.2 p.1.1 p.2) := by
  have hX := streamFlowInv_joint_smooth hφ
  let G : (ℝ × ℝ) × Vec 2 → Vec 2 := fun p =>
    streamFlowInv φ hφ (p.1.1 + p.1.2) p.2 p.1.1
  have hmap : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × Vec 2 => (p.1.1 + p.1.2, p.2, p.1.1)) := by
    fun_prop
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := by
    have hcomp := hX.comp hmap
    simpa [G, Function.comp_def] using hcomp
  have hpartial := partialFDeriv_joint_contDiff G hG
  simpa [G, streamFlowInvJacobian] using hpartial

theorem constructionFlow_joint_smooth {α s q : ℝ} {Λ : ℕ} {ζ : ℝ → ℝ}
    (D : JetRecursionData α s q Λ ζ) {Φ : ℕ → ℝ → Vec 2 → ℝ}
    (hseq : AVRegularity.IsOCStreamSeq α q Λ ζ Φ) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec 2 × ℝ =>
        constructionFlow D hseq m p.1 p.2.1 p.2.2) := by
  exact streamFlow_joint_smooth
    (AVRegularity.Velocity.streamSeq_admissible D.hζ D.hΛ hseq m)

theorem constructionFlowInv_joint_smooth {α s q : ℝ} {Λ : ℕ} {ζ : ℝ → ℝ}
    (D : JetRecursionData α s q Λ ζ) {Φ : ℕ → ℝ → Vec 2 → ℝ}
    (hseq : AVRegularity.IsOCStreamSeq α q Λ ζ Φ) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec 2 × ℝ =>
        constructionFlowInv D hseq m p.1 p.2.1 p.2.2) := by
  exact streamFlowInv_joint_smooth
    (AVRegularity.Velocity.streamSeq_admissible D.hζ D.hΛ hseq m)

theorem constructionFlowJacobian_joint_smooth {α s q : ℝ} {Λ : ℕ}
    {ζ : ℝ → ℝ} (D : JetRecursionData α s q Λ ζ)
    {Φ : ℕ → ℝ → Vec 2 → ℝ}
    (hseq : AVRegularity.IsOCStreamSeq α q Λ ζ Φ) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × Vec 2 =>
        constructionFlowJacobian D hseq m p.1.2 p.1.1 p.2) := by
  exact streamFlowJacobian_joint_smooth
    (AVRegularity.Velocity.streamSeq_admissible D.hζ D.hΛ hseq m)

theorem constructionFlowInvJacobian_joint_smooth {α s q : ℝ} {Λ : ℕ}
    {ζ : ℝ → ℝ} (D : JetRecursionData α s q Λ ζ)
    {Φ : ℕ → ℝ → Vec 2 → ℝ}
    (hseq : AVRegularity.IsOCStreamSeq α q Λ ζ Φ) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × Vec 2 =>
        constructionFlowInvJacobian D hseq m p.1.2 p.1.1 p.2) := by
  exact streamFlowInvJacobian_joint_smooth
    (AVRegularity.Velocity.streamSeq_admissible D.hζ D.hΛ hseq m)

/-- The pulled-back forward Jacobian is jointly smooth in both times and
the evaluation point. -/
theorem constructionComposedFlowJacobian_joint_smooth
    {α s q : ℝ} {Λ : ℕ} {ζ : ℝ → ℝ}
    (D : JetRecursionData α s q Λ ζ) {Φ : ℕ → ℝ → Vec 2 → ℝ}
    (hseq : AVRegularity.IsOCStreamSeq α q Λ ζ Φ) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × Vec 2 =>
        constructionComposedFlowJacobian D hseq m p.1.1 p.1.2 p.2) := by
  have hJ := constructionFlowJacobian_joint_smooth D hseq m
  have hInv := constructionFlowInv_joint_smooth D hseq m
  let H : (ℝ × ℝ) × Vec 2 → Vec 2 →L[ℝ] Vec 2 := fun p =>
    constructionFlowJacobian D hseq m p.1.2 p.1.1
      (constructionFlowInv D hseq m (p.1.1 + p.1.2) p.2 p.1.1)
  have hmap : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × Vec 2 =>
        ((p.1.1, p.1.2),
          constructionFlowInv D hseq m (p.1.1 + p.1.2) p.2 p.1.1)) := by
    have hinv : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : (ℝ × ℝ) × Vec 2 =>
          constructionFlowInv D hseq m (p.1.1 + p.1.2) p.2 p.1.1) := by
      have htime : ContDiff ℝ (⊤ : ℕ∞)
          (fun p : (ℝ × ℝ) × Vec 2 => (p.1.1 + p.1.2, p.2, p.1.1)) := by
        fun_prop
      exact hInv.comp htime
    exact contDiff_fst.prodMk hinv
  have hH : ContDiff ℝ (⊤ : ℕ∞) H := by
    exact hJ.comp hmap
  have heq (p : (ℝ × ℝ) × Vec 2) :
      H p = constructionComposedFlowJacobian D hseq m p.1.1 p.1.2 p.2 := by
    rfl
  have hfun : H = (fun p : (ℝ × ℝ) × Vec 2 =>
      constructionComposedFlowJacobian D hseq m p.1.1 p.1.2 p.2) := by
    funext p
    exact heq p
  rw [← hfun]
  exact hH

theorem section2_composed_jacobian_smooth
    {α s q : ℝ} {Λ : ℕ} {ζ : ℝ → ℝ}
    (D : JetRecursionData α s q Λ ζ) {Φ : ℕ → ℝ → Vec 2 → ℝ}
    (hseq : AVRegularity.IsOCStreamSeq α q Λ ζ Φ) (m : ℕ) (s t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Vec 2 => constructionComposedFlowJacobian D hseq m s t x) := by
  have hComp := constructionComposedFlowJacobian_joint_smooth D hseq m
  have hmap : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec 2 => ((s, t), x)) := by
    fun_prop
  have h := hComp.comp hmap
  simpa only [Function.comp_def] using h

theorem section2_material_jacobian_time_diff
    {α s q : ℝ} {Λ : ℕ} {ζ : ℝ → ℝ}
    (D : JetRecursionData α s q Λ ζ) {Φ : ℕ → ℝ → Vec 2 → ℝ}
    (hseq : AVRegularity.IsOCStreamSeq α q Λ ζ Φ) (m : ℕ) (s t : ℝ)
    (i j : Fin 2) (x : Vec 2) :
    DifferentiableAt ℝ
      (fun r => constructionComposedFlowJacobian D hseq m s r x
        (basisVec j) i) t := by
  have hComp := constructionComposedFlowJacobian_joint_smooth D hseq m
  have hentry : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × Vec 2 =>
        constructionComposedFlowJacobian D hseq m p.1.1 p.1.2 p.2
          (basisVec j) i) := by
    exact (contDiff_apply ℝ (fun _ => ℝ) i).comp (hComp.clm_apply contDiff_const)
  have hmap : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => ((s, r), x)) := by
    fun_prop
  have h := hentry.comp hmap
  have hEq : (fun r : ℝ =>
      (fun p : (ℝ × ℝ) × Vec 2 =>
        constructionComposedFlowJacobian D hseq m p.1.1 p.1.2 p.2
          (basisVec j) i) ((s, r), x)) =
      (fun r => constructionComposedFlowJacobian D hseq m s r x
        (basisVec j) i) := by
    funext r
    rfl
  have hd := (h.contDiffAt (x := t)).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ (fun r : ℝ =>
      (fun p : (ℝ × ℝ) × Vec 2 =>
        constructionComposedFlowJacobian D hseq m p.1.1 p.1.2 p.2
          (basisVec j) i) ((s, r), x)) t := by
    simpa only [Function.comp_def] using hd
  rw [hEq] at hd'
  exact hd'

theorem section2_inverse_jacobian_time_diff
    {α s q : ℝ} {Λ : ℕ} {ζ : ℝ → ℝ}
    (D : JetRecursionData α s q Λ ζ) {Φ : ℕ → ℝ → Vec 2 → ℝ}
    (hseq : AVRegularity.IsOCStreamSeq α q Λ ζ Φ) (m : ℕ)
    (t s : ℝ) (x : Vec 2) :
    DifferentiableAt ℝ
      (fun r => constructionFlowInvJacobian D hseq m r s x) t := by
  have hJ := constructionFlowInvJacobian_joint_smooth D hseq m
  have hmap : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => ((s, r), x)) := by
    fun_prop
  have h := hJ.comp hmap
  have hEq : (fun r : ℝ =>
      (fun p : (ℝ × ℝ) × Vec 2 =>
        constructionFlowInvJacobian D hseq m p.1.2 p.1.1 p.2) ((s, r), x)) =
      (fun r => constructionFlowInvJacobian D hseq m r s x) := by
    funext r
    rfl
  have hd := (h.contDiffAt (x := t)).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ (fun r : ℝ =>
      (fun p : (ℝ × ℝ) × Vec 2 =>
        constructionFlowInvJacobian D hseq m p.1.2 p.1.1 p.2) ((s, r), x)) t := by
    simpa only [Function.comp_def] using hd
  rw [hEq] at hd'
  exact hd'

/-- The source first-derivative flow-closeness estimate, from the current
stream-induction level. -/
theorem section2_flow_close_from_current_induction
    {α s q : ℝ} {Λ : ℕ} {ζ : ℝ → ℝ}
    (D : JetRecursionData α s q Λ ζ) {Φ : ℕ → ℝ → Vec 2 → ℝ}
    (hseq : AVRegularity.IsOCStreamSeq α q Λ ζ Φ)
    (m : ℕ) (hcurrent : Section2StreamInductionHypothesis D Φ m)
    (s t : ℝ)
    (ht : |t| ≤ 2 ^ (-25 : ℤ) * (D.velocityAmplitude m)⁻¹)
    (x : Vec 2) :
    ‖constructionFlowJacobian D hseq m t s x -
      ContinuousLinearMap.id ℝ (Vec 2)‖ ≤
        2 ^ 23 * |t| * D.velocityAmplitude m ∧
      2 ^ 23 * |t| * D.velocityAmplitude m ≤ 1 / 4 := by
  let b : ℝ → Vec 2 → Vec 2 := streamVel (Φ m)
  let X : ℝ → Vec 2 → ℝ → Vec 2 := constructionFlow D hseq m
  let Rm : ℝ := D.radius m
  let Mm : ℝ := D.jetSize m
  let Cf : ℝ := Mm / Rm
  have hRm : 0 < Rm := by
    dsimp [Rm]
    exact AVRegularity.Velocity.Port.Section2Scales.section2_radius_pos D m
  have hMm : 0 < Mm := by
    dsimp [Mm]
    exact AVRegularity.Velocity.Port.Section2Scales.section2_amplitude_pos D m
  have ha : 0 < D.velocityAmplitude m := by
    rw [D.velocityAmplitude_eq]
    exact Real.rpow_pos_of_pos (D.epsilon_pos m) _
  have hMbound : Mm ≤ 2 ^ 19 * D.velocityAmplitude m := by
    dsimp [Mm]
    exact AVRegularity.Velocity.Port.Scalars.full_amplitude_recurrence_bound D m
  have hCf : 0 < Cf := by dsimp [Cf]; positivity
  have hfield : ∀ r, FaaDiBruno.snorm (b r) 1 Rm ≤ ENNReal.ofReal Cf := by
    intro r
    have hs := AppB2FieldBounds.section2_streamVel_snorm_bound
      D hseq hcurrent (n := 1) (by norm_num) r
    simpa [b, Rm, Mm, Cf] using hs
  have hφ := AVRegularity.Velocity.streamSeq_admissible D.hζ D.hΛ hseq m
  have hb : Infra.Flow.SmoothPeriodicField b := by
    dsimp [b]
    exact AVenhance.Infra.Construction.smoothPeriodic_streamVel hφ
  have hX : IsFlow b X := by
    dsimp [X, b, Section2FlowIdentities.constructionFlow]
    exact AVenhance.flow_isFlow (streamVel (Φ m)) hφ.vel_continuous hφ.vel_lipschitz
  have hDb := Infra.Flow.jointSpatialFDeriv_bound_of_snorm hb hCf hRm hfield
  have hLnonneg : 0 ≤ Mm / 2 := by positivity
  have hDb' : ∀ r y, ‖Infra.Flow.jointSpatialFDeriv b r y‖ ≤ Mm / 2 := by
    intro r y
    have hd := hDb r y
    have heq : 2 * Cf * Rm / 4 = Mm / 2 := by
      dsimp [Cf, Rm, Mm]
      calc
        2 * (D.jetSize m / D.radius m) * D.radius m / 4 =
            (D.jetSize m / D.radius m) * D.radius m / 2 := by ring
        _ = D.jetSize m / 2 := by
          rw [div_mul_cancel₀ _ (ne_of_gt
            (AVRegularity.Velocity.Port.Section2Scales.section2_radius_pos D m))]
    rw [heq] at hd
    simpa [Mm] using hd
  have htimeSmall : (Mm / 2) * |(s + t) - s| ≤ 1 := by
    have hma : Mm * (D.velocityAmplitude m)⁻¹ ≤ 2 ^ 19 := by
      rw [← div_eq_mul_inv]
      apply (div_le_iff₀ ha).2
      dsimp [Mm] at hMbound
      nlinarith [hMbound]
    have htM : (Mm / 2) * |t| ≤
        (Mm / 2) * (2 ^ (-25 : ℤ) * (D.velocityAmplitude m)⁻¹) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    have htM' : (Mm / 2) * (2 ^ (-25 : ℤ) *
        (D.velocityAmplitude m)⁻¹) ≤ 1 := by
      have hpow : (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 := by norm_num
      rw [hpow]
      have hfactor : (Mm / 2) * ((1 / 2 ^ 25) *
          (D.velocityAmplitude m)⁻¹) =
            (Mm * (D.velocityAmplitude m)⁻¹) / 2 ^ 26 := by ring
      rw [hfactor]
      have hbound : (2 : ℝ) ^ 19 / (2 : ℝ) ^ 26 ≤ 1 := by norm_num
      exact (div_le_div_of_nonneg_right hma (by positivity)).trans hbound
    have habs : |(s + t) - s| = |t| := by congr 1; ring
    rw [habs]
    exact htM.trans htM'
  have hdev := Infra.Flow.flow_fderiv_deviation_of_small_time hb hX
    hLnonneg hDb' s (s + t) x htimeSmall
  have hdev' :
      ‖constructionFlowJacobian D hseq m t s x -
        ContinuousLinearMap.id ℝ (Vec 2)‖ ≤ Mm * |t| := by
    have habs : |(s + t) - s| = |t| := by congr 1; ring
    rw [habs] at hdev
    have hdevBound : 2 * (Mm / 2) * |t| = Mm * |t| := by ring
    rw [hdevBound] at hdev
    have hid : (1 : Vec 2 →L[ℝ] Vec 2) =
        ContinuousLinearMap.id ℝ (Vec 2) := by
      ext y i
      simp
    simpa [Section2FlowIdentities.constructionFlowJacobian,
      Section2FlowIdentities.streamFlowJacobian, X,
      Section2FlowIdentities.constructionFlow, habs, hid] using hdev
  have hnorm : Mm * |t| ≤
      2 ^ 23 * |t| * D.velocityAmplitude m := by
    calc
      Mm * |t| ≤ (2 ^ 19 * D.velocityAmplitude m) * |t| :=
        mul_le_mul_of_nonneg_right hMbound (abs_nonneg t)
      _ ≤ 2 ^ 23 * |t| * D.velocityAmplitude m := by
        nlinarith [mul_nonneg (abs_nonneg t) ha.le]
  have hsmall : 2 ^ 23 * |t| * D.velocityAmplitude m ≤ 1 / 4 := by
    have ht' := mul_le_mul_of_nonneg_right ht ha.le
    have hpow : (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 := by norm_num
    rw [hpow] at ht'
    have hmul : |t| * D.velocityAmplitude m ≤ 1 / 2 ^ 25 := by
      calc
        |t| * D.velocityAmplitude m ≤
            (1 / 2 ^ 25 * (D.velocityAmplitude m)⁻¹) *
              D.velocityAmplitude m := by nlinarith [ht']
        _ = 1 / 2 ^ 25 := by field_simp [ha.ne']
    calc
      2 ^ 23 * |t| * D.velocityAmplitude m =
          2 ^ 23 * (|t| * D.velocityAmplitude m) := by ring
      _ ≤ 2 ^ 23 * (1 / 2 ^ 25) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = 1 / 4 := by norm_num
  exact ⟨hdev'.trans hnorm, hsmall⟩

theorem flowMatrixCofactor_add_identity_local (A : FaaDiBruno.FlowMatrix) :
    FaaDiBruno.flowMatrixCofactorTranspose
        (fun i j => (if i = j then (1 : ℝ) else 0) + A i j) =
      fun i j => (if i = j then (1 : ℝ) else 0) +
        FaaDiBruno.flowMatrixCofactorTranspose A i j := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [FaaDiBruno.flowMatrixCofactorTranspose]

private theorem composedFlowJacobian_sub_id_entry_eq_cofactor
    {α s q : ℝ} {Λ : ℕ} {ζ : ℝ → ℝ}
    (D : JetRecursionData α s q Λ ζ) {Φ : ℕ → ℝ → Vec 2 → ℝ}
    (hseq : AVRegularity.IsOCStreamSeq α q Λ ζ Φ)
    (m : ℕ) (s t : ℝ) {bShift : ℝ → Vec 2 → Vec 2}
    (hbShift : Infra.Flow.SmoothPeriodicField bShift)
    (hdiv : ∀ u x, Infra.Flow.spatialDivergence bShift u x = 0) :
    let X := Section2FlowIdentities.constructionFlow D hseq m
    let XShift := fun (u : ℝ) (x : Vec 2) (r : ℝ) => X (s + u) x (s + r)
    let disp := fun x : Vec 2 => XShift 0 x t - x
    IsFlow bShift XShift → ContDiff ℝ (⊤ : ℕ∞) disp →
    ∀ x i j, (Section2FlowIdentities.constructionComposedFlowJacobian D hseq m s t x -
      ContinuousLinearMap.id ℝ (Vec 2)) (basisVec j) i =
      FaaDiBruno.flowCofactorCLM (FaaDiBruno.spatialGradientMatrix disp x) i j := by
  intro X XShift disp hXShift hdispSmooth x i j
  have hφ := AVRegularity.Velocity.streamSeq_admissible D.hζ D.hΛ hseq m
  have hcof := FaaDiBruno.flow_spatialGradientMatrix_composed_inverse_eq_cofactor
    hbShift hXShift hdiv t x
  have hDidentity : FaaDiBruno.spatialGradientMatrix
      (fun y : Vec 2 => XShift 0 y t) x =
      fun k l => (if k = l then (1 : ℝ) else 0) +
        FaaDiBruno.spatialGradientMatrix disp x k l := by
    have hdecomp : (fun y : Vec 2 => XShift 0 y t) = disp + id := by
      funext y
      simp [disp]
    have hderiv := congrArg (fun f : Vec 2 → Vec 2 => fderiv ℝ f x) hdecomp
    rw [fderiv_add (hdispSmooth.differentiable (by simp) x)
      (differentiable_id x), fderiv_id] at hderiv
    ext k l
    have hentry := congrArg (fun L : Vec 2 →L[ℝ] Vec 2 =>
      L (FaaDiBruno.coordinateVector 2 l) k) hderiv
    have hbasis : (ContinuousLinearMap.id ℝ (Vec 2))
        (FaaDiBruno.coordinateVector 2 l) k = if k = l then (1 : ℝ) else 0 := by
      simp [FaaDiBruno.coordinateVector, Pi.single_apply]
    calc
      _ = (fderiv ℝ disp x) (FaaDiBruno.coordinateVector 2 l) k +
          (ContinuousLinearMap.id ℝ (Vec 2))
            (FaaDiBruno.coordinateVector 2 l) k := by
        exact hentry
      _ = (if k = l then (1 : ℝ) else 0) +
          (fderiv ℝ disp x) (FaaDiBruno.coordinateVector 2 l) k := by
        rw [hbasis]
        ring
      _ = (if k = l then (1 : ℝ) else 0) +
          FaaDiBruno.spatialGradientMatrix disp x k l := by
        rfl
  have hcof' := hcof
  rw [hDidentity, Section2FlowRegularityCore.flowMatrixCofactor_add_identity_local] at hcof'
  have hentry : (Section2FlowIdentities.constructionComposedFlowJacobian D hseq m s t x)
      (basisVec j) i =
      (if i = j then (1 : ℝ) else 0) +
        FaaDiBruno.flowMatrixCofactorTranspose
          (FaaDiBruno.spatialGradientMatrix disp x) i j := by
    have hcomposed : Section2FlowIdentities.constructionComposedFlowJacobian D hseq m s t x =
        fderiv ℝ (fun y : Vec 2 => XShift t y 0) (XShift 0 x t) := by
      have hinv : streamFlowInv (Φ m) hφ (s + t) x s = XShift 0 x t := by
        simp [Section2FlowIdentities.constructionFlow,
          Section2FlowIdentities.streamFlowInv,
          Section2FlowIdentities.streamFlow, XShift, X, AVenhance.flowInv]
      have hforward : (fun y : Vec 2 => streamFlow (Φ m) hφ (s + t) y s) =
          (fun y => XShift t y 0) := by
        funext y
        simp [Section2FlowIdentities.constructionFlow,
          Section2FlowIdentities.streamFlow, XShift, X, add_zero]
      change fderiv ℝ (fun y : Vec 2 => streamFlow (Φ m) hφ (s + t) y s)
          (streamFlowInv (Φ m) hφ (s + t) x s) = _
      rw [hinv, hforward]
    rw [hcomposed]
    have hmatrix := congrFun (congrFun hcof' i) j
    simpa [FaaDiBruno.spatialGradientMatrix, FaaDiBruno.coordinateVector,
      basisVec, Pi.single_apply, eq_comm] using hmatrix
  change (Section2FlowIdentities.constructionComposedFlowJacobian D hseq m s t x (basisVec j) i) -
      (ContinuousLinearMap.id ℝ (Vec 2) (basisVec j)) i = _
  rw [hentry]
  have hid : (ContinuousLinearMap.id ℝ (Vec 2)) (basisVec j) i =
      if i = j then (1 : ℝ) else 0 := by
    simp [Homogenization.basisVec, Pi.single_apply]
  rw [hid]
  simp [FaaDiBruno.flowCofactorCLM, FaaDiBruno.flowMatrixCofactorTranspose]

theorem section2_flow_jacobian_composed_from_current_induction
    {α s q : ℝ} {Λ : ℕ} {ζ : ℝ → ℝ}
    (D : JetRecursionData α s q Λ ζ) {Φ : ℕ → ℝ → Vec 2 → ℝ}
    (hseq : AVRegularity.IsOCStreamSeq α q Λ ζ Φ)
    (m n : ℕ) (hm : 1 ≤ m)
    (hcurrent : Section2StreamInductionHypothesis D Φ m)
    (s t : ℝ) (ht : |t| ≤ 2 ^ (-25 : ℤ) * (D.velocityAmplitude m)⁻¹) :
    Section2FlowRegularityCore.flowJacobianBarNorm n
      (2 ^ 10 * (D.epsilon m)⁻¹)
      (fun x => Section2FlowIdentities.constructionComposedFlowJacobian D hseq m s t x -
        ContinuousLinearMap.id ℝ (Vec 2)) ≤ ENNReal.ofReal 40 := by
  let b : ℝ → Vec 2 → Vec 2 := streamVel (Φ m)
  let X : ℝ → Vec 2 → ℝ → Vec 2 := Section2FlowIdentities.constructionFlow D hseq m
  let Rm : ℝ := D.radius m
  let Mm : ℝ := D.jetSize m
  let Cf : ℝ := Mm / Rm
  have hRm : 0 < Rm := Section2Scales.section2_radius_pos D m
  have hMm : 0 < Mm := Section2Scales.section2_amplitude_pos D m
  have he : 0 < D.epsilon m := D.epsilon_pos m
  have ha : 0 < D.velocityAmplitude m := by
    rw [D.velocityAmplitude_eq]
    exact Real.rpow_pos_of_pos he _
  have hCf : 0 < Cf := by dsimp [Cf]; positivity
  have hMbound : Mm ≤ 2 ^ 19 * D.velocityAmplitude m := by
    dsimp [Mm]
    exact AVRegularity.Velocity.Port.Scalars.full_amplitude_recurrence_bound D m
  have hma : Mm * (D.velocityAmplitude m)⁻¹ ≤ 2 ^ 19 := by
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (ha)).2
    dsimp [Mm] at hMbound
    nlinarith [hMbound]
  have hMtime : Mm * |t| ≤ 1 / 64 := by
    calc
      Mm * |t| ≤ Mm * (2 ^ (-25 : ℤ) * (D.velocityAmplitude m)⁻¹) :=
        mul_le_mul_of_nonneg_left ht hMm.le
      _ = 2 ^ (-25 : ℤ) * (Mm * (D.velocityAmplitude m)⁻¹) := by ring
      _ ≤ 2 ^ (-25 : ℤ) * 2 ^ 19 :=
        mul_le_mul_of_nonneg_left hma (by positivity)
      _ = 1 / 64 := by norm_num
  have hCfRm : Cf * Rm = Mm := by
    dsimp [Cf, Rm, Mm]
    exact div_mul_cancel₀ _ (ne_of_gt hRm)
  have hpaperTime : |t| ≤ 1 / (8 * Cf * Rm) := by
    apply (le_div_iff₀ (by positivity)).2
    calc
      |t| * (8 * Cf * Rm) = 8 * (Cf * Rm * |t|) := by ring
      _ = 8 * (Mm * |t|) := by rw [hCfRm]
      _ ≤ 8 * (1 / 64) := mul_le_mul_of_nonneg_left hMtime (by norm_num)
      _ ≤ 1 := by norm_num
  have hφ := AVRegularity.Velocity.streamSeq_admissible D.hζ D.hΛ hseq m
  have hb : Infra.Flow.SmoothPeriodicField b := by
    dsimp [b]
    exact AVenhance.Infra.Construction.smoothPeriodic_streamVel hφ
  have hX : IsFlow b X := by
    dsimp [X, b, Section2FlowIdentities.constructionFlow]
    exact AVenhance.flow_isFlow (streamVel (Φ m)) hφ.vel_continuous hφ.vel_lipschitz
  let bShift : ℝ → Vec 2 → Vec 2 := fun u x => b (s + u) x
  let XShift : ℝ → Vec 2 → ℝ → Vec 2 :=
    fun u x r => X (s + u) x (s + r)
  have hbShift : Infra.Flow.SmoothPeriodicField bShift := by
    refine ⟨?_, ?_⟩
    · have hmap : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec 2 => (s + p.1, p.2)) := by fun_prop
      change ContDiff ℝ (⊤ : ℕ∞)
        (Function.uncurry b ∘ fun p : ℝ × Vec 2 => (s + p.1, p.2))
      exact hb.smooth.comp hmap
    · intro k ell r x
      dsimp [bShift]
      simpa [add_assoc] using hb.periodic k ell (s + r) x
  have hXShift : IsFlow bShift XShift := by
    simpa [bShift, XShift] using Section2FlowIdentities.constructionFlow_shift_isFlow hX s
  have hXjoint := Section2FlowRegularityCore.constructionFlow_joint_smooth D hseq m
  have hXShiftSmooth : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × Vec 2) × ℝ => XShift p.1.1 p.1.2 p.2) := by
    have hmap : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : (ℝ × Vec 2) × ℝ =>
          (s + p.1.1, p.1.2, s + p.2)) := by fun_prop
    change ContDiff ℝ (⊤ : ℕ∞)
      ((fun p : ℝ × Vec 2 × ℝ =>
        Section2FlowIdentities.constructionFlow D hseq m p.1 p.2.1 p.2.2) ∘
        (fun p : (ℝ × Vec 2) × ℝ => (s + p.1.1, p.1.2, s + p.2)))
    exact hXjoint.comp hmap
  have hdiv : ∀ u x, Infra.Flow.spatialDivergence bShift u x = 0 := by
    intro u x
    have hshiftDeriv : Infra.Flow.jointSpatialFDeriv bShift u x =
        Infra.Flow.jointSpatialFDeriv b (s + u) x := by
      rw [Infra.Flow.jointSpatialFDeriv_eq_slice hbShift,
        Infra.Flow.jointSpatialFDeriv_eq_slice hb]
    simpa [Infra.Flow.spatialDivergence, hshiftDeriv] using
      Section2FlowIdentities.streamVel_spatialDivergence_eq_zero hφ (s + u) x
  have hBfield : ∀ u k, 1 ≤ k → k ≤ n + 1 →
      FaaDiBruno.snorm (bShift u) k Rm ≤ ENNReal.ofReal Cf := by
    intro u k hk hkn
    have hs := AppB2FieldBounds.section2_streamVel_snorm_bound D hseq hcurrent
      (n := k) hk (s + u)
    simpa [bShift, b, Rm, Mm, Cf] using hs
  have hY := FaaDiBruno.flow_inverse_displacement_isTransportSolution_of_jointSmooth
    hbShift hXShift hXShiftSmooth
  have hnegSmooth : ContDiff ℝ (⊤ : ℕ∞)
      (Function.uncurry (fun u x => -bShift u x)) := by
    convert contDiff_neg.comp hbShift.smooth using 1
    rfl
  have hGfield : ∀ u k, 1 ≤ k → k ≤ n + 1 →
      FaaDiBruno.snorm (fun x => -bShift u x) k Rm ≤ ENNReal.ofReal Cf := by
    intro u k hk hkn
    rw [Section2FlowRegularityCore.snorm_neg_eq_vec]
    exact hBfield u k hk hkn
  have hdisplacementGradient := FaaDiBruno.transportSolution_gradient_snorm_equalRadius
    (N := n + 1) (n := n) (by omega) hY hbShift.smooth hnegSmooth hXShift
    hCf hCf.le hRm hBfield hGfield hpaperTime
  let Rpaper : ℝ := Rm * (1 + 8 * |t| * Cf * Rm) ^ 2
  let Rtarget : ℝ := 2 ^ 10 * (D.epsilon m)⁻¹
  have hpaperPositive : 0 < Rpaper := by dsimp [Rpaper]; positivity
  have hfactor : 1 + 8 * |t| * Cf * Rm ≤ 9 / 8 := by
    rw [show 8 * |t| * Cf * Rm = 8 * (Mm * |t|) by rw [← hCfRm]; ring]
    nlinarith [hMtime]
  have hRtargetPositive : 0 < Rtarget := by dsimp [Rtarget]; positivity
  have hR131 : Rm ≤ 131 * (D.epsilon m)⁻¹ := by
    dsimp [Rm]
    exact AVRegularity.Velocity.Port.Scalars.radius_recurrence_bound D hm
  have hRpaperTarget : Rpaper ≤ Rtarget := by
    dsimp [Rpaper, Rtarget]
    calc
      Rm * (1 + 8 * |t| * Cf * Rm) ^ 2 ≤ Rm * (9 / 8) ^ 2 :=
        mul_le_mul_of_nonneg_left (by
          have hlow : 0 ≤ 1 + 8 * |t| * Cf * Rm := by positivity
          have hgap : 0 ≤ 9 / 8 - (1 + 8 * |t| * Cf * Rm) := sub_nonneg.mpr hfactor
          have hsum : 0 ≤ 9 / 8 + (1 + 8 * |t| * Cf * Rm) := by positivity
          nlinarith [mul_nonneg hgap hsum]) hRm.le
      _ ≤ 131 * (D.epsilon m)⁻¹ * (9 / 8) ^ 2 :=
        mul_le_mul_of_nonneg_right hR131 (sq_nonneg _)
      _ ≤ 2 ^ 10 * (D.epsilon m)⁻¹ := by
        have hinv : 0 ≤ (D.epsilon m)⁻¹ := inv_nonneg.mpr he.le
        nlinarith [hinv]
  let disp : Vec 2 → Vec 2 := fun x => XShift 0 x t - x
  have hdispSmooth : ContDiff ℝ (⊤ : ℕ∞) disp := by
    have hslice : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : Vec 2 => XShift 0 x t) := by
      have hshiftMap : ContDiff ℝ (⊤ : ℕ∞)
          (fun x : Vec 2 => (((0 : ℝ), x), t)) := by fun_prop
      exact hXShiftSmooth.comp hshiftMap
    simpa [disp] using hslice.sub contDiff_id
  have hD : ContDiff ℝ (⊤ : ℕ∞)
      (FaaDiBruno.spatialGradientMatrix disp) := by
    unfold FaaDiBruno.spatialGradientMatrix
    apply contDiff_pi.2
    intro i
    apply contDiff_pi.2
    intro j
    have hcolumn : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : Vec 2 => fderiv ℝ disp x (FaaDiBruno.coordinateVector 2 j)) :=
      hdispSmooth.fderiv_right (by simp) |>.clm_apply contDiff_const
    exact (contDiff_apply ℝ (fun _ => ℝ) i).comp hcolumn
  have hDfinite : ContDiff ℝ n (FaaDiBruno.spatialGradientMatrix disp) :=
    hD.of_le (by simp)
  have hpaper' : FaaDiBruno.snorm (FaaDiBruno.spatialGradientMatrix disp) n Rpaper ≤
      ENNReal.ofReal 8 := by
    have hratio : 8 * Cf / Cf = 8 := by field_simp [ne_of_gt hCf]
    rw [hratio] at hdisplacementGradient
    simpa [disp, XShift, Rpaper, X] using hdisplacementGradient
  have hDtarget : FaaDiBruno.snorm (FaaDiBruno.spatialGradientMatrix disp) n Rtarget ≤
      ENNReal.ofReal 8 :=
    FaaDiBruno.snorm_le_of_radius_le _ hpaperPositive hRtargetPositive hRpaperTarget
      (by norm_num) hpaper'
  have hcofactorBound : FaaDiBruno.snorm
      (fun x => FaaDiBruno.flowCofactorCLM
        (FaaDiBruno.spatialGradientMatrix disp x)) n Rtarget ≤ ENNReal.ofReal 8 := by
    exact Section2FlowRegularityCore.snorm_postCLM_le FaaDiBruno.flowCofactorCLM
      (FaaDiBruno.spatialGradientMatrix disp) hDfinite
      FaaDiBruno.flowCofactorCLM_norm_le |>.trans hDtarget
  have hmatrixEntry :=
    composedFlowJacobian_sub_id_entry_eq_cofactor D hseq m s t hbShift hdiv hXShift hdispSmooth
  have hbar := Section2FlowRegularityCore.flowMatrixBarNorm_le_snorm
    (fun x => FaaDiBruno.flowCofactorCLM
      (FaaDiBruno.spatialGradientMatrix disp x)) n Rtarget 8
    ((contDiff_const.clm_apply hD).of_le (by simp)) hcofactorBound
  unfold Section2FlowRegularityCore.flowJacobianBarNorm
  refine iSup_le fun i => iSup_le fun j => ?_
  have hfun : (fun x =>
      (Section2FlowIdentities.constructionComposedFlowJacobian D hseq m s t x -
        ContinuousLinearMap.id ℝ (Vec 2)) (basisVec j) i) =
      (fun x => FaaDiBruno.flowCofactorCLM
        (FaaDiBruno.spatialGradientMatrix disp x) i j) := by
    funext x
    exact hmatrixEntry x i j
  rw [hfun]
  let norms := fun i j : Fin 2 => AVenhance.barNorm n Rtarget
    (fun x => FaaDiBruno.flowCofactorCLM (FaaDiBruno.spatialGradientMatrix disp x) i j)
  change norms i j ≤ ENNReal.ofReal 40
  exact (le_iSup (norms i) j).trans ((le_iSup (fun k => ⨆ l, norms k l) i).trans
    (hbar.trans (ENNReal.ofReal_le_ofReal (by norm_num))))


theorem section2_flow_jacobian_from_current_induction
    {α s q : ℝ} {Λ : ℕ} {ζ : ℝ → ℝ}
    (D : JetRecursionData α s q Λ ζ) {Φ : ℕ → ℝ → Vec 2 → ℝ}
    (hseq : AVRegularity.IsOCStreamSeq α q Λ ζ Φ)
    (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hcurrent : Section2StreamInductionHypothesis D Φ m)
    (s t : ℝ) (ht : |t| ≤ 2 ^ (-25 : ℤ) * (D.velocityAmplitude m)⁻¹) :
    flowJacobianBarNorm n (2 ^ 14 * (D.epsilon m)⁻¹)
      (Section2FlowIdentities.constructionFlowJacobian D hseq m t s) ≤ ENNReal.ofReal 12 := by
  let b : ℝ → Vec 2 → Vec 2 := streamVel (Φ m)
  let X : ℝ → Vec 2 → ℝ → Vec 2 := Section2FlowIdentities.constructionFlow D hseq m
  let Rm : ℝ := D.radius m
  let Mm : ℝ := D.jetSize m
  let Cf : ℝ := Mm / Rm
  have hRm : 0 < Rm := by dsimp [Rm]; exact Section2Scales.section2_radius_pos D m
  have hMm : 0 < Mm := by dsimp [Mm]; exact Section2Scales.section2_amplitude_pos D m
  have he : 0 < D.epsilon m := D.epsilon_pos m
  have ha : 0 < D.velocityAmplitude m := by
    rw [D.velocityAmplitude_eq]
    exact Real.rpow_pos_of_pos he _
  have hCf : 0 < Cf := by dsimp [Cf]; positivity
  have hMbound : Mm ≤ 2 ^ 19 * D.velocityAmplitude m := by
    dsimp [Mm]
    exact AVRegularity.Velocity.Port.Scalars.full_amplitude_recurrence_bound D m
  have hma : Mm * (D.velocityAmplitude m)⁻¹ ≤ 2 ^ 19 := by
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ ha).2
    dsimp [Mm] at hMbound
    nlinarith [hMbound]
  have hMtime : Mm * |t| ≤ 1 / 64 := by
    calc
      Mm * |t| ≤ Mm * (2 ^ (-25 : ℤ) * (D.velocityAmplitude m)⁻¹) :=
        mul_le_mul_of_nonneg_left ht hMm.le
      _ = 2 ^ (-25 : ℤ) * (Mm * (D.velocityAmplitude m)⁻¹) := by ring
      _ ≤ 2 ^ (-25 : ℤ) * 2 ^ 19 :=
        mul_le_mul_of_nonneg_left hma (by positivity)
      _ = 1 / 64 := by norm_num
  have hCfRm : Cf * Rm = Mm := by
    dsimp [Cf, Rm, Mm]
    exact div_mul_cancel₀ _ (ne_of_gt hRm)
  have hpaperTime : |t| ≤ 1 / (8 * Cf * Rm) := by
    apply (le_div_iff₀ (by positivity)).2
    calc
      |t| * (8 * Cf * Rm) = 8 * (Cf * Rm * |t|) := by ring
      _ = 8 * (Mm * |t|) := by rw [hCfRm]
      _ ≤ 8 * (1 / 64) :=
        mul_le_mul_of_nonneg_left hMtime (by norm_num)
      _ ≤ 1 := by norm_num
  have hφ := AVRegularity.Velocity.streamSeq_admissible D.hζ D.hΛ hseq m
  have hb : Infra.Flow.SmoothPeriodicField b := by
    dsimp [b]
    exact AVenhance.Infra.Construction.smoothPeriodic_streamVel hφ
  have hX : IsFlow b X := by
    dsimp [X, b, Section2FlowIdentities.constructionFlow]
    exact flow_isFlow (streamVel (Φ m)) hφ.vel_continuous hφ.vel_lipschitz
  let bShift : ℝ → Vec 2 → Vec 2 := fun u x => b (s + u) x
  let XShift : ℝ → Vec 2 → ℝ → Vec 2 :=
    fun u x r => X (s + u) x (s + r)
  have hbShift : Infra.Flow.SmoothPeriodicField bShift := by
    refine ⟨?_, ?_⟩
    · have hmap : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec 2 => (s + p.1, p.2)) := by fun_prop
      change ContDiff ℝ (⊤ : ℕ∞)
        (Function.uncurry b ∘ fun p : ℝ × Vec 2 => (s + p.1, p.2))
      exact hb.smooth.comp hmap
    · intro k ell r x
      dsimp [bShift]
      simpa [add_assoc] using hb.periodic k ell (s + r) x
  have hXShift : IsFlow bShift XShift := by
    simpa [bShift, XShift] using Section2FlowIdentities.constructionFlow_shift_isFlow hX s
  have hXjoint := Section2FlowRegularityCore.constructionFlow_joint_smooth D hseq m
  have hXShiftSmooth : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × Vec 2) × ℝ => XShift p.1.1 p.1.2 p.2) := by
    have hmap : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : (ℝ × Vec 2) × ℝ =>
          (s + p.1.1, p.1.2, s + p.2)) := by fun_prop
    change ContDiff ℝ (⊤ : ℕ∞)
      ((fun p : ℝ × Vec 2 × ℝ =>
        Section2FlowIdentities.constructionFlow D hseq m p.1 p.2.1 p.2.2) ∘
        (fun p : (ℝ × Vec 2) × ℝ => (s + p.1.1, p.1.2, s + p.2)))
    exact hXjoint.comp hmap
  have hBfield : ∀ u k, 1 ≤ k → k ≤ n + 1 →
      FaaDiBruno.snorm (bShift u) k Rm ≤ ENNReal.ofReal Cf := by
    intro u k hk hkn
    have hs := AppB2FieldBounds.section2_streamVel_snorm_bound D hseq hcurrent
      (n := k) hk (s + u)
    simpa [bShift, b, Rm, Mm, Cf] using hs
  have hpaper := FaaDiBruno.flow_spatialGradient_snorm_paper
    (N := n + 1) (n := n) hn (by omega) hbShift hXShift hXShiftSmooth hCf hRm hBfield
    (t := t) hpaperTime
  let Rpaper : ℝ := 8 * 2 * Rm *
    (1 + (8 * 2 * Cf * Rm) * |t|)
  let Rtarget : ℝ := 2 ^ 14 * (D.epsilon m)⁻¹
  have hpaperRadiusPositive : 0 < Rpaper := by
    dsimp [Rpaper]
    positivity
  have hradFactor : 1 + (8 * 2 * Cf * Rm) * |t| ≤ 5 / 4 := by
    have heq : (8 : ℝ) * 2 * Cf * Rm * |t| = 16 * (Mm * |t|) := by
      calc
        (8 : ℝ) * 2 * Cf * Rm * |t| = 16 * (Cf * Rm * |t|) := by ring
        _ = 16 * (Mm * |t|) := by rw [hCfRm]
    rw [heq]
    nlinarith [hMtime]
  have hRpaper20 : Rpaper ≤ 20 * Rm := by
    dsimp [Rpaper]
    nlinarith [hRm, hradFactor]
  have hR131 : Rm ≤ 131 * (D.epsilon m)⁻¹ := by
    dsimp [Rm]
    exact AVRegularity.Velocity.Port.Scalars.radius_recurrence_bound D hm
  have hRtarget : 0 < Rtarget := by dsimp [Rtarget]; positivity
  have hRpaperTarget : Rpaper ≤ Rtarget := by
    dsimp [Rtarget]
    calc
      Rpaper ≤ 20 * Rm := hRpaper20
      _ ≤ 20 * (131 * (D.epsilon m)⁻¹) :=
        mul_le_mul_of_nonneg_left hR131 (by norm_num)
      _ = 2620 * (D.epsilon m)⁻¹ := by ring
      _ ≤ 2 ^ 14 * (D.epsilon m)⁻¹ :=
        mul_le_mul_of_nonneg_right (by norm_num)
          (inv_nonneg.mpr he.le)
  let f : Vec 2 → Vec 2 := fun y => X (s + t) y s
  have hfSmooth : ContDiff ℝ (⊤ : ℕ∞) f := by
    have hmap : ContDiff ℝ (⊤ : ℕ∞)
        (fun y : Vec 2 => (s + t, y, s)) := by fun_prop
    have h := hXjoint.comp hmap
    change ContDiff ℝ (⊤ : ℕ∞)
      ((fun p : ℝ × Vec 2 × ℝ =>
        Section2FlowIdentities.constructionFlow D hseq m p.1 p.2.1 p.2.2) ∘
        (fun y : Vec 2 => (s + t, y, s)))
    exact hXjoint.comp hmap
  have hFderiv : ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ f x) :=
    hfSmooth.fderiv_right (by simp)
  have hGrad : ContDiff ℝ (⊤ : ℕ∞)
      (FaaDiBruno.spatialGradientMatrix f) := by
    unfold FaaDiBruno.spatialGradientMatrix
    apply contDiff_pi.2
    intro i
    apply contDiff_pi.2
    intro j
    have hcolumn : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : Vec 2 => fderiv ℝ f x (FaaDiBruno.coordinateVector 2 j)) :=
      hFderiv.clm_apply contDiff_const
    exact (contDiff_apply ℝ (fun _ => ℝ) i).comp hcolumn
  have hpaper' : FaaDiBruno.snorm
      (FaaDiBruno.spatialGradientMatrix f) n Rpaper ≤ ENNReal.ofReal 12 := by
    simpa [f, XShift, X, Section2FlowIdentities.constructionFlow, Rpaper] using hpaper
  have hpaperTarget : FaaDiBruno.snorm
      (FaaDiBruno.spatialGradientMatrix f) n Rtarget ≤ ENNReal.ofReal 12 :=
    FaaDiBruno.snorm_le_of_radius_le _ hpaperRadiusPositive hRtarget hRpaperTarget
      (by norm_num) hpaper'
  have hbar := flowJacobianBarNorm_le_spatialGradient_snorm f n Rtarget 12
    (hGrad.of_le (by simp)) hpaperTarget
  have hfun : (fun x => Section2FlowIdentities.constructionFlowJacobian D hseq m t s x) =
      (fun x => fderiv ℝ f x) := by
    funext x
    rfl
  simpa only [hfun, Rtarget] using hbar

/-- The source flow-close display at level `m`, derived after the joint
Section 2 induction advances the previous level. -/
theorem section2_flow_close_from_previous
    {β s q : ℝ} {Λ : ℕ} {ζ : ℝ → ℝ}
    (D : JetRecursionData (β - 1) s q Λ ζ)
    {Φ : ℕ → ℝ → Vec 2 → ℝ}
    (hseq : AVRegularity.IsOCStreamSeq (β - 1) q Λ ζ Φ)
    (happB2 : RecursionIncrement.AppB2InverseFlowData D Φ hseq)
    (m : ℕ) (hm : 1 ≤ m)
    (hprev : Section2StreamInductionHypothesis D Φ (m - 1))
    (s t : ℝ)
    (ht : |t| ≤ 2 ^ (-25 : ℤ) * (D.velocityAmplitude m)⁻¹)
    (x : Vec 2) :
    ‖Section2FlowIdentities.constructionFlowJacobian D hseq m t s x -
      ContinuousLinearMap.id ℝ (Vec 2)‖ ≤ 2 ^ 23 * |t| * D.velocityAmplitude m ∧
      2 ^ 23 * |t| * D.velocityAmplitude m ≤ 1 / 4 := by
  exact section2_flow_close_from_current_induction D hseq m
    (section2_stream_induction_step
      (D := D) (hseq := hseq) happB2 m hm hprev) s t ht x

/-- The composed-flow Jacobian display at level `m`, derived from the
previous-level induction hypothesis. -/
theorem section2_flow_jacobian_composed_from_previous
    {β s q : ℝ} {Λ : ℕ} {ζ : ℝ → ℝ}
    (D : JetRecursionData (β - 1) s q Λ ζ)
    {Φ : ℕ → ℝ → Vec 2 → ℝ}
    (hseq : AVRegularity.IsOCStreamSeq (β - 1) q Λ ζ Φ)
    (happB2 : RecursionIncrement.AppB2InverseFlowData D Φ hseq)
    (m : ℕ) (hm : 1 ≤ m) (n : ℕ)
    (hprev : Section2StreamInductionHypothesis D Φ (m - 1))
    (s t : ℝ)
    (ht : |t| ≤ 2 ^ (-25 : ℤ) * (D.velocityAmplitude m)⁻¹) :
    flowJacobianBarNorm n (2 ^ 10 * (D.epsilon m)⁻¹)
      (fun x => Section2FlowIdentities.constructionComposedFlowJacobian D hseq m s t x -
        ContinuousLinearMap.id ℝ (Vec 2)) ≤ ENNReal.ofReal 40 := by
  exact section2_flow_jacobian_composed_from_current_induction D hseq m n hm
    (section2_stream_induction_step
      (D := D) (hseq := hseq) happB2 m hm hprev) s t ht

/-- The forward-flow Jacobian display at level `m`, derived from the
previous-level induction hypothesis. -/
theorem section2_flow_jacobian_from_previous
    {β s q : ℝ} {Λ : ℕ} {ζ : ℝ → ℝ}
    (D : JetRecursionData (β - 1) s q Λ ζ)
    {Φ : ℕ → ℝ → Vec 2 → ℝ}
    (hseq : AVRegularity.IsOCStreamSeq (β - 1) q Λ ζ Φ)
    (happB2 : RecursionIncrement.AppB2InverseFlowData D Φ hseq)
    (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (hn : 1 ≤ n)
    (hprev : Section2StreamInductionHypothesis D Φ (m - 1))
    (s t : ℝ)
    (ht : |t| ≤ 2 ^ (-25 : ℤ) * (D.velocityAmplitude m)⁻¹) :
    flowJacobianBarNorm n (2 ^ 14 * (D.epsilon m)⁻¹)
      (Section2FlowIdentities.constructionFlowJacobian D hseq m t s) ≤ ENNReal.ofReal 12 := by
  exact section2_flow_jacobian_from_current_induction D hseq m n hm hn
    (section2_stream_induction_step
      (D := D) (hseq := hseq) happB2 m hm hprev) s t ht


end AVRegularity.Velocity.Port.Section2FlowRegularityCore

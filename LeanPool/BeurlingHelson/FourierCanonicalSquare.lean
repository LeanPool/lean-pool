/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierCanonicalCore

/-! # Coherence of edge angles around a square -/

@[expose] public section
namespace FourierBank
noncomputable section
namespace FourierCanonicalEdge
open MeasureTheory FourierMeasureTransfer FourierMeasureGates FourierSmoothGate FourierSmoothEdges
    FourierHitCover
theorem canonicalSquare (F : ℝ × ℝ → ℂ)
    (hF : ContinuousOn F (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 2))
    (hn : ∀ rs ∈ Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 2, F rs ≠ 0) :
    edgeAngle (fun t=>F (t,0))+edgeAngle (fun t=>F (2,t))=
      edgeAngle (fun t=>F (0,t))+edgeAngle (fun t=>F (t,2)) := by
  let a : ℝ×ℝ→ℝ×ℝ:=fun rs=>(2*rs.1,2*rs.2)
  have ha : Continuous a:=(continuous_const.mul continuous_fst).prodMk
      (continuous_const.mul continuous_snd)
  have ham : Set.MapsTo a (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1)
      (Set.Icc (0:ℝ) 2 ×ˢ Set.Icc (0:ℝ) 2):=by
    intro rs hrs
    exact ⟨⟨by dsimp [a];linarith [hrs.1.1],by dsimp [a];linarith [hrs.1.2]⟩,
      ⟨by dsimp [a];linarith [hrs.2.1],by dsimp [a];linarith [hrs.2.2]⟩⟩
  obtain ⟨p,hp,hpe⟩:=continuous_argument_square (F ∘ a) (hF.comp ha.continuousOn ham)
    (fun rs hrs=>hn _ (ham hrs))
  have hI (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 2) : t/2∈Set.Icc (0:ℝ)
      1:=⟨by linarith [ht.1],by linarith [ht.2]⟩
  have h0 : (0:ℝ)∈Set.Icc (0:ℝ) 1:=by norm_num
  have h1 : (1:ℝ)∈Set.Icc (0:ℝ) 1:=by norm_num
  have hc : Continuous (fun t : ℝ=>t/2):=continuous_id.div_const _
  have hb : EdgeLift (fun t=>F (t,0)) (fun t=>p (t/2,0)) := by
    refine ⟨(hp.comp (hc.prodMk continuous_const)).continuousOn,?_⟩
    intro t ht
    have H:=hpe (t/2,0) ⟨hI t ht,h0⟩
    have he : a (t/2,0)=(t,0):=by dsimp [a]; congr 1 <;> ring
    simpa only [phaseExp,Function.comp_apply,he] using H
  have hr : EdgeLift (fun t=>F (2,t)) (fun t=>p (1,t/2)) := by
    refine ⟨(hp.comp (continuous_const.prodMk hc)).continuousOn,?_⟩
    intro t ht
    have H:=hpe (1,t/2) ⟨h1,hI t ht⟩
    have he : a (1,t/2)=(2,t):=by dsimp [a]; congr 1 <;> ring
    simpa only [phaseExp,Function.comp_apply,he] using H
  have hl : EdgeLift (fun t=>F (0,t)) (fun t=>p (0,t/2)) := by
    refine ⟨(hp.comp (continuous_const.prodMk hc)).continuousOn,?_⟩
    intro t ht
    have H:=hpe (0,t/2) ⟨h0,hI t ht⟩
    have he : a (0,t/2)=(0,t):=by dsimp [a]; congr 1 <;> ring
    simpa only [phaseExp,Function.comp_apply,he] using H
  have ht : EdgeLift (fun t=>F (t,2)) (fun t=>p (t/2,1)) := by
    refine ⟨(hp.comp (hc.prodMk continuous_const)).continuousOn,?_⟩
    intro t h
    have H:=hpe (t/2,1) ⟨hI t h,h1⟩
    have he : a (t/2,1)=(t,2):=by dsimp [a]; congr 1 <;> ring
    simpa only [phaseExp,Function.comp_apply,he] using H
  rw [edgeAngle_of_lift _ _ hb,edgeAngle_of_lift _ _ hr,edgeAngle_of_lift _ _ hl,edgeAngle_of_lift
      _ _ ht]
  norm_num

variable (ν : Measure ℝ) [IsFiniteMeasure ν]
theorem actualEdge_square_coherence (θ : ℝ → ℂ) (U w z : ℝ → ℝ) (δ x : ℝ)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hUm : Measurable U) (hwm : Measurable w) (hzm : Measurable z)
    (hU : unitBound U) (hw : unitBound w) (hz : unitBound z) (hd : 0 < δ)
    (hn : ∀ r ∈ Set.Icc (0 : ℝ) 2, ∀ s ∈ Set.Icc (0 : ℝ) 2,
      maskedFourier ν θ (fun y => (U y * smoothPath w δ r y * smoothPath z δ s y : ℝ)) x ≠ 0) :
    edgeAngle (edgeSignal ν θ U w δ x)+edgeAngle (edgeSignal ν θ (fun y=>U y*w y) z δ x)=
      edgeAngle (edgeSignal ν θ U z δ x)+edgeAngle (edgeSignal ν θ (fun y=>U y*z y) w δ x) := by
  let F : ℝ×ℝ→ℂ:= fun rs=>maskedFourier ν θ
    (fun y=>(U y*smoothPath w δ rs.1 y*smoothPath z δ rs.2 y:ℝ)) x
  have H:=canonicalSquare F
      (smoothFullSquare_continuous ν θ U w z δ x hθm hθ hUm hwm hzm hU hw hz hd)
    (fun rs hrs=>hn _ hrs.1 _ hrs.2)
  have e1 : (fun t=>F (t,0))=edgeSignal ν θ U w δ x:=by
      funext t
      simp [F,edgeSignal,smoothPath_zero]
  have e2 : (fun t=>F (2,t))=edgeSignal ν θ (fun y=>U y*w y) z δ x:=by
      funext t
      simp [F,edgeSignal,smoothPath_two]
  have e3 : (fun t=>F (0,t))=edgeSignal ν θ U z δ x:=by funext t;simp [F,edgeSignal,smoothPath_zero]
  have e4 : (fun t=>F (t,2))=edgeSignal ν θ (fun y=>U y*z y) w δ x:=by
    funext t
    simp only [F,edgeSignal,smoothPath_two]
    congr 1
    funext y
    congr 1
    ring
  rw [e1,e2,e3,e4] at H
  exact H

theorem actualEdge_angle_continuous {G : Set ℝ} (θ : ℝ → ℂ) (U w : ℝ → ℝ) (δ : ℝ)
    (hG : IsOpen G) (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1) (hUm : Measurable U)
        (hwm : Measurable w)
    (hU : unitBound U) (hw : unitBound w) (hd : 0 < δ)
    (hn : ∀ x ∈ G, ∀ t ∈ Set.Icc (0 : ℝ) 2, edgeSignal ν θ U w δ x t ≠ 0) :
    ContinuousOn (fun x=>edgeAngle (edgeSignal ν θ U w δ x)) G := by
  have hF : ContinuousOn (fun xt : ℝ×ℝ=>edgeSignal ν θ U w δ xt.1 xt.2)
      (G ×ˢ Set.Icc (0:ℝ) 2) := (actualEdge_jointContinuous ν θ U w δ hθm hθ hUm hwm hU hw hd).mono
      (Set.prod_mono (Set.subset_univ G) le_rfl)
  exact familyEdge_angle_continuous (fun xt : ℝ×ℝ=>edgeSignal ν θ U w δ xt.1 xt.2) hG hF hn

end FourierCanonicalEdge


end
end FourierBank

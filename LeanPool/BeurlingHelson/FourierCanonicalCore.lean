/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierSmoothEdges
public import LeanPool.BeurlingHelson.LogLift

/-! # Canonical edge angles from continuous phase lifts -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierCanonicalEdge
open Filter Topology MeasureTheory FourierMeasureTransfer FourierMeasureGates FourierSmoothGate
    FourierSmoothEdges
open FourierHitCover
open scoped BigOperators

variable (ν : Measure ℝ) [IsFiniteMeasure ν]

/-- The masked Fourier transform at `x` with weight `U` times the smoothing path of `w` at time `t`.
-/
def edgeSignal (θ : ℝ → ℂ) (U w : ℝ → ℝ) (δ x t : ℝ) : ℂ :=
    maskedFourier ν θ (fun y=>(U y*smoothPath w δ t y:ℝ)) x

theorem actualEdge_jointContinuous (θ : ℝ → ℂ) (U w : ℝ → ℝ) (δ : ℝ)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1) (hUm : Measurable U) (hwm : Measurable w)
    (hU : unitBound U) (hw : unitBound w) (hd : 0 < δ) :
    ContinuousOn (fun xt : ℝ×ℝ => edgeSignal ν θ U w δ xt.1 xt.2)
      (Set.univ ×ˢ Set.Icc (0:ℝ) 2) := by
  unfold edgeSignal maskedFourier
  apply continuousOn_of_dominated (bound:=fun _ => (1:ℝ))
  · intro xt hxt
    exact ((hθm.mul (χ_measurable xt.1)).mul (Complex.measurable_ofReal.comp
      (hUm.mul (smoothPath_measurable w δ xt.2 hwm hw hd hxt.2.1)))).aestronglyMeasurable
  · intro xt hxt
    have hb := unitBound_mul _ _ hU (smoothPath_bounds w δ xt.2 hw hd hxt.2.1 hxt.2.2)
    exact Filter.Eventually.of_forall (fun y=>by
      change ‖θ y*χ xt.1 y*((U y*smoothPath w δ xt.2 y:ℝ):ℂ)‖≤1
      rw [norm_mul,norm_mul,χ_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
      simpa using mul_le_mul (hθ y) (unitBound_abs _ hb y) (abs_nonneg _) (by norm_num : (0:ℝ)≤1))
  · exact integrable_const _
  · exact Filter.Eventually.of_forall (fun y=>
      ((continuous_const.mul ((χ_time_continuous y).comp continuous_fst)).mul
        (Complex.continuous_ofReal.comp (continuous_const.mul
          ((smoothPath_continuous_time w δ hw hd y).comp continuous_snd)))).continuousOn)

/-- The function `p` is a continuous phase lift on `[0,2]` of the normalization `F t / ‖F t‖`. -/
def EdgeLift (F : ℝ → ℂ) (p : ℝ → ℝ) : Prop :=
    ContinuousOn p (Set.Icc (0:ℝ) 2) ∧ ∀ t∈Set.Icc (0:ℝ) 2,phaseExp (p t)=F t/(‖F t‖:ℂ)

theorem edgeLift_exists (F : ℝ → ℂ)
    (hF : ContinuousOn F (Set.Icc (0 : ℝ) 2)) (hn : ∀ t ∈ Set.Icc (0 : ℝ) 2, F t ≠ 0) :
    ∃ p,EdgeLift F p := by
  let c : ℝ→ℝ:=fun t=>max 0 (min 2 t)
  have hc : Continuous c:=continuous_const.max (continuous_const.min continuous_id)
  have hmem (t : ℝ) : c t∈Set.Icc (0:ℝ) 2:=⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  obtain ⟨p,hp,hpe⟩:=continuous_argument_real (F ∘ c) (hF.comp_continuous hc hmem)
      (fun x=>hn _ (hmem x))
  refine ⟨p,hp.continuousOn,?_⟩
  intro t ht
  have ht' : c t=t:=by dsimp [c]; rw [min_eq_right ht.2,max_eq_right ht.1]
  simpa only [phaseExp,Function.comp_apply,ht'] using hpe t

theorem edgeLift_unique (F : ℝ → ℂ) (p q : ℝ → ℝ) (hp : EdgeLift F p) (hq : EdgeLift F q) :
    p 2-p 0=q 2-q 0 := by
  let a : ℝ→ℝ:=fun t=>2*t
  have ha : Continuous a:=continuous_const.mul continuous_id
  have ham : Set.MapsTo a (Set.Icc (0:ℝ) 1) (Set.Icc (0:ℝ) 2):=by
    intro t ht
    dsimp [a]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have H := edge_lift_increment_unique (p ∘ a) (q ∘ a) (hp.1.comp ha.continuousOn ham)
    (hq.1.comp ha.continuousOn ham) (fun t ht=>(hp.2 _ (ham ht)).trans (hq.2 _ (ham ht)).symm)
  simpa [a] using H

/-- The change `p 0 - p 2` of a chosen phase lift `p` of `F`, or zero if no lift exists. -/
def edgeAngle (F : ℝ → ℂ) : ℝ := by
  classical
  exact if h : ∃ p,EdgeLift F p then Classical.choose h 0-Classical.choose h 2 else 0

theorem edgeAngle_of_lift (F : ℝ → ℂ) (p : ℝ → ℝ) (hp : EdgeLift F p) :
    edgeAngle F=p 0-p 2 := by
  have h : ∃ p,EdgeLift F p:=⟨p,hp⟩
  unfold edgeAngle
  rw [dite_eq_left h]
  have H := edgeLift_unique F (Classical.choose h) p (Classical.choose_spec h) hp
  linarith

theorem actualEdge_angle_bound (θ : ℝ → ℂ) (U w : ℝ → ℝ) (δ M x : ℝ)
    (hν : ν.real Set.univ ≤ M) (hM : 0 ≤ M) (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hUm : Measurable U) (hwm : Measurable w) (hU : unitBound U) (hw : unitBound w) (hd : 0 < δ)
    (hn : ∀ t ∈ Set.Icc (0 : ℝ) 2, 1 / 2 ≤ ‖edgeSignal ν θ U w δ x t‖) :
    |edgeAngle (edgeSignal ν θ U w δ x)|≤4*Real.pi*M*(1-Real.log (smoothEps δ)) := by
  have hF := (actualEdge_jointContinuous ν θ U w δ hθm hθ hUm hwm hU hw hd).comp
    (continuous_const.prodMk continuous_id).continuousOn
    (show Set.MapsTo (fun t : ℝ=>(x,t)) (Set.Icc (0:ℝ) 2) (Set.univ ×ˢ Set.Icc (0:ℝ) 2) from
      fun _ ht=>⟨Set.mem_univ _,ht⟩)
  obtain ⟨p,hp⟩:=edgeLift_exists (edgeSignal ν θ U w δ x) hF
    (fun t ht=>norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hn t ht)))
  rw [edgeAngle_of_lift _ p hp,abs_sub_comm]
  exact actual_smooth_edge_phase_length ν θ x U w δ M p hν hM hθm hθ hUm hwm hU hw hd hp.1 hn hp.2

theorem familyEdge_angle_continuous {G : Set ℝ} (F : ℝ × ℝ → ℂ)
    (hG : IsOpen G) (hF : ContinuousOn F (G ×ˢ Set.Icc (0 : ℝ) 2))
    (hn : ∀ x ∈ G, ∀ t ∈ Set.Icc (0 : ℝ) 2, F (x, t) ≠ 0) :
    ContinuousOn (fun x=>edgeAngle (fun t=>F (x,t))) G := by
  intro x hx
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hG x hx
  let a := x-ε/2
  let b := x+ε/2
  have hab : a≤b:=by dsimp [a,b];linarith
  let c : ℝ×ℝ→ℝ×ℝ := fun z=>(max a (min b z.1),max 0 (min 2 z.2))
  have hc : Continuous c := (continuous_const.max (continuous_const.min continuous_fst)).prodMk
    (continuous_const.max (continuous_const.min continuous_snd))
  have hcG (z : ℝ×ℝ) : (c z).1∈G := by
    apply hball
    rw [Metric.mem_ball,Real.dist_eq]
    apply abs_lt.mpr
    dsimp [c,a,b]
    constructor
    · have hh := le_max_left (x-ε/2) (min (x+ε/2) z.1)
      linarith
    · have hh := max_le (show x-ε/2≤x+ε/2 by linarith) (min_le_left (x+ε/2) z.1)
      linarith
  have hcI (z : ℝ×ℝ) : (c z).2∈Set.Icc (0:ℝ) 2 :=
    ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  have hcomp : Continuous (F ∘ c) := hF.comp_continuous hc (fun z=>⟨hcG z,hcI z⟩)
  obtain ⟨p,hp,hpe⟩:=continuous_argument_exists (F ∘ c) hcomp
    (fun z=>hn (c z).1 (hcG z) (c z).2 (hcI z))
  have hlocal (y : ℝ) (hy : y∈Set.Ioo a b) :
      edgeAngle (fun t=>F (y,t))=p (y,0)-p (y,2) := by
    apply edgeAngle_of_lift _ (fun t=>p (y,t))
    refine ⟨(hp.comp (continuous_const.prodMk continuous_id)).continuousOn,?_⟩
    intro t ht
    have heq : c (y,t)=(y,t) := Prod.ext
      (by dsimp [c]; rw [min_eq_right hy.2.le,max_eq_right hy.1.le])
      (by dsimp [c]; rw [min_eq_right ht.2,max_eq_right ht.1])
    simpa only [phaseExp,Function.comp_apply,heq] using hpe (y,t)
  have hxI : x∈Set.Ioo a b:=by dsimp [a,b];constructor <;> linarith
  have hevent : ∀ᶠ y in 𝓝 x,(fun x=>edgeAngle (fun t=>F (x,t))) y=
      (fun y=>p (y,0)-p (y,2)) y := by
    filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with y hy
    exact hlocal y hy
  have hcont : Continuous (fun y=>p (y,0)-p (y,2)) :=
    (hp.comp (continuous_id.prodMk continuous_const)).sub
        (hp.comp (continuous_id.prodMk continuous_const))
  exact (hcont.continuousAt.congr_of_eventuallyEq hevent).continuousWithinAt

theorem edgeAngle_congruent (F : ℝ → ℂ) (a b : ℝ)
    (hF : ContinuousOn F (Set.Icc (0 : ℝ) 2)) (hn : ∀ t ∈ Set.Icc (0 : ℝ) 2, F t ≠ 0)
    (ha : phaseExp a = F 0 / (‖F 0‖ : ℂ)) (hb : phaseExp b = F 2 / (‖F 2‖ : ℂ)) :
    ∃ n : ℤ,edgeAngle F-(a-b)=2*Real.pi*(n:ℝ) := by
  obtain ⟨p,hp⟩:=edgeLift_exists F hF hn
  obtain ⟨j,hj⟩:=equal_phase_integer (p 0) a ((hp.2 0 (by norm_num)).trans ha.symm)
  obtain ⟨k,hk⟩:=equal_phase_integer (p 2) b ((hp.2 2 (by norm_num)).trans hb.symm)
  refine ⟨j-k,?_⟩
  rw [edgeAngle_of_lift _ p hp,Int.cast_sub]
  linarith

theorem actualEdge_angle_congruent (θ : ℝ → ℂ) (U w : ℝ → ℝ) (δ x a b : ℝ)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hUm : Measurable U) (hwm : Measurable w) (hU : unitBound U) (hw : unitBound w) (hd : 0 < δ)
    (hn : ∀ t ∈ Set.Icc (0 : ℝ) 2, edgeSignal ν θ U w δ x t ≠ 0)
    (ha : phaseExp a = maskedFourier ν θ (fun y => (U y : ℂ)) x /
        (‖maskedFourier ν θ (fun y => (U y : ℂ)) x‖ : ℂ))
    (hb : phaseExp b = maskedFourier ν θ (fun y => (U y * w y : ℝ)) x /
        (‖maskedFourier ν θ (fun y => (U y * w y : ℝ)) x‖ : ℂ)) :
    ∃ n : ℤ,edgeAngle (edgeSignal ν θ U w δ x)-(a-b)=2*Real.pi*(n:ℝ) := by
  have hF := (actualEdge_jointContinuous ν θ U w δ hθm hθ hUm hwm hU hw hd).comp
    (continuous_const.prodMk continuous_id).continuousOn
    (show Set.MapsTo (fun t : ℝ=>(x,t)) (Set.Icc (0:ℝ) 2) (Set.univ ×ˢ Set.Icc (0:ℝ) 2) from
      fun _ ht=>⟨Set.mem_univ _,ht⟩)
  apply edgeAngle_congruent (edgeSignal ν θ U w δ x) a b hF hn
  · simpa only [edgeSignal,smoothPath_zero,mul_one] using ha
  · simpa only [edgeSignal,smoothPath_two] using hb

end FourierCanonicalEdge


end
end FourierBank

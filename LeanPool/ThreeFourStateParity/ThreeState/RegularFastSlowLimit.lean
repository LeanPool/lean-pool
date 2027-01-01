/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.RegularFastSlowErrors

public import Mathlib.Topology.Instances.Matrix

/-! # Regular C.5 pointwise observation from the block ODE -/

@[expose] public section

noncomputable section
open Matrix Set Filter Finset
open scoped Matrix.Norms.Operator Topology BigOperators

namespace C153.RegularFastSlow
open C153.RegularTwoState C153.ThreeStateC1 C153.FiniteSampleCH

private theorem metric_continuous : Continuous (fun x : Vec × Vec => metric x.1 x.2) :=
  continuous_const.add (continuous_fst.matrix_vecMulVec continuous_snd)

private theorem observation_continuous : Continuous observation := by
  apply continuous_pi
  intro i
  exact continuous_const.add (continuous_apply i)

private theorem tendsto_from_continuous_pair {A B F : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace F]
    {f : A × B → F} (hf : Continuous f) {a : ℕ → A} {b : ℕ → B} {a₀ : A} {b₀ : B}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
    Tendsto (fun n => f (a n,b n)) atTop (𝓝 (f (a₀,b₀))) :=
  (hf.tendsto _).comp (ha.prodMk_nhds hb)

private theorem dot_limit {u v : ℕ → Vec} {u₀ v₀ : Vec}
    (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun j => u j ⬝ᵥ v j) atTop (𝓝 (u₀ ⬝ᵥ v₀)) :=
  tendsto_from_continuous_pair (f := fun x : Vec × Vec => x.1 ⬝ᵥ x.2)
    (continuous_fst.dotProduct continuous_snd) hu hv

private theorem matvec_limit {M : ℕ → Mat} {v : ℕ → Vec} {M₀ : Mat} {v₀ : Vec}
    (hM : Tendsto M atTop (𝓝 M₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun j => M j *ᵥ v j) atTop (𝓝 (M₀ *ᵥ v₀)) :=
  tendsto_from_continuous_pair (f := fun x : Mat × Vec => x.1 *ᵥ x.2)
    (continuous_fst.matrix_mulVec continuous_snd) hM hv

private theorem invMat_continuousAt (A : Mat) (ha : A.det ≠ 0) :
    ContinuousAt (fun B : Mat => B⁻¹) A := by
  apply continuousAt_matrix_inv
  simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ ha

private theorem bound_of_limit {f : ℕ → ℝ} {l : ℝ}
    (h : Tendsto f atTop (𝓝 l)) :
    ∀ᶠ j in atTop, f j ≤ ‖l‖+1 := by
  have hl : l < ‖l‖+1 := by rw [Real.norm_eq_abs]; linarith [le_abs_self l]
  exact ((tendsto_order.1 h).2 _ hl).mono fun _ hj => hj.le

private theorem norm_bound_of_limit {A : Type*} [SeminormedAddGroup A]
    {f : ℕ → A} {l : A} (h : Tendsto f atTop (𝓝 l)) :
    ∀ᶠ j in atTop, ‖f j‖ ≤ ‖l‖+1 := by
  simpa only [Real.norm_of_nonneg (norm_nonneg l)] using bound_of_limit h.norm

theorem normalized_trace_implies_divergent_trace (tr d₁ : ℕ → ℝ) (l : ℝ)
    (hscale : Tendsto d₁ atTop atTop) (hl : l < 0)
    (htr : Tendsto (fun k => tr k / d₁ k) atTop (𝓝 l)) :
    Tendsto (fun k => -tr k) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  have hhalf : l < l/2 := by linarith
  have hneg : 0 < -(l/2) := by linarith
  filter_upwards [(tendsto_order.1 htr).2 _ hhalf, tendsto_atTop.1 hscale (M/(-(l/2))),
    tendsto_atTop.1 hscale 1] with k hr hM hone
  have hp : 0 < d₁ k := (show (0 : ℝ) < 1 by norm_num).trans_le hone
  have h₁ := (lt_div_iff₀ hneg).not.mp
    (show ¬ d₁ k < M/(-(l/2)) from not_lt.mpr hM)
  have h₂ := (div_lt_iff₀ hp).mp hr
  linarith

/-- C.5 at a fixed chart point. The printed limiting entrance, observation and
slow generator are computed from the same divided physical blocks; decay is
derived from the original negative trace, not supplied as a hypothesis. -/
theorem normalized_observed_C5_tendsto
    (D : ℕ → ℂ) (C : ℕ → Mat) (U V : ℕ → Vec) (π₁ : ℕ → ℂ) (πS : ℕ → Vec)
    (C₀ : Mat) (U₀ V₀ : Vec) (p₁ : ℂ) (pS : Vec) (t : ℝ) (ht : 0 < t)
    (hC : Tendsto C atTop (𝓝 C₀)) (hU : Tendsto U atTop (𝓝 U₀))
    (hV : Tendsto V atTop (𝓝 V₀)) (hπ₁ : Tendsto π₁ atTop (𝓝 p₁))
    (hπS : Tendsto πS atTop (𝓝 pS)) (hT : (metric U₀ V₀).det ≠ 0)
    (htrace : Tendsto (fun k => -(regularGenerator (D k) (C k) (U k) (V k)).trace.re) atTop atTop) :
    Tendsto (fun k => ∑ i : Phase,
      flow (regularGenerator (D k) (C k) (U k) (V k)) (blockVector (π₁ k) (πS k)) t i)
      atTop (𝓝 (observation V₀ ⬝ᵥ (NormedSpace.exp (t • reduced C₀ U₀ V₀) *ᵥ
        ((metric U₀ V₀)⁻¹ *ᵥ (pS + p₁ • U₀))))) := by
  let A := fun k => metric (U k) (V k)
  let G := fun k => reduced (C k) (U k) (V k)
  let K := fun k => shear (U k) (V k)
  let a := fun k => pivot (U k) (V k)
  let r := fun k x => R (D k) (C k) (U k) (V k) (blockVector (π₁ k) (πS k)) x
  let s := fun k x => S (D k) (C k) (U k) (V k) (blockVector (π₁ k) (πS k)) x
  let w := (metric U₀ V₀)⁻¹ *ᵥ (pS + p₁ • U₀)
  let G₀ := reduced C₀ U₀ V₀
  have ha0 : pivot U₀ V₀ ≠ 0 := by rwa [← metric_det]
  have hlA : Tendsto A atTop (𝓝 (metric U₀ V₀)) :=
    tendsto_from_continuous_pair metric_continuous hU hV
  have hlInv : Tendsto (fun n => (A n)⁻¹) atTop (𝓝 ((metric U₀ V₀)⁻¹)) :=
    (invMat_continuousAt _ hT).tendsto.comp hlA
  have hlG : Tendsto G atTop (𝓝 G₀) := hlInv.mul hC
  have hla : Tendsto a atTop (𝓝 (pivot U₀ V₀)) := by
    unfold a pivot
    exact tendsto_const_nhds.add (dot_limit hV hU)
  have hα : ∀ᶠ n in atTop, a n ≠ 0 := hla.eventually_ne ha0
  have hlK : Tendsto K atTop (𝓝 (shear U₀ V₀)) := by
    apply tendsto_pi_nhds.2
    intro i
    exact ((continuous_apply i).tendsto _ |>.comp hU).div hla ha0
  have hlR : Tendsto (fun k => r k 0) atTop (𝓝 (fast V₀ p₁ pS)) := by
    have he (k : ℕ) : r k 0 = fast (V k) (π₁ k) (πS k) := by
      unfold r R transformedFlow
      rw [flow_zero]
      rfl
    simpa only [he, fast] using hπ₁.sub (dot_limit hV hπS)
  have hlS : Tendsto (fun k => s k 0) atTop (𝓝 w) := by
    apply (matvec_limit hlInv (hπS.add (hπ₁.smul hU))).congr'
    filter_upwards [hα] with k hk
    exact (transformed_initial_slow (D k) (C k) (U k) (V k) hk (π₁ k) (πS k)).symm
  have hlB : Tendsto (fun k => fastCouplingBound (C k) (V k)) atTop
      (𝓝 (fastCouplingBound C₀ V₀)) := by
    have hc : Continuous (fun v : Vec => ∑ i : Fin 2, ‖v i‖) :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).norm
    exact ((hc.tendsto _).comp hV).mul hC.norm
  have hlH : Tendsto (fun k => slowCouplingBound (C k) (U k) (V k)) atTop
      (𝓝 (slowCouplingBound C₀ U₀ V₀)) := (matvec_limit hlG hlK).norm
  have hlTr : Tendsto (fun k => (C k).trace - V k ⬝ᵥ (C k *ᵥ K k)) atTop
      (𝓝 (C₀.trace - V₀ ⬝ᵥ (C₀ *ᵥ shear U₀ V₀))) := by
    have hc : Continuous (fun A : Mat => A.trace) :=
      continuous_finsetSum _ fun i _ => continuous_apply_apply i i
    exact ((hc.tendsto _).comp hC).sub (dot_limit hV (matvec_limit hC hlK))
  have hd : Tendsto (fun k => (fastCoeff (D k) (C k) (U k) (V k)).re) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    let J := ‖C₀.trace - V₀ ⬝ᵥ (C₀ *ᵥ shear U₀ V₀)‖+1
    filter_upwards [norm_bound_of_limit hlTr, tendsto_atTop.1 htrace (b+J)] with k hk htr
    have he := fast_real_part_from_trace (D k) (C k) (U k) (V k) (b+J) J (by linarith) hk
    linarith
  let M := ‖G₀‖+1
  let B := ‖fastCouplingBound C₀ V₀‖+1
  let H := ‖slowCouplingBound C₀ U₀ V₀‖+1
  let R₀ := ‖fast V₀ p₁ pS‖+1
  let S₀ := ‖w‖+1
  have hdata : ∀ᶠ k in atTop, a k ≠ 0 ∧ ‖G k‖ ≤ M ∧
      fastCouplingBound (C k) (V k) ≤ B ∧ slowCouplingBound (C k) (U k) (V k) ≤ H ∧
      ‖r k 0‖ ≤ R₀ ∧ ‖s k 0‖ ≤ S₀ := by
    filter_upwards [hα, norm_bound_of_limit hlG, bound_of_limit hlB, bound_of_limit hlH,
      norm_bound_of_limit hlR, norm_bound_of_limit hlS] with k h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  obtain ⟨hr, hs⟩ := literal_fast_and_slow_errors_tendsto_zero D C U V
    (fun k => blockVector (π₁ k) (πS k)) t M B H R₀ S₀ ht
    (by dsimp [B]; positivity) (by dsimp [H]; positivity)
    (by dsimp [R₀]; positivity) (by dsimp [S₀]; positivity) hd hdata
  have hExp : Tendsto (fun k => NormedSpace.exp (t • G k)) atTop (𝓝 (NormedSpace.exp (t • G₀))) :=
    (NormedSpace.exp_continuous.tendsto _).comp ((tendsto_const_nhds (x := t)).smul hlG)
  have hs' : Tendsto (fun k => s k t) atTop (𝓝 (NormedSpace.exp (t • G₀) *ᵥ w)) := by
    have hsum := hs.add (matvec_limit hExp hlS)
    simpa only [r, s, G, zero_add, sub_add_cancel] using hsum
  have hobs : Tendsto (fun k => observation (V k)) atTop (𝓝 (observation V₀)) :=
    (observation_continuous.tendsto _).comp hV
  have htail : Tendsto (fun k => (1 - observation (V k) ⬝ᵥ K k)*r k t) atTop (𝓝 0) := by
    simpa only [mul_zero, r] using
      ((tendsto_const_nhds (x := (1 : ℂ))).sub (dot_limit hobs hlK)).mul hr
  have htotal := (dot_limit hobs hs').add htail
  rw [add_zero] at htotal
  exact htotal.congr (fun k => (transformed_flow_observation (D k) (C k) (U k) (V k)
    (blockVector (π₁ k) (πS k)) t).symm)

end C153.RegularFastSlow

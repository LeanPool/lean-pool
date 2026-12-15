/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
public import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Translate
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.LayerLaw
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Continuation
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Fields
import Mathlib.Tactic.Ring

/-! The option arrays are ordinary arrival and continuation arrays in the translated fields. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP

theorem repair_optionMin_eq_shifted_arrays (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (hL : 1 ≤ L)
    (pr : LayerProblem) (J : Cls) (ω aux : Config 1) (i : ℕ) (κ : OptionKind) (y w : ℤ) :
    let a := boolShift d κ.dispCut
    let s := a + boolShift d κ.dispNext
    let Ω := repairOptionField L t d i κ ω aux
    optionMin μ t L d pr J ω aux i κ y w =
      arrival μ t L pr J Ω i y + layerKernel μ t L i Ω y (w + a) +
        continuation μ t L pr Ω (i + 1) (w + a) +
        ((((pr.q - deriv (slopeCost μ) t) * s : ℝ)) : EReal) := by
  dsimp only
  let a := boolShift d κ.dispCut
  let s := a + boolShift d κ.dispNext
  let Ω := repairOptionField L t d i κ ω aux
  let Φ := κ.field L t d i ω aux
  have ha := tel_arrival_congr μ t L pr (ω := Ω) i
    (fun e _ _ he => repair_optionField_pre L t d i κ ω aux e he) J y
  have hk : layerKernel μ t L i Φ (y - a) w = layerKernel μ t L i Ω y (w + a) := by
    have ht := layeredTime_translate hL i (i + 1) 0 (-a) y (w + a) Φ
    simp only [add_zero, zero_mul, ← sub_eq_add_neg, add_sub_cancel_right] at ht
    have hh : layerKernel μ t L i Φ (y - a) w =
        layerKernel μ t L i (translate (vtx 0 (-a)) Φ) y (w + a) := by
      unfold layerKernel
      rw [ht]
      rw [show w - (y - a) = w + a - y by omega]
    exact hh.trans (tel_layerKernel_congr μ t L i
      (fun e he => (repair_optionField_mid L t d i κ ω aux e he.2).symm) y (w + a))
  have hs : w - boolShift d κ.dispNext = (w + a) + (-s) := by dsimp [s]; omega
  have hcont := tel_continuation_suffixField μ t hL pr ω (i + 1) (-s) (w + a)
  have heq : continuation μ t L pr (telSuffixField L (i + 1) (-s) ω) (i + 1) (w + a) =
      continuation μ t L pr Ω (i + 1) (w + a) := by
    apply tel_continuation_congr
    intro e _ he _
    rw [telSuffixField, ite_eq_left he]
    exact (repair_optionField_post L t d i κ ω aux e (by omega)).symm
  rw [← hs, heq] at hcont
  unfold optionMin
  change arrival μ t L pr J ω i y + layerKernel μ t L i Φ (y - a) w +
    continuation μ t L pr ω (i + 1) (w - boolShift d κ.dispNext) = _
  rw [← ha, hk, hcont, ← add_assoc]
  simp only [Int.cast_neg, mul_neg, neg_neg]
  rfl

/-- Minimize the shifted arrays using the ordinary cut identity in the translated field. -/
theorem repair_iInf_optionMin_eq_levelMin (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (hL : 1 ≤ L)
    (pr : LayerProblem) (J : Cls) (ω aux : Config 1) (i : ℕ) (hi : i < pr.m)
    (κ : OptionKind)
    (hcut : let Ω := repairOptionField L t d i κ ω aux
      levelMin μ t L pr J Ω = ⨅ y : ℤ, arrival μ t L pr J Ω i y + continuation μ t L pr Ω i y)
    (hcont : ∀ y : ℤ, continuation μ t L pr (repairOptionField L t d i κ ω aux) i y ≠ ⊥) :
    (⨅ (y : ℤ) (w : ℤ), optionMin μ t L d pr J ω aux i κ y w) =
      levelMin μ t L pr J (repairOptionField L t d i κ ω aux) +
        ((((pr.q - deriv (slopeCost μ) t) *
          (boolShift d κ.dispCut + boolShift d κ.dispNext : ℤ) : ℝ)) : EReal) := by
  let a := boolShift d κ.dispCut
  let Ω := repairOptionField L t d i κ ω aux
  let e := (pr.q - deriv (slopeCost μ) t) *
    ((boolShift d κ.dispCut + boolShift d κ.dispNext : ℤ) : ℝ)
  simp_rw [repair_optionMin_eq_shifted_arrays μ t L d hL pr J ω aux i κ]
  change (⨅ (y : ℤ) (w : ℤ), arrival μ t L pr J Ω i y + layerKernel μ t L i Ω y (w + a) +
    continuation μ t L pr Ω (i + 1) (w + a) + (e : EReal)) = levelMin μ t L pr J Ω + (e : EReal)
  rw [hcut, tel_iInf_add_coe]
  congr 1
  funext y
  let f (w : ℤ) := layerKernel μ t L i Ω y w + continuation μ t L pr Ω (i + 1) w
  have hstep : continuation μ t L pr Ω i y = ⨅ w, f w :=
    tel_continuation_step μ t L pr Ω hi y
  have h : (⨅ w, f w) ≠ ⊥ := hstep ▸ hcont y
  let r := arrival μ t L pr J Ω i y
  change (⨅ w, (r + layerKernel μ t L i Ω y (w + a)) +
    continuation μ t L pr Ω (i + 1) (w + a) + (e : EReal)) =
    r + continuation μ t L pr Ω i y + (e : EReal)
  rw [hstep, add_comm r, tel_iInf_add f r (fun _ => h), tel_iInf_add_coe]
  have hshift := ((Equiv.addRight a).surjective.iInf_comp (fun w : ℤ => f w + r + (e : EReal)))
  simpa only [Function.comp_apply, Equiv.coe_addRight, f, add_assoc, add_comm, add_left_comm]
    using hshift

end FPPCurvature

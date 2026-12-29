/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Cutoff
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.LayerLaw
import LeanPool.FPPFluctuations.Curvature.Found.Cond.Split
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Fields
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Tactic.Ring

/-! Continuation recursion and the translated product field that represents a fixed
choice of displacement at a cut (pl:3347–3355 and pl:3435–3438). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP

theorem tel_iInf_add_coe {ι : Type*} (f : ι → EReal) (a : ℝ) :
    (⨅ i, f i) + (a : EReal) = ⨅ i, f i + (a : EReal) := by
  let e : EReal ≃o EReal :=
    { toFun := fun x => x + (a : EReal)
      invFun := fun x => x - (a : EReal)
      left_inv := fun _ => EReal.add_sub_cancel_right
      right_inv := fun _ => EReal.sub_add_cancel
      map_rel_iff' := (EReal.addLECancellable_coe a).add_le_add_iff_right }
  exact e.map_iInf f

theorem tel_iInf_add {ι : Type*} [Nonempty ι] (f : ι → EReal) (a : EReal)
    (h : a = ⊤ → (⨅ i, f i) ≠ ⊥) :
    (⨅ i, f i) + a = ⨅ i, f i + a := by
  cases a with
  | bot => simp only [EReal.add_bot, iInf_const]
  | coe r => exact tel_iInf_add_coe f r
  | top =>
    rw [EReal.add_top_of_ne_bot (h rfl)]
    symm
    apply top_unique
    exact le_iInf fun i =>
      (EReal.add_top_of_ne_bot (ne_bot_of_le_ne_bot (h rfl) (iInf_le f i))).ge

theorem tel_continuation_terminal (μ : PtNorm 1) (t : ℝ) (L : ℕ)
    (pr : LayerProblem) (ω : Config 1) (y : ℤ) :
    continuation μ t L pr ω pr.m y = ((-((pr.q - deriv (slopeCost μ) t) * y) : ℝ) : EReal) := by
  simp only [continuation, Nat.sub_self, contFromEnd]

theorem tel_continuation_step (μ : PtNorm 1) (t : ℝ) (L : ℕ)
    (pr : LayerProblem) (ω : Config 1) {i : ℕ} (hi : i < pr.m) (y : ℤ) :
    continuation μ t L pr ω i y =
      ⨅ w : ℤ, layerKernel μ t L i ω y w + continuation μ t L pr ω (i + 1) w := by
  have hn : pr.m - i = (pr.m - (i + 1)) + 1 := by omega
  have hz : (pr.m : ℤ) - ((↑(pr.m - (i + 1)) : ℤ) + 1) = i := by omega
  unfold continuation
  conv_lhs => rw [hn, contFromEnd, hz]

private theorem tel_layerKernel_translate (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (i j s y w : ℤ) (ω : Config 1) :
    layerKernel μ t L (i + j) ω (y + s) (w + s) =
      layerKernel μ t L i (translate (vtx (j * L) s) ω) y w := by
  unfold layerKernel
  rw [add_right_comm i j 1, layeredTime_translate hL, add_sub_add_right_eq_sub]

private theorem tel_contFromEnd_translate (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (pr pr' : LayerProblem) (hq : pr.q = pr'.q) (j s : ℤ) (hm : (pr.m : ℤ) = pr'.m + j)
    (ω : Config 1) (k : ℕ) (y : ℤ) :
    contFromEnd μ t L pr ω k (y + s) =
      contFromEnd μ t L pr' (translate (vtx (j * L) s) ω) k y +
        ((-((pr.q - deriv (slopeCost μ) t) * s) : ℝ) : EReal) := by
  induction k generalizing y with
  | zero =>
    simp only [contFromEnd, Int.cast_add, ← EReal.coe_add, EReal.coe_eq_coe_iff, hq]
    ring
  | succ k ih =>
    rw [contFromEnd, contFromEnd, tel_iInf_add_coe]
    let f (w : ℤ) := layerKernel μ t L ((pr.m : ℤ) - (k + 1)) ω (y + s) w +
      contFromEnd μ t L pr ω k w
    have hreindex : (⨅ w : ℤ, f w) = ⨅ w : ℤ, f (w + s) := by
      exact ((Equiv.addRight s).surjective.iInf_comp f).symm
    change (⨅ w : ℤ, f w) = _
    rw [hreindex]
    have hi : (pr.m : ℤ) - ((k : ℤ) + 1) = ((pr'.m : ℤ) - (k + 1)) + j := by omega
    congr 1
    funext w
    dsimp only [f]
    rw [hi, tel_layerKernel_translate μ t hL, ih, add_assoc]

private theorem tel_vertical_shift_layer (L : ℕ) (s : ℤ) (e : Edge 1) :
    layerOf L (edgeShift (vtx 0 s) e) = layerOf L e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | mk x y =>
    change min (x + vtx 0 s).1 (y + vtx 0 s).1 / (L : ℤ) = min x.1 y.1 / (L : ℤ)
    simp only [Prod.fst_add, vtx, add_zero]

/-- The suffix field at cut `i` translated vertically by `s`. -/
@[expose] noncomputable def telSuffixField (L i : ℕ) (s : ℤ) (ω : Config 1) : Config 1 := by
  classical
  exact fun e => if (i : ℤ) ≤ layerOf L e then translate (vtx 0 s) ω e else ω e

theorem tel_measurePreserving_suffixField {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F)
    (L i : ℕ) (s : ℤ) : MeasurePreserving (telSuffixField L i s) P P := by
  classical
  rw [IsIIDWeights.eq_infinitePi hP]
  let p (e : Edge 1) := (i : ℤ) ≤ layerOf L e
  have hp (e : Edge 1) : p (edgeShift (vtx 0 s) e) ↔ p e := by
    dsimp only [p]
    rw [tel_vertical_shift_layer]
  let σ : Equiv.Perm (Edge 1) :=
    { toFun := fun e => if p e then edgeShift (vtx 0 s) e else e
      invFun := fun e => if p e then (edgeShift (vtx 0 s)).symm e else e
      left_inv := fun e => by
        dsimp only
        by_cases he : p e
        · rw [ite_eq_left he, ite_eq_left ((hp e).mpr he), Equiv.symm_apply_apply]
        · rw [ite_eq_right he, ite_eq_right he]
      right_inv := fun e => by
        dsimp only
        have h := hp ((edgeShift (vtx 0 s)).symm e)
        rw [Equiv.apply_symm_apply] at h
        by_cases he : p e
        · rw [ite_eq_left he, ite_eq_left (h.mp he), Equiv.apply_symm_apply]
        · rw [ite_eq_right he, ite_eq_right he] }
  have h := measurePreserving_comp_perm (fun _ : Edge 1 => F) σ (fun _ => rfl)
  convert h using 1
  funext ω e
  change telSuffixField L i s ω e = ω (if p e then edgeShift (vtx 0 s) e else e)
  by_cases he : (i : ℤ) ≤ layerOf L e
  · simp only [telSuffixField, p, ite_eq_left he, translate_apply, edgeShift]
  · simp only [telSuffixField, p, ite_eq_right he]

theorem tel_arrival_suffixField (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (ω : Config 1) (i : ℕ) (s : ℤ) (J : Cls) (y : ℤ) :
    arrival μ t L pr J (telSuffixField L i s ω) i y = arrival μ t L pr J ω i y := by
  apply tel_arrival_congr
  intro e _ _ he
  simp only [telSuffixField, ite_eq_right (not_le_of_gt he)]

theorem tel_continuation_suffixField (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (pr : LayerProblem) (ω : Config 1) (i : ℕ) (s y : ℤ) :
    continuation μ t L pr ω i (y + s) =
      continuation μ t L pr (telSuffixField L i s ω) i y +
        ((-((pr.q - deriv (slopeCost μ) t) * s) : ℝ) : EReal) := by
  have h := tel_contFromEnd_translate μ t hL pr pr rfl 0 s (add_zero _).symm ω (pr.m - i) y
  rw [zero_mul] at h
  change continuation μ t L pr ω i (y + s) =
    continuation μ t L pr (translate (vtx 0 s) ω) i y + _ at h
  rw [h, tel_continuation_congr μ t L pr i (ω := translate (vtx 0 s) ω)
    (ω' := telSuffixField L i s ω) (fun e _ he _ => by
      simp only [telSuffixField, ite_eq_left he]) y]

end FPPCurvature

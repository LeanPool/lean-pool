/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.Ordinary
public import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Arrivals
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Continuations
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Marks.Late.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Lexicographic minimizers realize both exterior arrays at every transition.
Once the two classes meet at a transition site they share the remaining transitions. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP

theorem equal_fullValue_append (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (J : Cls) (ω : Config 1) {c : ℕ} (hc : c ≤ pr.m) {x y w : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L 0 x) (cutSite L c y))
    (q : (latticeGraph 1).Walk (cutSite L c y) (cutSite L pr.m w))
    (hp : IsLayeredWalk L 0 c p) (hq : IsLayeredWalk L c pr.m q) :
    fullValue μ t L pr J ω ⟨x, w, p.append q, hp.append (Int.natCast_nonneg _) (by omega) hq⟩ =
      (arrival μ t L pr J ω 0 x + (kernelCost μ t ω p : EReal)) +
        ((kernelCost μ t ω q : EReal) + ((-((pr.q - deriv (slopeCost μ) t) * w) : ℝ) : EReal)) := by
  simp only [fullValue, options_kernelCost_append, EReal.coe_add, add_assoc]

theorem equal_lex_split_values (μ : PtNorm 1) (t : ℝ) {L : ℕ}
    (pr : LayerProblem) (J : Cls) (ω : RSample) (W : FullWalk L pr.m)
    (hW : IsLexOptimal μ t L pr J ω W) (hgrp : (pr.grp J).Nonempty)
    {c : ℕ} (hc : c ≤ pr.m) {y : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L 0 W.y₀) (cutSite L c y))
    (q : (latticeGraph 1).Walk (cutSite L c y) (cutSite L pr.m W.y₁))
    (hp : IsLayeredWalk L 0 c p) (hq : IsLayeredWalk L c pr.m q) (hWpq : W.walk = p.append q) :
    arrival μ t L pr J (primaryField ω) 0 W.y₀ + (kernelCost μ t (primaryField ω) p : EReal) =
          arrival μ t L pr J (primaryField ω) c y ∧
      (kernelCost μ t (primaryField ω) q : EReal) +
          ((-((pr.q - deriv (slopeCost μ) t) * W.y₁) : ℝ) : EReal) =
        continuation μ t L pr (primaryField ω) c y ∧
      secArrival μ t L pr J ω c y = ((walkCost (secondaryField ω) p : ℝ) : EReal) ∧
      secContinuation μ t L pr ω c y = ((walkCost (secondaryField ω) q : ℝ) : EReal) := by
  classical
  let Φ := primaryField ω
  let σ := secondaryField ω
  let A := arrival μ t L pr J Φ c y
  let H := continuation μ t L pr Φ c y
  let M := levelMin μ t L pr J Φ
  let P := arrival μ t L pr J Φ 0 W.y₀ + (kernelCost μ t Φ p : EReal)
  let Q := (kernelCost μ t Φ q : EReal) +
    ((-((pr.q - deriv (slopeCost μ) t) * W.y₁) : ℝ) : EReal)
  have hMb : M ≠ ⊥ := equal_levelMin_ne_bot_of_lexOptimal hW
  have hMt : M ≠ ⊤ := equal_levelMin_ne_top μ t L pr J Φ hgrp hMb
  have hA : A ≤ P := by
    dsimp only [A]
    rw [arrival_eq_iInf_layeredWalk]
    exact iInf_le_of_le W.y₀ (iInf₂_le p hp)
  have hH : H ≤ Q := by
    dsimp only [H]
    rw [continuation_eq_iInf_layeredWalk μ t L pr Φ c hc]
    exact iInf_le_of_le W.y₁ (iInf₂_le q hq)
  have hsum : P + Q = M := by
    dsimp only [M, Φ]
    rw [← hW.1, fullValue, hWpq, options_kernelCost_append, EReal.coe_add]
    simp only [P, Q, Φ, add_assoc]
  have hmin : M ≤ A + H := by
    dsimp only [M]
    rw [equal_levelMin_eq_cut μ t L pr J Φ hMb c hc]
    exact iInf_le _ y
  have hQt : Q ≠ ⊤ := EReal.add_lt_top (EReal.coe_ne_top _) (EReal.coe_ne_top _) |>.ne
  have hQb : Q ≠ ⊥ := EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, EReal.coe_ne_bot _⟩
  have hPt : P ≠ ⊤ := by
    intro ht
    exact hMt (hsum.symm.trans (by rw [ht, EReal.top_add_of_ne_bot hQb]))
  have hPb : P ≠ ⊥ := by
    intro hb
    exact hMb (hsum.symm.trans (by rw [hb, EReal.bot_add]))
  have h₁ : P = A := by
    apply le_antisymm _ hA
    have hh := hsum.trans_le (hmin.trans (add_le_add_right hH A))
    rw [← EReal.coe_toReal hQt hQb] at hh
    exact (EReal.addLECancellable_coe Q.toReal).add_le_add_iff_right.mp hh
  have h₂ : Q = H := by
    apply le_antisymm _ hH
    have hh := hsum.trans_le (hmin.trans (add_le_add_left hA H))
    rw [← EReal.coe_toReal hPt hPb, add_comm _ Q, add_comm _ H] at hh
    exact (EReal.addLECancellable_coe P.toReal).add_le_add_iff_right.mp hh
  refine ⟨h₁, h₂, ?_, ?_⟩
  · unfold secArrival
    refine (iInf_le_of_le W.y₀ (iInf₂_le p ⟨hp, h₁⟩)).antisymm (le_iInf fun x' => le_iInf₂ fun p'
      hp' => ?_)
    let V : FullWalk L pr.m := ⟨x', W.y₁, p'.append q, hp'.1.append (Int.natCast_nonneg _) (by
      omega) hq⟩
    have hV : fullValue μ t L pr J Φ V = M := by
      rw [show fullValue μ t L pr J Φ V = _ from equal_fullValue_append μ t L pr J Φ hc p' q hp'.1
        hq,
        hp'.2]
      change A + Q = M
      rw [← h₁, hsum]
    have he := hW.2 V hV
    simp only [V, hWpq, walkCost_append, add_le_add_iff_right] at he
    exact EReal.coe_le_coe_iff.mpr (NNReal.coe_le_coe.mpr he)
  · unfold secContinuation
    refine (iInf_le_of_le W.y₁ (iInf₂_le q ⟨hq, h₂⟩)).antisymm (le_iInf fun w' => le_iInf₂ fun q'
      hq' => ?_)
    let V : FullWalk L pr.m := ⟨W.y₀, w', p.append q', hp.append (Int.natCast_nonneg _) (by omega)
      hq'.1⟩
    have hV : fullValue μ t L pr J Φ V = M := by
      rw [show fullValue μ t L pr J Φ V = _ from equal_fullValue_append μ t L pr J Φ hc p q' hp
        hq'.1,
        hq'.2]
      change P + H = M
      rw [← h₂, hsum]
    have he := hW.2 V hV
    simp only [V, hWpq, walkCost_append, add_le_add_iff_left] at he
    exact EReal.coe_le_coe_iff.mpr (NNReal.coe_le_coe.mpr he)

theorem equal_lex_cutHeight_eq_of_meeting (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (pr : LayerProblem) (ω : RSample) (A B : FullWalk L pr.m)
    (hA : IsLexOptimal μ t L pr .A ω A) (hB : IsLexOptimal μ t L pr .B ω B)
    (ha : A.y₀ ∈ pr.grp .A) (hb : B.y₀ ∈ pr.grp .B)
    (hu : ∃! X : FullWalk L pr.m, IsLexOptimal μ t L pr .A ω X)
    {c j : ℕ} (hcj : c ≤ j) (hjm : j ≤ pr.m)
    (he : walkCutHeight L c A.walk = walkCutHeight L c B.walk) :
    walkCutHeight L j A.walk = walkCutHeight L j B.walk := by
  have h₀ : (0 : ℤ) ≤ c := Int.natCast_nonneg _
  have hm : (c : ℤ) ≤ pr.m := by omega
  obtain ⟨pA, qA, hAe, hpA, hqA⟩ := exists_append_walkCutHeight hL h₀ hm A.walk A.layered
  have hBS :
      ∃ (pB : (latticeGraph 1).Walk (cutSite L 0 B.y₀) (cutSite L c (walkCutHeight L c A.walk)))
        (qB : (latticeGraph 1).Walk (cutSite L c (walkCutHeight L c A.walk)) (cutSite L pr.m B.y₁)),
        B.walk = pB.append qB ∧ IsLayeredWalk L 0 c pB ∧ IsLayeredWalk L c pr.m qB := by
    rw [he]
    exact exists_append_walkCutHeight hL h₀ hm B.walk B.layered
  obtain ⟨pB, qB, hBe, hpB, hqB⟩ := hBS
  have hsA := hpA.append h₀ hm hqB
  have hsB := hpB.append h₀ hm hqA
  obtain ⟨hAB, _⟩ := late_lex_exchange μ t pr ω A B hA hB ha hb pA pB qA qB hAe hBe hsA hsB
  let AB : FullWalk L pr.m := ⟨A.y₀, B.y₁, pA.append qB, hsA⟩
  obtain ⟨U, _, hU⟩ := hu
  have hEq : A = AB := (hU A hA).trans (hU AB hAB).symm
  have hj : (c : ℤ) ≤ j := by omega
  have hj' : (j : ℤ) ≤ pr.m := by omega
  obtain ⟨r, s, hq, hr, hs⟩ := exists_append_walkCutHeight hL hj hj' qB hqB
  have hcall {x : ℤ} (p : (latticeGraph 1).Walk (cutSite L 0 x)
      (cutSite L c (walkCutHeight L c A.walk))) (hp : IsLayeredWalk L 0 c p) :
      walkCutHeight L j (p.append qB) = walkCutHeight L j qB := by
    calc
      _ = walkCutHeight L j (p.append (r.append s)) :=
        congrArg (fun q' => walkCutHeight L j (p.append q')) hq
      _ = walkCutHeight L j ((p.append r).append s) := by rw [Walk.append_assoc]
      _ = _ := walkCutHeight_eq_of_append hL _ _ (hp.append h₀ hj hr) hs
  calc
    _ = walkCutHeight L j AB.walk := congrArg (fun W : FullWalk L pr.m => walkCutHeight L j W.walk)
      hEq
    _ = walkCutHeight L j qB := hcall pA hpA
    _ = _ := by rw [hBe, hcall pB hpB]

end FPPCurvature

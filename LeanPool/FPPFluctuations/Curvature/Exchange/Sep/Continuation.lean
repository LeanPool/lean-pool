/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Problem
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Continuations as infima of costs over the remaining layered walks. -/

public section

open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP

private theorem sep_iInf_add_coe {ι : Sort*} (f : ι → EReal) (a : ℝ) :
    (⨅ i, f i) + (a : EReal) = ⨅ i, f i + (a : EReal) := by
  apply le_antisymm (le_iInf fun i => add_le_add_left (iInf_le f i) _) _
  apply (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot a)) (.inl (EReal.coe_ne_top a))).mp
  exact le_iInf fun i => EReal.sub_le_of_le_add (iInf_le (fun j => f j + (a : EReal)) i)

private theorem sep_coe_ennreal_iInf {ι : Sort*} (f : ι → ℝ≥0∞) :
    ((⨅ i, f i : ℝ≥0∞) : EReal) = ⨅ i, (f i : EReal) := by
  apply le_antisymm
  · exact le_iInf fun i => EReal.coe_ennreal_le_coe_ennreal_iff.mpr (iInf_le f i)
  · have h : (0 : EReal) ≤ ⨅ i, (f i : EReal) :=
      le_iInf fun i => EReal.coe_ennreal_nonneg _
    rw [← EReal.coe_toENNReal h]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (le_iInf fun i => (EReal.toENNReal_coe (x := f i)) ▸
        EReal.toENNReal_le_toENNReal (iInf_le (fun j => (f j : EReal)) i))

private theorem sep_layeredWalk_one_height {i j : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk 1 i j p) :
    u.2 0 = v.2 0 := by
  induction p with
  | nil => rfl
  | @cons u x v h q ih =>
    let d : (latticeGraph 1).Dart := ⟨(u, x), h⟩
    have hd : d ∈ (q.cons h).darts := List.mem_cons_self
    have htail : IsLayeredWalk 1 i j q := by
      have hs : q.darts.Sublist (q.cons h).darts := List.sublist_cons_self d q.darts
      exact ⟨fun e he => hp.1 e (hs.subset he), hp.2.sublist (hs.map _)⟩
    refine Eq.trans ?_ (ih htail)
    rcases latticeGraph_adj.mp h with e | e | ⟨_, rfl | rfl⟩
    · subst x
      simp
    · subst x
      simp
    · exact ((hp.1 d hd).1 ⟨by simp [d, IsVerticalEdge], by simp⟩).elim
    · exact ((hp.1 d hd).1 ⟨by simp [d, IsVerticalEdge], by simp⟩).elim

private theorem sep_layeredTime_one_top {i j y w : ℤ} (ω : Config 1) (hne : y ≠ w) :
    layeredTime 1 i j ω y w = ⊤ := by
  apply top_unique
  refine le_iInf₂ fun p hp => ?_
  exact (hne (sep_layeredWalk_one_height p hp)).elim

private theorem sep_layeredTime_step_ne_top {L : ℕ} (hL : 2 ≤ L) (i : ℤ)
    (ω : Config 1) (y w : ℤ) : layeredTime L i (i + 1) ω y w ≠ ⊤ := by
  rw [layeredTime_succ (by omega)]
  have he : (i + 1) * (L : ℤ) = i * L + L := by rw [add_mul, one_mul]
  have hw : i * (L : ℤ) + 2 ≤ (i + 1) * L := by omega
  apply (stripTime_lt_top hw ω ?_ ?_).ne
  · change i * (L : ℤ) ≤ i * L ∧ i * (L : ℤ) ≤ (i + 1) * L
    exact ⟨le_rfl, by omega⟩
  · change i * (L : ℤ) ≤ (i + 1) * L ∧ (i + 1) * L ≤ (i + 1) * L
    exact ⟨by omega, le_rfl⟩

private theorem sep_one_pricedTime_ne_bot (q : ℝ) {i j y : ℤ}
    (ω : Config 1) :
    (⨅ w : ℤ, (layeredTime 1 i j ω y w : EReal) +
        ((-(q * ((w : ℝ) - y)) : ℝ) : EReal)) ≠ ⊥ := by
  apply ne_bot_of_le_ne_bot (show (0 : EReal) ≠ ⊥ by simp)
  apply le_iInf
  intro w
  by_cases hw : y = w
  · subst w
    simp only [sub_self, mul_zero, neg_zero, EReal.coe_zero, add_zero]
    exact EReal.coe_ennreal_nonneg _
  · simp only [sep_layeredTime_one_top ω hw, EReal.coe_ennreal_top, EReal.top_add_coe, le_top]

private theorem sep_pricedTime_step_add (q : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (i j k y z : ℤ) (ω : Config 1) :
    (layeredTime L i (i + 1) ω y z : EReal) +
      (⨅ w : ℤ, (layeredTime L j k ω z w : EReal) +
        ((-(q * ((w : ℝ) - z)) : ℝ) : EReal)) =
    ⨅ w : ℤ, ((layeredTime L i (i + 1) ω y z : EReal) +
      (layeredTime L j k ω z w : EReal)) +
        ((-(q * ((w : ℝ) - z)) : ℝ) : EReal) := by
  by_cases hfin : layeredTime L i (i + 1) ω y z = ⊤
  · have hOne : L = 1 := by
      by_contra hn
      exact sep_layeredTime_step_ne_top (by omega) i ω y z hfin
    subst L
    simp only [hfin, EReal.coe_ennreal_top,
      EReal.top_add_of_ne_bot (sep_one_pricedTime_ne_bot q ω),
      EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _), EReal.top_add_coe, iInf_const]
  · rw [← EReal.coe_ennreal_toReal hfin, add_comm, sep_iInf_add_coe]
    congr 1
    funext w
    ac_rfl

private theorem sep_kernel_eq (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i : ℤ)
    (ω : Config 1) (y w : ℤ) :
    layerKernel μ t L i ω y w = (layeredTime L i (i + 1) ω y w : EReal) +
      ((-(L * dualSlopeCost μ (deriv (slopeCost μ) t) +
        deriv (slopeCost μ) t * ((w : ℝ) - y)) : ℝ) : EReal) := by
  rw [layerKernel, sub_eq_add_neg, ← EReal.coe_neg]
  congr 2
  simp only [kernelPrice, vtx, Int.cast_natCast, Int.cast_sub, mul_comm (dualSlopeCost μ _)]

/-- The suffix recursion expressed using the layered passage time. -/
theorem sep_continuation_eq_of_lt {L : ℕ} (hL : 1 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (ω : Config 1) {i : ℕ} (hi : i < pr.m) (y : ℤ) :
    continuation μ t L pr ω i y =
      (⨅ w : ℤ, (layeredTime L i pr.m ω y w : EReal) +
        ((-(pr.q * ((w : ℝ) - y)) : ℝ) : EReal)) +
      ((-((pr.q - deriv (slopeCost μ) t) * y) -
        (pr.m - i : ℕ) * L * dualSlopeCost μ (deriv (slopeCost μ) t) : ℝ) : EReal) := by
  have step {j : ℕ} (hj : j < pr.m) (z : ℤ) :
      continuation μ t L pr ω j z =
        ⨅ w : ℤ, layerKernel μ t L j ω z w + continuation μ t L pr ω (j + 1) w := by
    have hn : pr.m - j = (pr.m - (j + 1)) + 1 := by omega
    have hz : (pr.m : ℤ) - ((↑(pr.m - (j + 1)) : ℤ) + 1) = j := by omega
    unfold continuation
    conv_lhs => rw [hn, contFromEnd, hz]
  have hb : i ≤ pr.m - 1 := by omega
  revert hi y
  induction hb using Nat.decreasingInduction with
  | self =>
    intro hi y
    let i := pr.m - 1
    change i < pr.m at hi
    have he : i + 1 = pr.m := by omega
    have he' : (i : ℤ) + 1 = pr.m := by omega
    rw [step hi y, sep_iInf_add_coe]
    simp only [sep_kernel_eq, he, he', continuation, Nat.sub_self, contFromEnd, add_assoc,
      ← EReal.coe_add]
    have hn : pr.m - (pr.m - 1) = 1 := by omega
    simp only [hn, Nat.cast_one, one_mul]
    congr 1
    funext w
    congr 2
    ring
  | of_succ i him ih =>
    intro hi y
    have hi' : i + 1 < pr.m := by omega
    have hij : (i : ℤ) < (↑(i + 1) : ℤ) := by omega
    have hjm : (↑(i + 1) : ℤ) < (pr.m : ℤ) := by omega
    rw [step hi y, sep_iInf_add_coe]
    simp_rw [ih hi', layeredTime_eq_iInf_add hL hij hjm ω y,
      sep_coe_ennreal_iInf, sep_iInf_add_coe]
    rw [iInf_comm]
    congr 1
    funext z
    rw [sep_kernel_eq]
    let A : EReal := (layeredTime L i (i + 1) ω y z : EReal)
    let B : EReal := (⨅ w : ℤ, (layeredTime L (↑(i + 1)) pr.m ω z w : EReal) +
        ((-(pr.q * ((w : ℝ) - z)) : ℝ) : EReal))
    let a : ℝ := -(L * dualSlopeCost μ (deriv (slopeCost μ) t) +
        deriv (slopeCost μ) t * ((z : ℝ) - y))
    let b : ℝ := -((pr.q - deriv (slopeCost μ) t) * z) -
        (pr.m - (i + 1) : ℕ) * L * dualSlopeCost μ (deriv (slopeCost μ) t)
    rw [← sep_iInf_add_coe (fun w : ℤ =>
      (layeredTime L (↑(i + 1)) pr.m ω z w : EReal) +
        ((-(pr.q * ((w : ℝ) - z)) : ℝ) : EReal)) b]
    change A + (a : EReal) + (B + (b : EReal)) = _
    rw [show A + (a : EReal) + (B + (b : EReal)) = (A + B) + ((a + b : ℝ) : EReal) by
      rw [EReal.coe_add]
      ac_rfl]
    dsimp only [A, B]
    rw [sep_pricedTime_step_add pr.q hL, sep_iInf_add_coe]
    congr 1
    funext w
    have hcast : ((pr.m - i : ℕ) : ℝ) = ((pr.m - (i + 1) : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show pr.m - i = (pr.m - (i + 1)) + 1 by omega)
    dsimp only [a, b]
    simp only [← EReal.coe_ennreal_add, add_assoc, ← EReal.coe_add, hcast]
    congr 2
    ring

private theorem sep_layerKernel_le_add {L : ℕ} (hL : 2 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (ω : Config 1) (x y : ℤ) :
    ∃ c : ℝ, ∀ w : ℤ,
      layerKernel μ t L 0 ω x w ≤ layerKernel μ t L 0 ω y w + (c : EReal) := by
  let T := stripTime 0 L ω (cutSite L 0 x) (cutSite L 0 y)
  have hT : T ≠ ⊤ := by
    exact (stripTime_lt_top (by exact_mod_cast hL) ω
      (by simp [InStrip, cutSite, vtx]) (by simp [InStrip, cutSite, vtx])).ne
  refine ⟨T.toReal + deriv (slopeCost μ) t * ((x : ℝ) - y), fun w => ?_⟩
  have hd := stripTime_triangle 0 L ω (cutSite L 0 x) (cutSite L 0 y) (cutSite L 1 w)
  have hd' : (layeredTime L 0 1 ω x w : EReal) ≤
      (T.toReal : EReal) + (layeredTime L 0 1 ω y w : EReal) := by
    rw [EReal.coe_ennreal_toReal hT, ← EReal.coe_ennreal_add, EReal.coe_ennreal_le_coe_ennreal_iff]
    change layeredTime L 0 (0 + 1) ω x w ≤ T + layeredTime L 0 (0 + 1) ω y w
    rw [layeredTime_succ (by omega : 1 ≤ L), layeredTime_succ (by omega : 1 ≤ L)]
    simpa only [zero_mul, zero_add, one_mul] using hd
  rw [sep_kernel_eq, sep_kernel_eq]
  refine (add_le_add_left hd' _).trans_eq ?_
  let a : ℝ := -(L * dualSlopeCost μ (deriv (slopeCost μ) t) +
    deriv (slopeCost μ) t * ((w : ℝ) - x))
  let b : ℝ := -(L * dualSlopeCost μ (deriv (slopeCost μ) t) +
    deriv (slopeCost μ) t * ((w : ℝ) - y))
  let c : ℝ := T.toReal + deriv (slopeCost μ) t * ((x : ℝ) - y)
  have he : T.toReal + a = b + c := by dsimp only [a, b, c]; ring
  change (T.toReal : EReal) + (layeredTime L 0 1 ω y w : EReal) + (a : EReal) =
    (layeredTime L 0 1 ω y w : EReal) + (b : EReal) + (c : EReal)
  rw [add_comm (T.toReal : EReal), add_assoc, add_assoc, ← EReal.coe_add, ← EReal.coe_add, he]

/-- A continuation unbounded from below at one initial height is unbounded from every height. -/
theorem sep_initialContinuation_eq_bot {L : ℕ} (hL : 1 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (ω : Config 1) {y : ℤ}
    (hy : continuation μ t L pr ω 0 y = ⊥) (x : ℤ) :
    continuation μ t L pr ω 0 x = ⊥ := by
  by_cases hm : 0 < pr.m
  · by_cases hOne : L = 1
    · subst L
      rw [sep_continuation_eq_of_lt hL μ t pr ω hm] at hy
      exact (EReal.add_ne_bot_iff.mpr ⟨sep_one_pricedTime_ne_bot pr.q ω, EReal.coe_ne_bot _⟩
        hy).elim
    · obtain ⟨c, hc⟩ := sep_layerKernel_le_add (show 2 ≤ L by omega) μ t ω x y
      have hstep (z : ℤ) : continuation μ t L pr ω 0 z =
          ⨅ w : ℤ, layerKernel μ t L 0 ω z w + continuation μ t L pr ω 1 w := by
        have hn : pr.m - 0 = (pr.m - 1) + 1 := by omega
        have hz : (pr.m : ℤ) - ((↑(pr.m - 1) : ℤ) + 1) = 0 := by omega
        unfold continuation
        conv_lhs => rw [hn, contFromEnd, hz]
      apply le_antisymm _ bot_le
      rw [hstep y] at hy
      calc
        continuation μ t L pr ω 0 x ≤
            ⨅ w : ℤ, (layerKernel μ t L 0 ω y w + continuation μ t L pr ω 1 w) + (c : EReal) := by
          rw [hstep x]
          refine iInf_mono fun w => ?_
          rw [add_right_comm]
          exact add_le_add_left (hc w) _
        _ = ⊥ := by rw [← sep_iInf_add_coe, hy, EReal.bot_add]
  · have hm₀ : pr.m = 0 := by omega
    exact (EReal.coe_ne_bot _ (by simpa only [continuation, hm₀, Nat.sub_zero, contFromEnd] using
      hy)).elim

end FPPCurvature

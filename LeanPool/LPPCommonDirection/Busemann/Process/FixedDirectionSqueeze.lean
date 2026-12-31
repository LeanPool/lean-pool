/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Finite.TerminalRayBracketing
public import LeanPool.LPPCommonDirection.Busemann.Process.TailCutoffInvariance
public import LeanPool.LPPCommonDirection.Busemann.Geometry.OutwardEndpointSequences
import LeanPool.LPPCommonDirection.Busemann.Process.FixedRayCocycleBounds
import LeanPool.LPPCommonDirection.Busemann.Process.NativeFullFamily
import LeanPool.LPPCommonDirection.Busemann.Geometry.NativeGeometry
import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LastPassage.GradientOrder
import Mathlib.Order.LiminfLimsup

/-!
# Transferring comparison-ray bounds

Antidiagonal order transfers edge bounds from a fixed comparison ray to a general terminal
sequence. The reachable tails may start at different indices, as needed for Theorem 3.4 of
arXiv:1510.00860v2.
-/

@[expose] public section

open Filter LPPDifferentiability
open scoped Topology

namespace LPP.Busemann

/-- A right comparison ray's two edge bounds pass to the original terminal
sequence by the finite antidiagonal order. The two initial reachable cutoffs
may differ; the conclusion uses the original sequence's actual cutoff. -/
theorem right_ray_bounds_transfer
    (ω : Environment) (x : Lattice) (i : Fin 2)
    (v w : ℕ → ℕ × ℕ) (N M K : ℕ)
    (hreachV : ∀ n, N ≤ n →
      x ≤ latticeEndpoint (v n) ∧ x + finiteEdgeStep i ≤ latticeEndpoint (v n))
    (hreachW : ∀ n, M ≤ n →
      x ≤ latticeEndpoint (w n) ∧ x + finiteEdgeStep i ≤ latticeEndpoint (w n))
    (hlevel : ∀ n, (v n).1 + (v n).2 = (w n).1 + (w n).2)
    (horder : ∀ n, K ≤ n → (v n).1 ≤ (w n).1)
    (a : EReal)
    (hbound : if i = 0 then
        a ≤ liminf (fun n : {k : ℕ // M ≤ k} =>
          (passageDifferenceOnTail ω x i w M hreachW n : EReal)) atTop
      else
        limsup (fun n : {k : ℕ // M ≤ k} =>
          (passageDifferenceOnTail ω x i w M hreachW n : EReal)) atTop ≤ a) :
    if i = 0 then
      a ≤ liminf (fun n : {k : ℕ // N ≤ k} =>
        (passageDifferenceOnTail ω x i v N hreachV n : EReal)) atTop
    else
      limsup (fun n : {k : ℕ // N ≤ k} =>
        (passageDifferenceOnTail ω x i v N hreachV n : EReal)) atTop ≤ a := by
  let T := max K (max N M)
  have hreachVT : ∀ n, T ≤ n →
      x ≤ latticeEndpoint (v n) ∧ x + finiteEdgeStep i ≤ latticeEndpoint (v n) := by
    intro n hn
    exact hreachV n ((le_max_left N M).trans ((le_max_right K (max N M)).trans hn))
  have hreachWT : ∀ n, T ≤ n →
      x ≤ latticeEndpoint (w n) ∧ x + finiteEdgeStep i ≤ latticeEndpoint (w n) := by
    intro n hn
    exact hreachW n ((le_max_right N M).trans ((le_max_right K (max N M)).trans hn))
  have horderT : ∀ n, T ≤ n → (v n).1 ≤ (w n).1 := by
    intro n hn
    exact horder n ((le_max_left K (max N M)).trans hn)
  have hfinite (n : {k : ℕ // T ≤ k}) :
      if i = 0 then
        passageDifferenceOnTail ω x i w T hreachWT n ≤
          passageDifferenceOnTail ω x i v T hreachVT n
      else
        passageDifferenceOnTail ω x i v T hreachVT n ≤
          passageDifferenceOnTail ω x i w T hreachWT n := by
    have hlevelZ : (latticeEndpoint (v n.val)).1 + (latticeEndpoint (v n.val)).2 =
        (latticeEndpoint (w n.val)).1 + (latticeEndpoint (w n.val)).2 := by
      change (((v n.val).1 : ℤ) + ((v n.val).2 : ℤ) =
        ((w n.val).1 : ℤ) + ((w n.val).2 : ℤ))
      exact_mod_cast hlevel n.val
    have horderZ : (latticeEndpoint (v n.val)).1 ≤
        (latticeEndpoint (w n.val)).1 := by
      change ((v n.val).1 : ℤ) ≤ ((w n.val).1 : ℤ)
      exact_mod_cast horderT n.val n.property
    simpa only [passageDifferenceOnTail] using
      LPP.passage_difference_antidiagonal_order ω x i
        (latticeEndpoint (v n.val)) (latticeEndpoint (w n.val))
        (hreachVT n.val n.property) (hreachWT n.val n.property) hlevelZ horderZ
  have hcutV := passageDifferenceOnTail_liminf_limsup_eq
    ω x i v N T hreachV hreachVT
  have hcutW := passageDifferenceOnTail_liminf_limsup_eq
    ω x i w M T hreachW hreachWT
  by_cases hi : i = 0
  · simp only [ite_eq_left hi] at hbound ⊢ hfinite
    rw [hcutW.1] at hbound
    rw [hcutV.1]
    exact hbound.trans (liminf_le_liminf
      (Eventually.of_forall fun n => EReal.coe_le_coe (hfinite n)))
  · simp only [ite_eq_right hi] at hbound ⊢ hfinite
    rw [hcutW.2] at hbound
    rw [hcutV.2]
    exact (limsup_le_limsup
      (Eventually.of_forall fun n => EReal.coe_le_coe (hfinite n))).trans hbound

/-- A left comparison ray's horizontal upper or vertical lower bound passes
to the original terminal sequence at the same total horizon. -/
theorem left_ray_bounds_transfer
    (ω : Environment) (x : Lattice) (i : Fin 2)
    (v w : ℕ → ℕ × ℕ) (N M K : ℕ)
    (hreachV : ∀ n, N ≤ n →
      x ≤ latticeEndpoint (v n) ∧ x + finiteEdgeStep i ≤ latticeEndpoint (v n))
    (hreachW : ∀ n, M ≤ n →
      x ≤ latticeEndpoint (w n) ∧ x + finiteEdgeStep i ≤ latticeEndpoint (w n))
    (hlevel : ∀ n, (w n).1 + (w n).2 = (v n).1 + (v n).2)
    (horder : ∀ n, K ≤ n → (w n).1 ≤ (v n).1)
    (a : EReal)
    (hbound : if i = 0 then
        limsup (fun n : {k : ℕ // M ≤ k} =>
          (passageDifferenceOnTail ω x i w M hreachW n : EReal)) atTop ≤ a
      else
        a ≤ liminf (fun n : {k : ℕ // M ≤ k} =>
          (passageDifferenceOnTail ω x i w M hreachW n : EReal)) atTop) :
    if i = 0 then
      limsup (fun n : {k : ℕ // N ≤ k} =>
        (passageDifferenceOnTail ω x i v N hreachV n : EReal)) atTop ≤ a
    else
      a ≤ liminf (fun n : {k : ℕ // N ≤ k} =>
        (passageDifferenceOnTail ω x i v N hreachV n : EReal)) atTop := by
  let T := max K (max N M)
  have hreachVT : ∀ n, T ≤ n →
      x ≤ latticeEndpoint (v n) ∧ x + finiteEdgeStep i ≤ latticeEndpoint (v n) := by
    intro n hn
    exact hreachV n ((le_max_left N M).trans ((le_max_right K (max N M)).trans hn))
  have hreachWT : ∀ n, T ≤ n →
      x ≤ latticeEndpoint (w n) ∧ x + finiteEdgeStep i ≤ latticeEndpoint (w n) := by
    intro n hn
    exact hreachW n ((le_max_right N M).trans ((le_max_right K (max N M)).trans hn))
  have horderT : ∀ n, T ≤ n → (w n).1 ≤ (v n).1 := by
    intro n hn
    exact horder n ((le_max_left K (max N M)).trans hn)
  have hfinite (n : {k : ℕ // T ≤ k}) :
      if i = 0 then
        passageDifferenceOnTail ω x i v T hreachVT n ≤
          passageDifferenceOnTail ω x i w T hreachWT n
      else
        passageDifferenceOnTail ω x i w T hreachWT n ≤
          passageDifferenceOnTail ω x i v T hreachVT n := by
    have hlevelZ : (latticeEndpoint (w n.val)).1 + (latticeEndpoint (w n.val)).2 =
        (latticeEndpoint (v n.val)).1 + (latticeEndpoint (v n.val)).2 := by
      change (((w n.val).1 : ℤ) + ((w n.val).2 : ℤ) =
        ((v n.val).1 : ℤ) + ((v n.val).2 : ℤ))
      exact_mod_cast hlevel n.val
    have horderZ : (latticeEndpoint (w n.val)).1 ≤
        (latticeEndpoint (v n.val)).1 := by
      change ((w n.val).1 : ℤ) ≤ ((v n.val).1 : ℤ)
      exact_mod_cast horderT n.val n.property
    simpa only [passageDifferenceOnTail] using
      LPP.passage_difference_antidiagonal_order ω x i
        (latticeEndpoint (w n.val)) (latticeEndpoint (v n.val))
        (hreachWT n.val n.property) (hreachVT n.val n.property) hlevelZ horderZ
  have hcutV := passageDifferenceOnTail_liminf_limsup_eq
    ω x i v N T hreachV hreachVT
  have hcutW := passageDifferenceOnTail_liminf_limsup_eq
    ω x i w M T hreachW hreachWT
  by_cases hi : i = 0
  · simp only [ite_eq_left hi] at hbound ⊢ hfinite
    rw [hcutW.2] at hbound
    rw [hcutV.2]
    exact (limsup_le_limsup
      (Eventually.of_forall fun n => EReal.coe_le_coe (hfinite n))).trans hbound
  · simp only [ite_eq_right hi] at hbound ⊢ hfinite
    rw [hcutW.1] at hbound
    rw [hcutV.1]
    exact hbound.trans (liminf_le_liminf
      (Eventually.of_forall fun n => EReal.coe_le_coe (hfinite n)))

end LPP.Busemann

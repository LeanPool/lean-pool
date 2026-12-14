/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.Contact.Defs
import LeanPool.FPPFluctuations.Lattice.Contact.Bounds
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.Linarith

/-! Strip-time estimates along the minimizing walks used in the contact argument. -/

@[expose] public section

open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

/-- Real strip passage time, used on pairs of vertices in the strip. -/
noncomputable def contactDist (N : ℤ) (ω : Config 1) (x y : Vertex 1) : ℝ :=
  (stripTime 0 N ω x y).toReal

theorem contact_stripTime_lt_top {N : ℤ} (hN : 2 ≤ N) (ω : Config 1)
    {x y : Vertex 1} (hx : InStrip 0 N x) (hy : InStrip 0 N y) :
    stripTime 0 N ω x y < ⊤ :=
  stripTime_lt_top (by simpa only [zero_add] using hN) ω hx hy

theorem contactDist_coe {N : ℤ} (hN : 2 ≤ N) (ω : Config 1)
    {x y : Vertex 1} (hx : InStrip 0 N x) (hy : InStrip 0 N y) :
    (contactDist N ω x y : EReal) = (stripTime 0 N ω x y : EReal) :=
  EReal.coe_ennreal_toReal (contact_stripTime_lt_top hN ω hx hy).ne

theorem contactDist_le_iff {N : ℤ} (hN : 2 ≤ N) (ω : Config 1)
    {x y : Vertex 1} (hx : InStrip 0 N x) (hy : InStrip 0 N y) {r : ℝ} (hr : 0 ≤ r) :
    contactDist N ω x y ≤ r ↔ stripTime 0 N ω x y ≤ ENNReal.ofReal r := by
  rw [← EReal.coe_le_coe_iff, contactDist_coe hN ω hx hy,
    ← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hr]

theorem contactDist_triangle {N : ℤ} (hN : 2 ≤ N) (ω : Config 1)
    {x y z : Vertex 1} (hx : InStrip 0 N x) (hy : InStrip 0 N y) (hz : InStrip 0 N z) :
    contactDist N ω x z ≤ contactDist N ω x y + contactDist N ω y z := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, contactDist_coe hN ω hx hz,
    contactDist_coe hN ω hx hy, contactDist_coe hN ω hy hz, ← EReal.coe_ennreal_add]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (stripTime_triangle _ _ _ _ _ _)

theorem contactDist_symm (N : ℤ) (ω : Config 1) (x y : Vertex 1) :
    contactDist N ω x y = contactDist N ω y x :=
  congrArg ENNReal.toReal (stripTime_symm _ _ _ _ _)

theorem contact_inStrip_of_dist_lt_top {N : ℤ} {ω : Config 1} {x y : Vertex 1}
    (hx : InStrip 0 N x) (hd : stripTime 0 N ω x y < ⊤) : InStrip 0 N y := by
  by_contra hy
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  exact hd.ne (stripTime_eq_top_of_not_inStrip _ _ _ hxy fun h => hy h.2)

theorem contact_support_inStrip {N : ℤ} {u v : Vertex 1}
    (w : (latticeGraph 1).Walk u v) (hw : IsStripWalk 0 N w)
    (hu : InStrip 0 N u) {y : Vertex 1} (hy : y ∈ w.support) : InStrip 0 N y := by
  classical
  by_cases he : u = y
  · exact he ▸ hu
  · let pre := w.takeUntil y hy
    have hpre : IsStripWalk 0 N pre := fun d hd => hw d (w.darts_takeUntil_subset_darts hy hd)
    by_contra hn
    have hd := stripTime_le_walkCost 0 N (fun _ => 0) pre hpre
    rw [stripTime_eq_top_of_not_inStrip _ _ _ he (fun h => hn h.2)] at hd
    exact ENNReal.coe_lt_top.not_ge hd

/-- Distances add when a strip geodesic is split at a support vertex. -/
theorem contactDist_add_of_mem_support {N : ℤ} (hN : 2 ≤ N) (ω : Config 1)
    {u v : Vertex 1} (hu : InStrip 0 N u) (hv : InStrip 0 N v)
    (w : (latticeGraph 1).Walk u v) (hw : IsStripWalk 0 N w)
    (hcost : (walkCost ω w : ℝ≥0∞) = stripTime 0 N ω u v)
    {y : Vertex 1} (hy : y ∈ w.support) :
    contactDist N ω u y + contactDist N ω y v = contactDist N ω u v := by
  classical
  have hys := contact_support_inStrip w hw hu hy
  refine le_antisymm ?_ (contactDist_triangle hN ω hu hys hv)
  let pre := w.takeUntil y hy
  let post := w.dropUntil y hy
  have hpre : IsStripWalk 0 N pre := fun d hd => hw d (w.darts_takeUntil_subset_darts hy hd)
  have hpost : IsStripWalk 0 N post := fun d hd => hw d (w.darts_dropUntil_subset_darts hy hd)
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, contactDist_coe hN ω hu hys,
    contactDist_coe hN ω hys hv, contactDist_coe hN ω hu hv, ← EReal.coe_ennreal_add]
  apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
  calc
    stripTime 0 N ω u y + stripTime 0 N ω y v ≤
        (walkCost ω pre : ℝ≥0∞) + (walkCost ω post : ℝ≥0∞) :=
      add_le_add (stripTime_le_walkCost _ _ _ _ hpre) (stripTime_le_walkCost _ _ _ _ hpost)
    _ = _ := by
      rw [← ENNReal.coe_add, ← walkCost_append, ← hcost]
      exact congrArg (fun w => (walkCost ω w : ℝ≥0∞)) (w.take_spec hy)

namespace StripCompetition

variable (K : StripCompetition)

theorem contact_inStrip (ω : Config 1) {c h : ℝ} {p : Vertex 1}
    (hp : K.IsContact ω c h p) : InStrip 0 K.N p := by
  by_contra hp'
  obtain ⟨_, ⟨x, hx, h₁⟩, ⟨y, hy, h₂⟩⟩ := hp
  have same {z : Vertex 1} (hz : stripTime 0 K.N ω p z ≤ ENNReal.ofReal h) : p = z := by
    by_contra hn
    rw [stripTime_eq_top_of_not_inStrip _ _ _ hn (fun h => hp' h.1)] at hz
    exact ENNReal.ofReal_lt_top.not_ge hz
  rw [← same hx] at h₁
  rw [← same hy] at h₂
  exact h₁.not_gt h₂

variable {K} in
theorem contactD_coe (hN : 2 ≤ K.N) (h₁ : K.I₁.Nonempty) (ω : Config 1) (c : ℝ)
    {x : Vertex 1} (hx : InStrip 0 K.N x) : ((K.D ω c x).toReal : EReal) = K.D ω c x := by
  refine EReal.coe_toReal ?_ ?_
  · obtain ⟨i, hi⟩ := h₁
    have hs : InStrip 0 K.N (vtx 0 i) := ⟨le_rfl, by change 0 ≤ K.N; omega⟩
    exact ((min_le_left (K.A₁ ω x) (K.A₂ ω c x)).trans
      (famArrival_le_offer K.N ω K.G₁ hi x)).trans_lt
      (EReal.add_lt_top (EReal.coe_ne_top _)
        (EReal.coe_ennreal_eq_top_iff.not.mpr (contact_stripTime_lt_top hN ω hs hx).ne)) |>.ne
  · exact (lt_min (bot_lt_iff_ne_bot.mpr (famArrival_ne_bot _ _ _ _ _))
      (bot_lt_iff_ne_bot.mpr (famArrival_ne_bot _ _ _ _ _)) :
      ⊥ < K.D ω c x).ne'

variable {K} in
theorem contactD_le_add_dist (hN : 2 ≤ K.N) (h₁ : K.I₁.Nonempty) (ω : Config 1) (c : ℝ)
    {x y : Vertex 1} (hx : InStrip 0 K.N x) (hy : InStrip 0 K.N y) :
    (K.D ω c y).toReal ≤ (K.D ω c x).toReal + contactDist K.N ω x y := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, contactD_coe hN h₁ ω c hx,
    contactD_coe hN h₁ ω c hy, contactDist_coe hN ω hx hy]
  exact K.D_le_D_add ω c x y

variable {K} in
theorem contactD_prefix_bound (hN : 2 ≤ K.N) (h₁ : K.I₁.Nonempty)
    (ω : Config 1) {c h g : ℝ} {s p x : Vertex 1}
    (hs : InStrip 0 K.N s) (hp : InStrip 0 K.N p) (hx : InStrip 0 K.N x)
    (hd : contactDist K.N ω p x ≤ h)
    (w : (latticeGraph 1).Walk s x) (hw : IsStripWalk 0 K.N w)
    (hcost : (walkCost ω w : ℝ≥0∞) = stripTime 0 K.N ω s x)
    (hmin : K.D ω c x = (g : EReal) + (stripTime 0 K.N ω s x : EReal))
    (hoffer : ∀ y, K.D ω c y ≤ (g : EReal) + (stripTime 0 K.N ω s y : EReal))
    {y : Vertex 1} (hy : y ∈ w.support) :
    (K.D ω c y).toReal ≤ (K.D ω c p).toReal + 2 * h - contactDist K.N ω p y := by
  have hys := contact_support_inStrip w hw hs hy
  have ha := contactDist_add_of_mem_support hN ω hs hx w hw hcost hy
  have ht := contactDist_triangle hN ω hp hx hys
  rw [contactDist_symm _ _ x y] at ht
  have hD := contactD_le_add_dist hN h₁ ω c hp hx
  have hDy : (K.D ω c y).toReal ≤ g + contactDist K.N ω s y := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, contactD_coe hN h₁ ω c hys,
      contactDist_coe hN ω hs hys]
    exact hoffer y
  have hDx : (K.D ω c x).toReal = g + contactDist K.N ω s x := by
    apply EReal.coe_injective
    rw [EReal.coe_add, contactD_coe hN h₁ ω c hx, contactDist_coe hN ω hs hx, hmin]
  linarith only [ha, ht, hD, hDy, hDx, hd]

variable {K} in
theorem contactD_tail_bound (hN : 2 ≤ K.N) (h₁ : K.I₁.Nonempty) (h₂ : K.I₂.Nonempty)
    (ω : Config 1) {c h : ℝ} {p : Vertex 1} {j : ℤ} (hp : InStrip 0 K.N p)
    (hc : K.IsContact ω c h p)
    (hv : K.V ω p = (stripTime 0 K.N ω p (vtx K.N j) : EReal) + (K.F j : EReal))
    (w : (latticeGraph 1).Walk p (vtx K.N j)) (hw : IsStripWalk 0 K.N w)
    (hcost : (walkCost ω w : ℝ≥0∞) = stripTime 0 K.N ω p (vtx K.N j))
    {y : Vertex 1} (hy : y ∈ w.support) :
    (K.D ω c p).toReal + contactDist K.N ω p y - h ≤ (K.D ω c y).toReal := by
  have hj : InStrip 0 K.N (vtx K.N j) := ⟨by change 0 ≤ K.N; omega, le_rfl⟩
  have hys := contact_support_inStrip w hw hp hy
  have ha := contactDist_add_of_mem_support hN ω hp hj w hw hcost hy
  have hvy : K.V ω y ≤ (stripTime 0 K.N ω y (vtx K.N j) : EReal) + (K.F j : EReal) :=
    iInf_le _ j
  have hU := (K.U_le_D_add_V hN h₁ h₂ ω c hys).trans (add_le_add_right hvy _)
  have hcomp := hc.1.trans (add_le_add_left hU (h : EReal))
  rw [hv, ← contactDist_coe hN ω hp hj, ← contactDist_coe hN ω hys hj,
    ← contactD_coe hN h₁ ω c hp, ← contactD_coe hN h₁ ω c hys,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hcomp
  linarith only [ha, hcomp]

end StripCompetition
end FPPLattice

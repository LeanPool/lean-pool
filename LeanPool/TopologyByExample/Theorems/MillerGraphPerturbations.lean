/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Piecewise
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
/-!
# Finite graph perturbations on a compact zero-dimensional space

A small clopen modification changes one value while preserving any finite
set of previously fixed values. It can insert a prescribed dense-set point
in any nonempty open horizontal region, or avoid one forbidden point.
These are the actual extension steps for the countable graph construction.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample.MillerGraphs

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [ZeroDimensionalSpace X] [T1Space X]

/-- A clopen modification sets one new value and preserves finitely many old graph values. -/
theorem exists_pinned_modification (f : C(X, ℝ)) (F : Finset (X × ℝ)) {x : X} {y ε : ℝ}
    (hε : 0 < ε) (hx : ∀ p ∈ F, p.1 ≠ x) (hy : dist y (f x) < ε) :
    ∃ g : C(X, ℝ), dist g f < ε ∧ g x = y ∧ ∀ p ∈ F, g p.1 = f p.1 := by
  classical
  let A : Set X := Prod.fst '' (F : Set (X × ℝ))
  have hAc : IsClosed A := (F.finite_toSet.image Prod.fst).isClosed
  have hxA : x ∉ A := by
    rintro ⟨p, hp, he⟩
    exact hx p hp he
  obtain ⟨U, hU, hxU, hUsub⟩ := exists_isClopen_mem_of_isOpen
    ((Metric.isOpen_ball.preimage f.continuous).inter hAc.isOpen_compl)
    (show x ∈ (f ⁻¹' Metric.ball y ε) ∩ Aᶜ from ⟨by simpa [dist_comm] using hy, hxA⟩)
  let g : C(X, ℝ) :=
    ⟨fun z ↦ if z ∈ U then y else f z, by
      apply Continuous.if _ continuous_const f.continuous
      intro z hz
      change z ∈ frontier U at hz
      rw [hU.frontier_eq] at hz
      exact hz.elim⟩
  refine ⟨g, (ContinuousMap.dist_lt_iff hε).mpr ?_, ?_, ?_⟩
  · intro z
    change dist (if z ∈ U then y else f z) (f z) < ε
    by_cases hz : z ∈ U
    · rw [ite_eq_left hz, dist_comm]
      exact (hUsub hz).1
    · rw [ite_eq_right hz, dist_self]
      exact hε
  · exact ite_eq_left hxU
  · intro p hp
    change (if p.1 ∈ U then y else f p.1) = f p.1
    apply ite_eq_right
    intro hpu
    exact (hUsub hpu).2 ⟨p, hp, rfl⟩

/-- A dense set supplies one exact graph point in any prescribed open horizontal region. -/
theorem exists_pinned_hit (T : Set (X × ℝ)) (hT : Dense T) (f : C(X, ℝ))
    (F : Finset (X × ℝ)) (hFT : ∀ p ∈ F, p ∈ T) (hF : ∀ p ∈ F, f p.1 = p.2)
    {U : Set X} (hU : IsOpen U) (hUne : U.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(X, ℝ), ∃ p ∈ T, p.1 ∈ U ∧ g p.1 = p.2 ∧
      dist g f < ε ∧ ∀ q ∈ F, g q.1 = q.2 := by
  classical
  by_cases hp : ∃ p ∈ F, p.1 ∈ U
  · obtain ⟨p, hpF, hpU⟩ := hp
    exact ⟨f, p, hFT p hpF, hpU, hF p hpF, by simpa using hε, hF⟩
  · let V : Set (X × ℝ) := {p | p.1 ∈ U ∧ dist p.2 (f p.1) < ε}
    have hVo : IsOpen V := (hU.preimage continuous_fst).inter
      (isOpen_lt (continuous_snd.dist (f.continuous.comp continuous_fst)) continuous_const)
    obtain ⟨x, hx⟩ := hUne
    have hVne : V.Nonempty := ⟨(x, f x), hx, by simpa using hε⟩
    obtain ⟨p, hpV, hpT⟩ := hT.inter_open_nonempty V hVo hVne
    have hnew : ∀ q ∈ F, q.1 ≠ p.1 := by
      intro q hq he
      apply hp
      exact ⟨q, hq, he ▸ hpV.1⟩
    obtain ⟨g, hgdist, hgp, hgF⟩ := exists_pinned_modification f F hε hnew hpV.2
    exact ⟨g, p, hpT, hpV.1, hgp, hgdist, fun q hq ↦ (hgF q hq).trans (hF q hq)⟩

/-- There is a nearby real value different from one specified forbidden value. -/
theorem exists_near_value_ne (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : ℝ, dist y a < ε ∧ y ≠ b := by
  by_cases hp : a + ε / 2 = b
  · refine ⟨a - ε / 2, ?_, by linarith⟩
    rw [Real.dist_eq, show a - ε / 2 - a = -(ε / 2) by ring, abs_neg,
      abs_of_pos (half_pos hε)]
    linarith
  · refine ⟨a + ε / 2, ?_, hp⟩
    rw [Real.dist_eq, show a + ε / 2 - a = ε / 2 by ring, abs_of_pos (half_pos hε)]
    linarith

/-- One forbidden point can be avoided while retaining all previously pinned graph points. -/
theorem exists_pinned_avoid (f : C(X, ℝ)) (F : Finset (X × ℝ))
    (hF : ∀ p ∈ F, f p.1 = p.2) (q : X × ℝ) (hq : q ∉ F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(X, ℝ), dist g f < ε ∧ g q.1 ≠ q.2 ∧ ∀ p ∈ F, g p.1 = p.2 := by
  classical
  by_cases hx : ∃ p ∈ F, p.1 = q.1
  · obtain ⟨p, hp, hpx⟩ := hx
    refine ⟨f, by simpa using hε, ?_, hF⟩
    intro he
    have hpy : p.2 = q.2 := (hF p hp).symm.trans (hpx ▸ he)
    exact hq ((Prod.ext hpx hpy) ▸ hp)
  · obtain ⟨y, hy, hyq⟩ := exists_near_value_ne (f q.1) q.2 hε
    obtain ⟨g, hg, hgy, hgF⟩ := exists_pinned_modification f F hε
      (fun p hp he ↦ hx ⟨p, hp, he⟩) hy
    exact ⟨g, hg, hgy ▸ hyq, fun p hp ↦ (hgF p hp).trans (hF p hp)⟩

/-- An arbitrarily small extension inserts a dense-set graph point and avoids a forbidden point. -/
theorem exists_pinned_hit_avoid (T : Set (X × ℝ)) (hT : Dense T) (f : C(X, ℝ))
    (F : Finset (X × ℝ)) (hFT : ∀ p ∈ F, p ∈ T) (hF : ∀ p ∈ F, f p.1 = p.2)
    {U : Set X} (hU : IsOpen U) (hUne : U.Nonempty) (q : X × ℝ) (hq : q ∉ T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(X, ℝ), ∃ p ∈ T, p.1 ∈ U ∧ g p.1 = p.2 ∧
      dist g f < ε ∧ g q.1 ≠ q.2 ∧ ∀ z ∈ F, g z.1 = z.2 := by
  classical
  obtain ⟨g, p, hpT, hpU, hgp, hgf, hgF⟩ := exists_pinned_hit T hT f F hFT hF
    hU hUne (half_pos hε)
  let G : Finset (X × ℝ) := insert p F
  have hG : ∀ z ∈ G, g z.1 = z.2 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hgp
    · exact hgF z hz
  have hqG : q ∉ G := by
    intro h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact hq hpT
    · exact hq (hFT q h)
  obtain ⟨h, hhg, hhq, hhG⟩ := exists_pinned_avoid g G hG q hqG (half_pos hε)
  refine ⟨h, p, hpT, hpU, hhG p (Finset.mem_insert_self _ _), ?_, hhq, ?_⟩
  · exact (dist_triangle h g f).trans_lt (by linarith)
  · intro z hz
    exact hhG z (Finset.mem_insert_of_mem hz)

end TopologyByExample.MillerGraphs

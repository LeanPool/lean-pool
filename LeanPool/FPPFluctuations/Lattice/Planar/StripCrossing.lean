/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPFluctuations.Lattice.Defs
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPLimitShape.AhlbergHoffman.Bridge.Basic
import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.Planar.Strip
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-! Strip crossings and the Monge inequality from exchanging walk tails. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph
open scoped NNReal ENNReal

private def stripSquareHom : latticeGraph 1 →g AhlbergHoffman.Planar.squareLattice where
  toFun := AhlbergHoffman.Bridge.gridIso.symm
  map_rel' h := by
    rw [AhlbergHoffman.Planar.squareLattice_eq_fromRel]
    exact AhlbergHoffman.Bridge.gridIso.symm.map_adj_iff.mpr h

/-- **Crossing in a strip** (aperture.tex l.603–608): walks inside the columns `[a, b]` joining
alternating points of the two faces share a vertex. -/
theorem exists_mem_support_of_crossing {a b i₁ i₂ j₁ j₂ : ℤ} (hi : i₁ < i₂) (hj : j₁ < j₂)
    (P : (latticeGraph 1).Walk (vtx a i₁) (vtx b j₂))
    (Q : (latticeGraph 1).Walk (vtx a i₂) (vtx b j₁))
    (hP : ∀ x ∈ P.support, a ≤ x.1 ∧ x.1 ≤ b) (hQ : ∀ x ∈ Q.support, a ≤ x.1 ∧ x.1 ≤ b) :
    ∃ x, x ∈ P.support ∧ x ∈ Q.support := by
  let f := stripSquareHom
  have within {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
      (hp : ∀ x ∈ p.support, a ≤ x.1 ∧ x.1 ≤ b) :
      ∀ x ∈ (p.map f).support, a ≤ x.1 ∧ x.1 ≤ b := by
    intro x hx
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hp y hy
  obtain ⟨z, hzP, hzQ⟩ := AhlbergHoffman.Planar.exists_mem_support_of_strip
    (P.map f) (Q.map f) (within P hP) (within Q hQ) rfl rfl rfl rfl hi hj
  rw [Walk.support_map, List.mem_map] at hzP hzQ
  obtain ⟨x, hx, ex⟩ := hzP
  obtain ⟨y, hy, ey⟩ := hzQ
  have e : x = y := AhlbergHoffman.Bridge.gridIso.symm.injective (ex.trans ey.symm)
  exact ⟨x, hx, e ▸ hy⟩

private theorem strip_columns_of_mem_support {a b : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsStripWalk a b p) (hv : a ≤ v.1 ∧ v.1 ≤ b) :
    ∀ x ∈ p.support, a ≤ x.1 ∧ x.1 ≤ b := by
  induction p with
  | nil =>
    intro x hx
    exact (Walk.mem_support_nil_iff.mp hx).symm ▸ hv
  | @cons u w v h p ih =>
    intro x hx
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact (hp ⟨_, h⟩ (by rw [Walk.darts_cons]; exact List.mem_cons_self)).1
        _ (Sym2.mem_mk_left _ _)
    · exact ih (fun d hd => hp d (by rw [Walk.darts_cons]; exact List.mem_cons_of_mem _ hd)) hv x hx

private theorem strip_start_columns_or_eq {a b : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsStripWalk a b p) :
    (a ≤ u.1 ∧ u.1 ≤ b) ∨ u = v := by
  cases p with
  | nil => exact Or.inr rfl
  | cons h p =>
    exact Or.inl ((hp ⟨_, h⟩ (by rw [Walk.darts_cons]; exact List.mem_cons_self)).1
      _ (Sym2.mem_mk_left _ _))

private theorem strip_le_add_crossing_costs (a b : ℤ) (ω : Config 1) {i₁ i₂ j₁ j₂ : ℤ}
    (hi : i₁ < i₂) (hj : j₁ < j₂)
    (P : (latticeGraph 1).Walk (vtx a i₁) (vtx b j₂)) (hP : IsStripWalk a b P)
    (Q : (latticeGraph 1).Walk (vtx a i₂) (vtx b j₁)) (hQ : IsStripWalk a b Q) :
    stripTime a b ω (vtx a i₁) (vtx b j₁) + stripTime a b ω (vtx a i₂) (vtx b j₂) ≤
      (walkCost ω P : ℝ≥0∞) + (walkCost ω Q : ℝ≥0∞) := by
  have hab : a ≤ b := (strip_start_columns_or_eq P hP).elim And.right
    (fun h => le_of_eq (congrArg Prod.fst h))
  obtain ⟨z, hzP, hzQ⟩ := exists_mem_support_of_crossing hi hj P Q
    (strip_columns_of_mem_support P hP ⟨hab, le_rfl⟩)
    (strip_columns_of_mem_support Q hQ ⟨hab, le_rfl⟩)
  classical
  have htakeP : IsStripWalk a b (P.takeUntil z hzP) :=
    fun d hd => hP d (P.darts_takeUntil_subset_darts hzP hd)
  have hdropP : IsStripWalk a b (P.dropUntil z hzP) :=
    fun d hd => hP d (P.darts_dropUntil_subset_darts hzP hd)
  have htakeQ : IsStripWalk a b (Q.takeUntil z hzQ) :=
    fun d hd => hQ d (Q.darts_takeUntil_subset_darts hzQ hd)
  have hdropQ : IsStripWalk a b (Q.dropUntil z hzQ) :=
    fun d hd => hQ d (Q.darts_dropUntil_subset_darts hzQ hd)
  calc
    _ ≤ (walkCost ω ((P.takeUntil z hzP).append (Q.dropUntil z hzQ)) : ℝ≥0∞) +
        (walkCost ω ((Q.takeUntil z hzQ).append (P.dropUntil z hzP)) : ℝ≥0∞) :=
      add_le_add (stripTime_le_walkCost a b ω _ (IsStripWalk.append htakeP hdropQ))
        (stripTime_le_walkCost a b ω _ (IsStripWalk.append htakeQ hdropP))
    _ = _ := by
      conv_rhs => rw [← P.take_spec hzP, ← Q.take_spec hzQ]
      simp only [walkCost_append, ENNReal.coe_add]
      ac_rfl

/-- **Strip Monge inequality** (aperture.tex l.604–606, "interchanging tails at an
intersection"). -/
theorem stripTime_add_stripTime_le_of_lt (a b : ℤ) (ω : Config 1) {i₁ i₂ j₁ j₂ : ℤ}
    (hi : i₁ < i₂) (hj : j₁ < j₂) :
    stripTime a b ω (vtx a i₁) (vtx b j₁) + stripTime a b ω (vtx a i₂) (vtx b j₂) ≤
      stripTime a b ω (vtx a i₁) (vtx b j₂) + stripTime a b ω (vtx a i₂) (vtx b j₁) :=
  ENNReal.le_iInf₂_add_iInf₂ (strip_le_add_crossing_costs a b ω hi hj)

end FPPLattice

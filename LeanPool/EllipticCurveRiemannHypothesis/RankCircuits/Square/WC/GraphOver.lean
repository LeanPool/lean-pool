/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Finite

/-! # Graphs of maps over a subobject -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Hom

open NSA Obj

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y Z : C.Obj} {s : Obs G}

/-- Graph restricted to a subspace of the domain. -/
def graphOver (f : X ⟶ₕ Y) (U : X.Sub) : (X ×ₕ Y).Sub := f.graph ⊓ U.prod ⊤

@[legal] theorem legal_graphOver : Legal (@graphOver G _ C) := by unfold graphOver; legal

@[simp] theorem mem_graphOver {f : X ⟶ₕ Y} {U : X.Sub} {z : (X ×ₕ Y).El s} :
    z ∈ₕ f.graphOver U ↔ z.fst ∈ₕ U ∧ f z.fst = z.snd := by
  simp only [graphOver, Sub.mem_inf, mem_graph, Sub.mem_prod, Sub.mem_top, and_true]; exact and_comm

variable (f : X ⟶ₕ Y) (U : X.Sub)

theorem graphOver_le : f.graphOver U ≤ f.graph := inf_le_left

@[simp] theorem graphOver_top : f.graphOver ⊤ = f.graph := by ext; simp

theorem graphOver_eq_image :
    f.graphOver U = ((id X).pair f).image U := by
  ext
  simp [hx_mem, El.ext_iff]

@[simp] theorem fst_image_graphOver :
    (fst X Y).image (f.graphOver U) = U := by ext; simp [hx_mem,El.exists_pair]

@[simp] theorem snd_image_graphOver :
    (snd X Y).image (f.graphOver U) = f.image U := by ext; simp [hx_mem,El.exists_pair]

@[simp] theorem dim_graphOver : (f.graphOver U).dim = U.dim := by
  refine le_antisymm ?_ ?_
  · rw [graphOver_eq_image]; exact dim_image_le _ _
  · simpa using dim_image_le (fst X Y) (f.graphOver U)

theorem graphOver_comp (g : Y ⟶ₕ Z) :
    (g.comp f).graphOver U = ((id X).prod g).image (f.graphOver U) := by
  ext; simp [hx_mem,El.exists_pair,El.ext_iff]

theorem graph_comp_eq_image (g : Y ⟶ₕ Z) :
    (g.comp f).graph = ((id X).prod g).image f.graph := by
  simpa using f.graphOver_comp ⊤ g

end OAI.NumberTheory.RankCircuits.HX.Hom

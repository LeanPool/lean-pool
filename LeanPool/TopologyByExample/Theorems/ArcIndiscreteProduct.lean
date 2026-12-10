/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ArcConnectedness
public import LeanPool.TopologyByExample.Theorems.ChartCardinality
public import Mathlib.Analysis.Real.Cardinality

/-!
# Injective paths using a large indiscrete factor

A path in the first factor can be made injective by giving its interior points distinct
labels in an indiscrete second factor. A real injection supplies enough labels avoiding
the prescribed endpoints.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample

variable {X Y : Type*}

private theorem exists_interval_embedding_avoiding (e : ℝ ↪ Y) (i j : Y) :
    ∃ f : unitInterval ↪ Y, (∀ t, f t ≠ i) ∧ ∀ t, f t ≠ j := by
  let r := max (Function.invFun e i) (Function.invFun e j) + 1
  let f : unitInterval ↪ Y :=
    ⟨fun t ↦ e ((t : ℝ) + r), fun _ _ h ↦ Subtype.ext (add_right_cancel (e.injective h))⟩
  refine ⟨f, ?_, ?_⟩
  · intro t h
    have he := congrArg (Function.invFun e) h
    change Function.invFun e (e ((t : ℝ) + r)) = Function.invFun e i at he
    rw [Function.leftInverse_invFun e.injective] at he
    have := le_max_left (Function.invFun e i) (Function.invFun e j)
    have := t.property.1
    dsimp [r] at he
    linarith
  · intro t h
    have he := congrArg (Function.invFun e) h
    change Function.invFun e (e ((t : ℝ) + r)) = Function.invFun e j at he
    rw [Function.leftInverse_invFun e.injective] at he
    have := le_max_right (Function.invFun e i) (Function.invFun e j)
    have := t.property.1
    dsimp [r] at he
    linarith

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- A path becomes injective after adding labels from an indiscrete factor containing
an injection of the reals, provided its prescribed product endpoints are distinct. -/
theorem Path.exists_injective_prod_indiscrete [IndiscreteTopology Y]
    {x y : X} (p : Path x y) (e : ℝ ↪ Y) (i j : Y) (hne : (x, i) ≠ (y, j)) :
    ∃ q : Path (x, i) (y, j), Function.Injective q := by
  classical
  obtain ⟨f, hfi, hfj⟩ := exists_interval_embedding_avoiding e i j
  let q : Path i j :=
    { toFun := fun t ↦ if t = 0 then i else if t = 1 then j else f t
      continuous_toFun := continuous_of_indiscreteTopology
      source' := by simp
      target' := by simp }
  refine ⟨p.prod q, ?_⟩
  intro s t h
  have hfst : p s = p t := congrArg Prod.fst h
  have hsnd : q s = q t := congrArg Prod.snd h
  by_cases hs₀ : s = 0
  · subst s
    by_cases ht₀ : t = 0
    · exact ht₀.symm
    by_cases ht₁ : t = 1
    · subst t
      exact (hne (Prod.ext (by simpa using hfst) (by simpa [q] using hsnd))).elim
    · exact (hfi t (by simpa [q, ht₀, ht₁] using hsnd.symm)).elim
  by_cases hs₁ : s = 1
  · subst s
    by_cases ht₀ : t = 0
    · subst t
      exact (hne (Prod.ext (by simpa using hfst.symm) (by simpa [q] using hsnd.symm))).elim
    by_cases ht₁ : t = 1
    · exact ht₁.symm
    · exact (hfj t (by simpa [q, ht₀, ht₁] using hsnd.symm)).elim
  by_cases ht₀ : t = 0
  · subst t
    exact (hfi s (by simpa [q, hs₀, hs₁] using hsnd)).elim
  by_cases ht₁ : t = 1
  · subst t
    exact (hfj s (by simpa [q, hs₀, hs₁] using hsnd)).elim
  exact f.injective (by simpa [q, hs₀, hs₁, ht₀, ht₁] using hsnd)

/-- A path-connected space times an indiscrete space containing an injection of the reals
is arc connected, with the empty space allowed. -/
theorem arcConnectedSpace_prod_indiscrete_of_real_embedding [PathPreconnectedSpace X]
    [IndiscreteTopology Y] (e : ℝ ↪ Y) : ArcConnectedSpace (X × Y) := by
  refine ⟨fun ⟨x, i⟩ ⟨y, j⟩ hne ↦ ?_⟩
  obtain ⟨p⟩ := PathPreconnectedSpace.joined x y
  exact Path.exists_injective_prod_indiscrete p e i j hne

/-- A path-connected space times an indiscrete space of cardinality at least continuum
is arc connected, with the empty space allowed. -/
theorem arcConnectedSpace_prod_indiscrete_of_not_small [PathPreconnectedSpace X]
    [IndiscreteTopology Y] (hY : ¬CardinalityLessThanContinuum Y) :
    ArcConnectedSpace (X × Y) := by
  have hcard : Cardinal.continuum ≤ Cardinal.mk Y := not_lt.mp hY
  have he : Nonempty (ℝ ↪ Y) := Cardinal.lift_mk_le'.mp (by
    simpa only [Cardinal.mk_real, Cardinal.lift_continuum, Cardinal.lift_id'] using hcard)
  exact arcConnectedSpace_prod_indiscrete_of_real_embedding he.some

/-- An indiscrete space of cardinality at least continuum times a path-connected space
is arc connected, with the empty space allowed. -/
theorem arcConnectedSpace_indiscrete_prod_of_not_small [PathPreconnectedSpace X]
    [IndiscreteTopology Y] (hY : ¬CardinalityLessThanContinuum Y) :
    ArcConnectedSpace (Y × X) :=
  (Homeomorph.arcConnectedSpace_iff (Homeomorph.prodComm Y X)).mpr
    (arcConnectedSpace_prod_indiscrete_of_not_small hY)

end TopologyByExample

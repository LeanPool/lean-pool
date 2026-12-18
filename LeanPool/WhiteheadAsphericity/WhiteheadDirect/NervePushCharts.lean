/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NervePush
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NerveCharts

/-!
# Colouring preserves barycentric charts

A coordinate concentrated at a vertex goes to the same coordinate
at its colour. Finite sums therefore preserve both the oriented
edge parameter and the coordinates of the entire triangle.
-/

@[expose] public section

open Set OAI.EilenbergGanea.CWCover
open scoped unitInterval
namespace WhiteheadDirect.Nerve.Coloring

variable {X Y : Type*} {A B : Type} [Fintype A] [Fintype B] [LinearOrder B]
    {V : A → Set X} {U : B → Set Y} {φ : A → B} (C : Coloring V U φ)

private theorem add_weight (p : Prop) [Decidable p] (x y : ℝ) :
    (if p then x + y else 0) = (if p then x else 0) + (if p then y else 0) := by
  split <;> simp

omit [Fintype B] in
open scoped Classical in
private theorem single_weight (φ : A → B) (a : A) (b : B) (r : ℝ) :
    (∑ i, if φ i = b then (if i = a then r else 0) else 0) =
      if b = φ a then r else 0 := by
  rw [Finset.sum_eq_single a]
  · simp [eq_comm]
  · intro j _ hj
    simp [hj]
  · simp

theorem push_vertex (ne : ∀ i, (V i).Nonempty) (neU : ∀ j, (U j).Nonempty) (i : A) :
    C.push (vertex V ne i) = vertex U neU (φ i) := by
  classical
  apply Subtype.ext
  funext b
  simp only [C.push_val, vertex_val, single_weight]

theorem push_line (e : Edge V φ) (t : I) :
    C.push (line e t) = line (C.edge e) t := by
  classical
  apply Subtype.ext
  funext b
  simp only [C.push_val, line_val, add_weight, Finset.sum_add_distrib, single_weight]
  rfl

theorem push_tri (a : Face V φ) (z : Disk 2) :
    C.push (tri a z) = tri (C.face a) z := by
  classical
  apply Subtype.ext
  funext b
  simp only [C.push_val, tri_val, add_weight, Finset.sum_add_distrib, single_weight]
  rfl

end WhiteheadDirect.Nerve.Coloring

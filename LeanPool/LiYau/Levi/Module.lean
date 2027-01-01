/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Levi.Quotient

/-! # Cocycles of linear splittings between representations -/

@[expose] public section

open Set Filter Topology NormedSpace
namespace LiYau.Levi
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
local notation "Op" => E →L[ℝ] E

variable {S T : Submodule ℝ E} {p : E →L[ℝ] F} {s : F →L[ℝ] E}
variable {A : G →L[ℝ] E →L[ℝ] E} {L : E →L[ℝ] E →L[ℝ] E}
open LiYau.Rotation

variable {B : G →L[ℝ] G →L[ℝ] G} {M : G →L[ℝ] F →L[ℝ] F}
open ContinuousLinearMap

/-- The induced action on a space of continuous linear maps. -/
def linearHom (A : G →L[ℝ] E →L[ℝ] E) (M : G →L[ℝ] F →L[ℝ] F) :
    G →L[ℝ] (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
  (compL ℝ E F F).comp M - (compL ℝ E E F).flip.comp A

/-- The commutator error of a proposed intertwining map. -/
def offDiag (A : G →L[ℝ] E →L[ℝ] E) (M : G →L[ℝ] F →L[ℝ] F) (s : F →L[ℝ] E) :
    G →L[ℝ] F →L[ℝ] E :=
  ((compL ℝ F E E).flip s).comp A - (compL ℝ F F E s).comp M

omit [FiniteDimensional ℝ G] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem linearHom_apply (x : G) (f : E →L[ℝ] F) (v : E) :
    linearHom A M x f v = M x (f v) - f (A x v) := rfl

theorem offDiag_apply (x : G) (v : F) : offDiag A M s x v = A x (s v) - s (M x v) := rfl

theorem Rep.linear (a : Rep B A) (b : Rep B M) : Rep B (linearHom A M) := by
  intro x y f
  ext v
  change linearHom A M (B x y) f v = linearHom A M x (linearHom A M y f) v -
    linearHom A M y (linearHom A M x f) v
  simp only [linearHom_apply,a x y,b x y,map_sub]
  abel

theorem Rep.off (a : Rep B A) (b : Rep B M) (s : F →L[ℝ] E) (x y : G) (v : F) :
    offDiag A M s (B x y) v =
    A x (offDiag A M s y v) - offDiag A M s y (M x v) -
    (A y (offDiag A M s x v) - offDiag A M s x (M y v)) := by
  simp only [offDiag_apply,a x y,b x y,map_sub]
  abel

theorem Rep.slice (a : Rep B A) (b : Block A S T) (h : Slice S T p s) :
    Rep B (action A p s) := by
  intro x y v
  change p (A (B x y) (s v)) = action A p s x (p (A y (s v))) -
    action A p s y (p (A x (s v)))
  rw [h.project (b.lower x) (b.upper _ _ (h.into _)),
    h.project (b.lower y) (b.upper _ _ (h.into _)),a x y,map_sub]

theorem Slice.off_mem (h : Slice S T p s) (b : Block A S T) (x : G) (v : F) :
    offDiag A (action A p s) s x v ∈ T := h.error _ (b.upper _ _ (h.into v))

end
end LiYau.Levi

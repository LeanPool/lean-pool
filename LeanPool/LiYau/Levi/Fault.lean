/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Levi.Block

/-! # The bracket defect of a linear lift as an alternating two-cocycle -/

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

variable {B : G →L[ℝ] G →L[ℝ] G} {f : G →L[ℝ] E}
variable (sk : ∀ x y, L x y = -L y x) (jac : ∀ x, Rotation.Derivation L (L x))
  (h : CompactType B) (a : Block L S T) (b : Slice S T p s)
  (ab : ∀ v ∈ S, ∀ w ∈ S, L v w ∈ T)

/-- The bracket of lifted elements minus the lift of their bracket. -/
def fault (B : G →L[ℝ] G →L[ℝ] G) (L : E →L[ℝ] E →L[ℝ] E) (f : G →L[ℝ] E) :
    G →L[ℝ] G →L[ℝ] E :=
  ((ContinuousLinearMap.compL ℝ G E E).flip f).comp (L.comp f) -
    (ContinuousLinearMap.compL ℝ G G E f).comp B

/-- The bracket defect of the lift takes values in S. -/
def Lift (B : G →L[ℝ] G →L[ℝ] G) (L : E →L[ℝ] E →L[ℝ] E) (f : G →L[ℝ] E)
    (S : Submodule ℝ E) := ∀ x y, fault B L f x y ∈ S

/-- Project the bracket defect of a lift into the auxiliary space F. -/
def defect (B : G →L[ℝ] G →L[ℝ] G) (L : E →L[ℝ] E →L[ℝ] E) (f : G →L[ℝ] E)
    (p : E →L[ℝ] F) : G →L[ℝ] G →L[ℝ] F :=
  (ContinuousLinearMap.compL ℝ G E F p).comp (fault B L f)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

theorem fault_apply (x y : G) : fault B L f x y = L (f x) (f y) - f (B x y) := rfl
theorem defect_apply (x y : G) : defect B L f p x y = p (fault B L f x y) := rfl

variable (l : Lift B L f S)
include jac a b l

include ab in
theorem lift_rep : Rep B (action (L.comp f) p s) := by
  intro x y w
  have t (x : G) {v : E} (j : v ∈ S) :
      action (L.comp f) p s x (p v) = p (L (f x) v) :=
    b.project (A:=L.comp f) (x:=x) (a.lower _) j
  change p (L (f (B x y)) (s w)) =
    action (L.comp f) p s x (p (L (f y) (s w))) - action (L.comp f) p s y (p (L (f x) (s w)))
  rw [t x (a.upper _ _ (b.into w)),t y (a.upper _ _ (b.into w)),jac _ _ _,map_add,
    add_sub_cancel_right]
  symm
  apply b.eq
  have m := ab _ (l x y) _ (b.into w)
  rw [fault_apply,map_sub] at m
  exact m

include sk h in
theorem fault_two : Two B (action (L.comp f) p s) (defect B L f p) := by
  constructor
  · intro x y
    rw [defect_apply,defect_apply,fault_apply,fault_apply,h.skew x y,sk (f x) (f y),
      map_neg,map_sub,map_neg,map_neg,map_sub]
    abel
  intro x
  ext y z
  have t (u v w : G) : action (L.comp f) p s u (defect B L f p v w) =
      p (L (f u) (fault B L f v w)) :=
    b.project (A:=L.comp f) (x:=u) (a.lower _) (l _ _)
  rw [hom_two,delta_apply,t,t,t]
  simp only [defect_apply,fault_apply,map_sub,jac (f x) (f y) (f z),
    h.jacobi x y z,map_add,sk (f z) (L (f x) (f y)),sk (f z) (f (B x y)),map_neg]
  abel

end
end LiYau.Levi

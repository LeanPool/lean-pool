/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Levi.Second

/-! # Concrete linear models for successive subquotients -/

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

/-- A section of the quotient map representing the chosen subquotient. -/
structure Slice (S T : Submodule ℝ E) (p : E →L[ℝ] F) (s : F →L[ℝ] E) : Prop where
  le : T ≤ S
  into : ∀ v, s v ∈ S
  cancel : ∀ v, p (s v) = v
  error : ∀ v ∈ S, v - s (p v) ∈ T
  kills : ∀ v ∈ T, p v = 0

theorem slice (e : T ≤ S) :
    ∃ (D : Submodule ℝ E) (p : E →L[ℝ] D), Slice S T p D.subtypeL := by
  obtain ⟨U,u⟩ := T.exists_isCompl
  let D := S ⊓ U
  obtain ⟨V,v⟩ := D.exists_isCompl
  let q := U.projectionOnto T u.symm
  let r := D.projectionOnto V v
  let p := (r.comp (U.subtype.comp q)).toContinuousLinearMap
  have k (x) (i : x ∈ T) : p x = 0 := by
    have j : q x = 0 := Submodule.projectionOnto_apply_right u.symm ⟨x,i⟩
    change r (U.subtype (q x)) = _
    rw [j,map_zero,map_zero]
  have c (x : D) : p x = x := by
    have j : q x = (⟨x,x.property.2⟩ : U) :=
      Submodule.projectionOnto_apply_left u.symm ⟨x,x.property.2⟩
    change r (U.subtype (q x)) = _
    rw [j]
    exact Submodule.projectionOnto_apply_left v x
  refine ⟨D,p,e,fun x => x.property.1,c,fun w j => ?_,k⟩
  obtain ⟨x,i,y,l,b⟩ := Submodule.mem_sup.mp (show w ∈ T ⊔ U by rw [u.sup_eq_top];trivial)
  have a : y ∈ D := ⟨by have r := S.sub_mem j (e i);rw [← b,add_sub_cancel_left] at r;exact r,l⟩
  have d : p y = ⟨y,a⟩ := c ⟨y,a⟩
  rw [← b,map_add,k _ i,zero_add,d]
  change x+y-y ∈ T
  simpa using i

open ContinuousLinearMap

/-- Transport the induced action to the chosen slice. -/
def action (A : G →L[ℝ] E →L[ℝ] E) (p : E →L[ℝ] F) (s : F →L[ℝ] E) :
    G →L[ℝ] F →L[ℝ] F :=
  (compL ℝ F E F p).comp (((compL ℝ F E E).flip s).comp A)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

theorem action_apply (x : G) (v : F) : action A p s x v = p (A x (s v)) := rfl

theorem Slice.eq (h : Slice S T p s) {v w : E} (j : v - w ∈ T) : p v = p w :=
  sub_eq_zero.mp (by rw [← map_sub];exact h.kills _ j)

theorem Slice.project (h : Slice S T p s) {x : G} (b : Preserves (A x) T)
    {w : E} (j : w ∈ S) : action A p s x (p w) = p (A x w) := by
  rw [action_apply]
  symm
  apply h.eq
  rw [← map_sub]
  exact b _ (h.error w j)

theorem Slice.ker (h : Slice S T p s) {w : E} (j : w ∈ S) (z : p w = 0) : w ∈ T := by
  simpa [z] using h.error w j

end
end LiYau.Levi

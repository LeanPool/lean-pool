/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Rotation.Modification

/-! # Jacobi and nilpotence for the modified bracket -/

@[expose] public section

open Set Filter Topology NormedSpace
namespace LiYau
noncomputable section
namespace Rotation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Op" => E →L[ℝ] E
variable {A D S : E →L[ℝ] E} {U W : Submodule ℝ E}

variable {L R : E →L[ℝ] E →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
theorem Modification.jacobi (h : Modification L R U W)
    (s : ∀ v w, L v w = -L w v) (a : ∀ v, Derivation L (L v)) (v : E) :
    Derivation (shadow L R) (shadow L R v) := by
  intro x y
  have c (z w u : E) : R z (R w u) = R w (R z u) := DFunLike.congr_fun (h.commute z w).eq u
  have e (z w : E) : R (shadow L R z w) = 0 := h.kills _ (h.range z w)
  rw [shadow_apply _ _ v,shadow_apply _ _ (shadow L R v x),
    shadow_apply _ _ x (shadow L R v y),e,e,e]
  simp only [shadow_apply,map_add,map_sub]
  rw [a v x y,h.deriv v x y,h.deriv y v x,h.deriv x v y,
    c v x y,c v y x,c y x v]
  simp only [s x (R y v)]
  simp
  abel

omit [FiniteDimensional ℝ E] in
theorem Modification.nil (h : Modification L R U W) (F : ℕ → Submodule ℝ E)
    {m : ℕ} (a : F 0 = ⊥) (b : F m = ⊤)
    (l : ∀ v : E, ∀ n : ℕ, ∀ w ∈ F (n+1), (L v - R v) w ∈ F n)
    (xs : List E) (p : xs.length = m+1) : (xs.map (shadow L R)).prod = 0 := by
  have z (ys : List E) (w : E) (i : w ∈ W) (j : w ∈ F ys.length) :
      (ys.map (shadow L R)).prod w = 0 := by
    induction ys using List.reverseRecOn generalizing w with
    | nil =>
      rw [List.length_nil,a] at j
      exact j
    | append_singleton ys v ih =>
      rw [List.length_append,List.length_singleton] at j
      rw [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton]
      exact ih (shadow L R v w) (h.range v w) (by rw [h.ideal _ i];exact l v _ w j)
  induction xs using List.reverseRecOn with
  | nil => simp at p
  | append_singleton xs v _ =>
    rw [List.length_append,List.length_singleton,Nat.succ.injEq] at p
    rw [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton]
    ext w
    exact z xs _ (h.range v w) (by rw [p,b];trivial)

end Rotation
end
end LiYau

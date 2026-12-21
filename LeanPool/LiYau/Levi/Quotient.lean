/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Levi.Projection
public import LeanPool.LiYau.Levi.Lift

/-! # Compact perfect quotients from surjective bracket maps -/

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

variable {q : E →L[ℝ] G} {Y : Submodule ℝ E}
theorem exp_map {M : E →L[ℝ] E} {D : F →L[ℝ] F} (e : ∀ x, D (p x) = p (M x))
    (v : E) (t : ℝ) : exp (t • D) (p v) = p (exp (t • M) v) := by
  have z := exp_unique (A:=D) (f:=fun r => p (exp (r • M) v)) (fun r => by
    rw [e]
    exact p.hasFDerivAt.comp_hasDerivAt r (exp_deriv M v r)) t
  simpa using! z.symm


omit [FiniteDimensional ℝ G] in
theorem Block.map_bound (a : Block L ⊤ Y) (k : ∀ v ∈ Y, q v = 0) :
    ∀ w, ∃ C, ∀ l, ‖q (word L l w)‖ ≤ C := by
  let : IsClosed (Y : Set E) := Y.isClosed_of_finiteDimensional
  let P := (Y.liftQ q.toLinearMap (show Y ≤ q.toLinearMap.ker from k)).toContinuousLinearMap
  intro w
  obtain ⟨C,c⟩ := a.bound w (by trivial)
  exact ⟨‖P‖ * C,fun l => (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (c l) (norm_nonneg _))⟩

theorem bounded_of_pointwise {ι : Type*} {M : ι → E →L[ℝ] E}
    (j : ∀ v, ∃ C, ∀ l, ‖word M l v‖ ≤ C) : Bounded M := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨C,c⟩ := banach_steinhaus j
  exact ⟨|C|+1,by positivity,fun l => (c l).trans (by linarith [le_abs_self C])⟩

theorem quotient_type (r : ∀ x, q (f x) = x)
    (j : ∀ x y, q (L x y) = B (q x) (q y)) (d : Perfect B)
    (k : ∀ w, ∃ C, ∀ l, ‖q (word L l w)‖ ≤ C)
    (sk : ∀ x y, L x y = -L y x) (jac : ∀ x, Rotation.Derivation L (L x)) :
    CompactType B := by
  have v : Function.Surjective q := fun x => ⟨f x,r x⟩
  refine ⟨?_,?_,?_,d⟩
  · intro x y
    obtain ⟨x,rfl⟩ := v x
    obtain ⟨y,rfl⟩ := v y
    rw [← j,← j,sk x y,map_neg]
  · intro x y z
    obtain ⟨x,rfl⟩ := v x
    obtain ⟨y,rfl⟩ := v y
    obtain ⟨z,rfl⟩ := v z
    simp only [← j,jac x y z,map_add]
  have e (l : List (ℝ × G)) (x) : word B l (q x) = q (word (L.comp f) l x) := by
    induction l with
    | nil => rfl
    | cons o l ih =>
      obtain ⟨t,i⟩ := o
      change exp (t • B i) (word B l (q x)) =
        q (exp (t • L (f i)) (word (L.comp f) l x))
      rw [ih]
      exact exp_map (fun y => by rw [j,r]) _ _
  apply bounded_of_pointwise
  intro w
  obtain ⟨x,rfl⟩ := v w
  obtain ⟨C,c⟩ := k x
  exact ⟨C,fun l => by rw [e,word_comp]; exact c _⟩

end
end LiYau.Levi

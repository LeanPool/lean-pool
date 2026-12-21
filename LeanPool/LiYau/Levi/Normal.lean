/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Levi.Central
public import LeanPool.LiYau.Rotation.Assemble

/-! # Replacing lifted compact directions by central directions in the model -/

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

variable {f : G →L[ℝ] E} {q : E →L[ℝ] G} {Y : Submodule ℝ E}
    {V : ℕ → Submodule ℝ E} {n : ℕ}
variable (d : Section L Y B q f) (z : Flag L Y V n)

variable {U : Submodule ℝ E}

/-- Project along the chosen lift by subtracting the lifted quotient value. -/
def normal (q : E →L[ℝ] G) (f : G →L[ℝ] E) : Op := 1 - f.comp q
/-- Restrict the bracket to the projected components of both arguments. -/
def model (L : E →L[ℝ] E →L[ℝ] E) (q : E →L[ℝ] G) (f : G →L[ℝ] E) :
    E →L[ℝ] E →L[ℝ] E := L.bilinearComp (normal q f) (normal q f)

omit [FiniteDimensional ℝ G] [FiniteDimensional ℝ E]

theorem normal_apply (x : E) : normal q f x = x - f (q x) := rfl
theorem model_apply (x y : E) : model L q f x y = L (normal q f x) (normal q f y) := rfl

theorem normal_fix {x : E} (i : q x = 0) : normal q f x = x := by simp [normal_apply,i]

include d

theorem normal_ker (x : E) : q (normal q f x) = 0 := by
  rw [normal_apply,map_sub,d.right,sub_self]

theorem normal_zero (x : G) : normal q f (f x) = 0 := by rw [normal_apply,d.right,sub_self]

theorem model_range (x y : E) : model L q f x y ∈ Y := d.radical _ (normal_ker d y) _

theorem model_ideal {x y : E} (i : x ∈ Y) (j : y ∈ Y) : model L q f x y = L x y := by
  rw [model_apply,normal_fix (d.kills _ i),normal_fix (d.kills _ j)]

theorem model_forget (x : G) : model L q f (f x) = 0 := by
  ext v
  rw [model_apply,normal_zero d]
  simp

include z

omit d in
theorem model_skew (x y : E) : model L q f x y = -model L q f y x := z.skew _ _

theorem model_jacobi (x : E) : Rotation.Derivation (model L q f) (model L q f x) := by
  intro y w
  have l (a b) : normal q f (L (normal q f a) (normal q f b)) =
      L (normal q f a) (normal q f b) := normal_fix (d.kills _ (model_range d _ _))
  simp only [model_apply,l]
  exact z.jacobi _ _ _

omit d in
theorem model_central {x : E} (i : x ∈ central L q f) : model L q f x = L x := by
  ext y
  rw [model_apply,normal_fix i.1,normal_apply,map_sub,z.skew x (f _),i.2,neg_zero,sub_zero]

theorem model_cartan {x : E} (i : normal q f x ∈ central L q f) :
    model L q f x = L (normal q f x) := by
  rw [← model_central z i]
  ext w
  rw [model_apply,model_apply,normal_fix (normal_ker d x)]


/-- Pull back the submodule U along the normal projection. -/
def enlarged (q : E →L[ℝ] G) (f : G →L[ℝ] E) (U : Submodule ℝ E) :=
  U.comap (normal q f).toLinearMap

omit z in
theorem enlarged_cover (k : ∀ x, q x = 0 → x ∈ U ⊔ Y) :
    enlarged q f U ⊔ Y = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨v,i,w,j,e⟩ := Submodule.mem_sup.mp (k _ (normal_ker d x))
  refine Submodule.mem_sup.mpr ⟨x-w,?_,w,j,sub_add_cancel _ _⟩
  change normal q f (x-w) ∈ U
  rw [map_sub,normal_fix (d.kills _ j),← e,add_sub_cancel_right]
  exact i

theorem enlarged_action (i : U ≤ central L q f)
    (k : ∀ v ∈ U, ∀ w ∈ U, ∃ m : ℕ, (L v ^ m) w = 0)
    {x y : E} (a : x ∈ enlarged q f U) (b : y ∈ enlarged q f U) :
    ∃ m : ℕ, (model L q f x^m) y = 0 := by
  obtain ⟨m,e⟩ := k (normal q f x) a (normal q f y) b
  refine ⟨m+1,?_⟩
  rw [pow_succ]
  change (model L q f x^m) (model L q f x y) = 0
  rw [model_apply,model_cartan d z (i a)]
  change (L (normal q f x)^m * L (normal q f x)) (normal q f y) = 0
  rw [← pow_succ,pow_succ']
  change L (normal q f x) ((L (normal q f x)^m) (normal q f y)) = 0
  rw [e,map_zero]

end
end LiYau.Levi

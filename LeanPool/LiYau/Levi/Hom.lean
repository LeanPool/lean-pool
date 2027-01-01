/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Levi.Action
public import LeanPool.LiYau.Rotation.Automorphism

/-! # Bounded actions on spaces of linear and multilinear maps -/

@[expose] public section

open Set Filter Topology NormedSpace
namespace LiYau.Levi
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
local notation "Op" => E →L[ℝ] E

variable {ι : Type*} {A : ι → E →L[ℝ] E} {B : ι → F →L[ℝ] F}
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
local instance : CompleteSpace F := FiniteDimensional.completeSpace ℝ F

open ContinuousLinearMap

/-- The induced action on continuous linear maps by difference of compositions. -/
def hom (A : ι → E →L[ℝ] E) (B : ι → F →L[ℝ] F) (i : ι) :
    (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
  compL ℝ E F F (B i) - (compL ℝ E E F).flip (A i)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem hom_apply (i : ι) (f : E →L[ℝ] F) (v : E) :
    hom A B i f v = B i (f v) - f (A i v) := rfl

private theorem op_ring (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] :
    IsTopologicalRing (Z →L[ℝ] Z) := inferInstance

local instance : IsTopologicalRing ((E →L[ℝ] F) →L[ℝ] E →L[ℝ] F) :=
  op_ring (E →L[ℝ] F)
theorem hom_exp (i : ι) (f : E →L[ℝ] F) (t : ℝ) :
    (exp (t • hom A B i) : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F) f = (exp (t
      • B i)).comp (f.comp (exp ((-t) • A i))) := by
  let g (t : ℝ) := (exp (t • B i)).comp (f.comp (exp (t • (-A i))))
  have d (s : ℝ) : HasDerivAt g (hom A B i (g s)) s := by
    have e := (hasDerivAt_exp_smul_const' (B i) s).clm_comp
      ((hasDerivAt_const s f).clm_comp (hasDerivAt_exp_smul_const (-A i) s))
    convert e using 1
    ext x
    rw [hom_apply]
    simp [g,mul_def,sub_eq_add_neg]
  have z := Rotation.exp_unique d t
  simpa [g,neg_smul] using! z.symm

theorem hom_word (l : List (ℝ × ι)) (f : E →L[ℝ] F) :
    word (hom A B) l f = (word B l).comp (f.comp (word A (rev l))) := by
  induction l with
  | nil => simp [rev];rfl
  | cons p l ih =>
    obtain ⟨t,i⟩ := p
    rw [word_cons,rev_cons,word_append,word_cons,word_cons,word_nil,mul_one]
    change exp (t • hom A B i) (word (hom A B) l f) = _
    rw [ih,hom_exp]
    rfl

theorem Bounded.hom (a : Bounded A) (b : Bounded B) : Bounded (Levi.hom A B) := by
  obtain ⟨C,p,h⟩ := a
  obtain ⟨D,q,k⟩ := b
  refine ⟨D*C,by positivity,fun l => opNorm_le_bound _ (by positivity) (fun f => ?_)⟩
  rw [hom_word]
  refine (opNorm_comp_le _ _).trans ?_
  rw [mul_assoc,mul_comm C]
  exact mul_le_mul (k _) ((opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))) (norm_nonneg _) q.le

end
end LiYau.Levi

/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import LeanPool.LiYau.Levi.Hom

/-! # A uniformly positive form invariant under all words of a bounded action -/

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

local notation "Form" => E →L[ℝ] E →L[ℝ] ℝ

theorem word_zero (l : List (ℝ × ι)) : word (fun _ : ι => (0:ℝ →L[ℝ] ℝ)) l = 1 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨t,i⟩ := p
    rw [word_cons,ih,smul_zero,exp_zero,one_mul]

/-- The induced operator action on the space of bilinear forms. -/
def forms (A : ι → E →L[ℝ] E) := hom A (hom A (fun _ => (0:ℝ →L[ℝ] ℝ)))

theorem form_word (l : List (ℝ × ι)) (P : Form) (x y : E) :
    word (forms A) l P x y = P (word A (rev l) x) (word A (rev l) y) := by
  unfold forms
  rw [hom_word,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    hom_word,word_zero]
  rfl

theorem dominated (b : Bounded A) :
    ∃ P : Form, ∀ l x, ‖x‖^2 ≤ P (word A l x) (word A l x) := by
  let T : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨C,c,k⟩ := b
  let D := C * ‖T.symm.toContinuousLinearMap‖
  refine ⟨D ^ 2 • (innerSL ℝ).bilinearComp T.toContinuousLinearMap T.toContinuousLinearMap,
    fun l x => ?_⟩
  have y : ‖x‖ ≤ D * ‖T (word A l x)‖ := by
    have e := (word A (rev l)).le_opNorm (word A l x)
    change ‖(word A (rev l) * word A l) x‖ ≤ _ at e
    rw [word_inv] at e
    have u := T.symm.toContinuousLinearMap.le_opNorm (T (word A l x))
    simp only [ContinuousLinearEquiv.coe_coe,T.symm_apply_apply] at u
    unfold D
    rw [mul_assoc]
    exact e.trans (mul_le_mul (k _) u (norm_nonneg _) c.le)
  change ‖x‖^2 ≤ D^2 * inner ℝ (T (word A l x)) (T (word A l x))
  rw [real_inner_self_eq_norm_sq,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) y _

theorem fixed_words (h : Bounded A) {D : Set E} (d : IsClosed D) (c : Convex ℝ D)
    (p : D.Nonempty) (k : ∀ l, MapsTo (word A l) D D) :
    ∃ x ∈ D, ∀ l, word A l x = x := by
  obtain ⟨x,g,b⟩ := h.fixedPoint d c p fun i t => by simpa using k [(t,i)]
  refine ⟨x,g,fun l => ?_⟩
  induction l with
  | nil => rfl
  | cons o l ih =>
    obtain ⟨t,i⟩ := o
    change exp (t • A i) (word A l x) = _
    rw [ih]
    exact sub_eq_zero.mp (Rotation.flow_fixed (U:=⊥) (D:=A i)
      (by simp [Rotation.Preserves]) (show A i x ∈ (⊥ : Submodule ℝ E) from b i) t)

theorem invariant_form (b : Bounded A) :
    ∃ P : Form, (∀ x, ‖x‖^2 ≤ P x x) ∧ ∀ l x y, P (word A l x) (word A l y) = P x y := by
  have z : Bounded (fun _ : ι => (0:ℝ →L[ℝ] ℝ)) :=
    ⟨1,one_pos,fun l => by rw [word_zero];simp⟩
  let D := {P : Form | ∀ l x, ‖x‖^2 ≤ P (word A l x) (word A l x)}
  have d : IsClosed D := by
    unfold D
    simp only [ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun x =>
      isClosed_le continuous_const (by fun_prop)
  have c : Convex ℝ D := by
    intro P p Q q a t i j e l x
    have y := add_le_add (mul_le_mul_of_nonneg_left (p l x) i) (mul_le_mul_of_nonneg_left (q l x) j)
    rw [← add_mul,e,one_mul] at y
    exact y
  have k (a) : MapsTo (word (forms A) a) D D := by
    intro P p l x
    rw [form_word]
    have w := p (rev a ++ l) x
    rw [word_append] at w
    exact w
  obtain ⟨P,p,u⟩ := fixed_words (show Bounded (forms A) from b.hom (b.hom z)) d c (dominated b) k
  refine ⟨P,p [],fun l x y => ?_⟩
  have e := form_word (A:=A) (rev l) P x y
  rwa [u,rev_rev,eq_comm] at e

end
end LiYau.Levi

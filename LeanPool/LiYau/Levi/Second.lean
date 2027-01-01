/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Levi.Boundary

/-! # The second Whitehead lemma by reduction to an invariant cocycle -/

@[expose] public section

open Set Filter Topology NormedSpace
namespace LiYau.Levi
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
local notation "Op" => E →L[ℝ] E

variable {L : E →L[ℝ] E →L[ℝ] E} {A : E →L[ℝ] F →L[ℝ] F}
local notation "Lin" => E →L[ℝ] F
local notation "Bil" => E →L[ℝ] E →L[ℝ] F


open ContinuousLinearMap

/-- The contragredient action on continuous linear maps into F. -/
def dual (L : E →L[ℝ] E →L[ℝ] E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    E →L[ℝ] (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
  -((compL ℝ E E F).flip.comp L)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem dual_apply (x : E) (f : Lin) (y : E) : dual L F x f y = - f (L x y) := rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem dual_rep (h : CompactType L) : Rep L (dual L F) := by
  intro x y f
  ext z
  change dual L F (L x y) f z = dual L F x (dual L F y f) z - dual L F y (dual L F x f) z
  simp only [dual_apply,h.rep x y z,map_sub]
  abel

theorem dual_bounded (h : CompactType L) : Bounded (dual L F) := by
  have b : Bounded (fun _ : E => (0:F →L[ℝ] F)) := by
    refine ⟨1,one_pos,fun l => ?_⟩
    have e : word (fun _ : E => (0:F →L[ℝ] F)) l = 1 := by
      induction l with
      | nil => rfl
      | cons p l ih =>
        obtain ⟨t,i⟩ := p
        rw [word_cons,ih,smul_zero,exp_zero,one_mul]
    rw [e]
    exact opNorm_le_bound _ one_pos.le (fun x => by rw [one_mul];exact le_rfl)
  have j : ⇑(dual L F) = hom L (fun _ : E => (0:F →L[ℝ] F)) := by
    funext x
    ext f y
    rw [hom_apply,dual_apply]
    simp
  rw [j]
  exact h.bounded.hom b

theorem invariant_two (h : CompactType L) {c : Bil} (e : Two L A c)
    (b : ∀ x, hom L (hom L A) x c = 0) : ∃ f, delta L A f = c := by
  have k (x y z) : A x (c y z) = c y (L x z) + c (L x y) z := by
    have p : hom L (hom L A) x c y z = 0 := by rw [b];rfl
    rw [hom_two] at p
    linear_combination (norm := abel) p
  have l (x y) : c (L x y) = dual L F x (c y) - dual L F y (c x) := by
    ext z
    have m : delta L A (c x) y z = 0 := by rw [← e.2,b];rfl
    rw [delta_apply,k,k,h.skew y x,h.skew z x,h.skew z y,map_neg,map_neg,map_neg] at m
    change c (L x y) z = dual L F x (c y) z - dual L F y (c x) z
    rw [dual_apply,dual_apply]
    simp only [neg_apply,e.1 (L x z) y] at m
    linear_combination (norm := abel) -m
  obtain ⟨g,i⟩ := first h (dual_rep h) (dual_bounded h) l
  let f := -g
  have m (x y) : c x y = f (L x y) := by rw [i];rfl
  have q (x : E) : (A x).comp f = f.comp (L x) := by
    apply h.perfect.ext
    intro y z
    simp only [comp_apply,h.jacobi x y z,map_add,← m,k,add_comm]
  refine ⟨f,?_⟩
  ext x y
  have j (v w : E) : A v (f w) = f (L v w) := DFunLike.congr_fun (q v) w
  rw [delta_apply,j,j,h.skew y x,map_neg,m]
  abel

theorem second (h : CompactType L) (a : Rep L A) (b : Bounded A)
    {c : Bil} (e : Two L A c) : ∃ f, delta L A f = c := by
  have k (x) : Rotation.Preserves (hom L (hom L A) x) (boundaries L A) := by
    rintro _ ⟨f,rfl⟩
    exact ⟨_,(delta_equivariant h a f x).symm⟩
  obtain ⟨d,⟨f,j⟩,s⟩ := (h.bounded.hom (h.bounded.hom b)).reduce
    (boundaries L A) k (x:=c) (fun x => ⟨_,(e.2 x).symm⟩)
  have w : Two L A d := (sub_add_cancel d c) ▸ (j ▸ e.add_delta h a f : Two L A (d-c+c))
  obtain ⟨g,u⟩ := invariant_two h w s
  have z := (boundaries L A).sub_mem (show d ∈ boundaries L A from ⟨g,u⟩)
    (show d-c ∈ boundaries L A from ⟨f,j⟩)
  rw [sub_sub_cancel] at z
  exact z

end
end LiYau.Levi

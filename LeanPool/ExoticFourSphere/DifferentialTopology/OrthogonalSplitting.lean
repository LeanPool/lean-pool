/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.DifferentialTopology.UnitSphere
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Splittings into orthogonal blocks for coordinates on spheres. -/

namespace ExoticFourSphere

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
noncomputable section
namespace DifferentialTopology

variable {E F G : Type}
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
 [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

variable {x : unitSphere E} {v : F} {w : G}

/-- Orthogonal splitting into two blocks, used with the *ordinary*
(non-Pythagorean) product as target. -/
structure OrthogonalSplit (E F G : Type)
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
 [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] where
 /-- Equiv of `OrthogonalSplit`, of type `E ≃L[ℝ] F × G`. -/
 equiv : E ≃L[ℝ] F × G
 normSq (x : E) : ‖(equiv x).1‖ ^ 2 + ‖(equiv x).2‖ ^ 2  = ‖x‖ ^ 2

/--
The linear isometry of dim is
`(stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ F) (finCongr d)`.
-/
def linearIsometryOfDim (d : finrank ℝ E = finrank ℝ F) : E ≃ₗᵢ[ℝ] F :=
 (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ F) (finCongr d)

/-- Build an orthogonal splitting from the sum of the two target dimensions. -/
def splitOfDim (d : finrank ℝ E = finrank ℝ F + finrank ℝ G) : OrthogonalSplit E F G :=
 let L := WithLp.prodContinuousLinearEquiv 2 ℝ F G
 let I := linearIsometryOfDim (d.trans (L.toLinearEquiv.finrank_eq.trans finrank_prod).symm)
 {equiv := I.toContinuousLinearEquiv.trans L
  normSq x := by
    change ‖(I x).fst‖ ^ 2 + ‖(I x).snd‖ ^ 2  = ‖x‖ ^ 2
    rw [← WithLp.prod_norm_sq_eq_of_L2, I.norm_map]}

namespace OrthogonalSplit

variable (p : OrthogonalSplit E F G)

include p in
lemma same : finrank ℝ E = finrank ℝ F + finrank ℝ G :=
 p.equiv.toLinearEquiv.finrank_eq.trans finrank_prod

lemma norm_sq_symm (u : F × G) : ‖p.equiv.symm u‖ ^ 2  = ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 := by
 rw [← p.normSq, p.equiv.apply_symm_apply]

lemma unit (x : unitSphere E) :
    ‖(p.equiv x.val).1‖ ^ 2 + ‖(p.equiv x.val).2‖ ^ 2 = 1 := by rw [p.normSq, x.unit, one_pow]

lemma mem_unitSphere {u : F × G} (h : ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 = 1) :
    p.equiv.symm u ∈ sphere (0 : E) 1 := by
 rw [mem_sphere_zero_iff_norm]
 have e := (p.norm_sq_symm u).trans h
 nlinarith [norm_nonneg (p.equiv.symm u)]

lemma eq_of_split_eq (x y : unitSphere E) (e : p.equiv x.val = p.equiv y.val) :
    x = y := Subtype.ext (p.equiv.injective e)

/-- Exchange the two factors of an orthogonal splitting. -/
def swap : OrthogonalSplit E G F :=
 ⟨p.equiv.trans (.prodComm ℝ F G), fun x => add_comm ..|>.trans (p.normSq x)⟩

/-- Negate the second factor of the orthogonal splitting. -/
def reflect : OrthogonalSplit E F G :=
 ⟨p.equiv.trans ((ContinuousLinearEquiv.refl ℝ F).prodCongr (ContinuousLinearEquiv.neg ℝ)), by
   intro x
   change ‖(p.equiv x).1‖ ^ 2 + ‖-(p.equiv x).2‖ ^ 2  = ‖x‖ ^ 2
   rw [norm_neg, p.normSq]⟩

@[simp] lemma lin_swap (x : E) : p.swap.equiv x = (p.equiv x).swap := rfl
@[simp] lemma lin_swap_symm (x : G × F) : p.swap.equiv.symm x = p.equiv.symm x.swap := rfl
@[simp] lemma lin_reflect (x : E) : p.reflect.equiv x = ((p.equiv x).1,-(p.equiv x).2) := rfl
@[simp] lemma lin_reflect_symm (x : F × G) : p.reflect.equiv.symm x = p.equiv.symm (x.1,-x.2) := rfl

@[ext] lemma ext (p q : OrthogonalSplit E F G) (e : ∀ x, p.equiv x = q.equiv x) : p = q := by
 have := DFunLike.ext _ _ e
 cases p; cases q; congr 1

@[simp] lemma swap_swap : p.swap.swap = p := ext _ _ (fun _ => rfl)
@[simp] lemma reflect_reflect : p.reflect.reflect = p := ext _ _ <|by intro x; simp

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]

/-- Precompose an orthogonal splitting with a linear isometry. -/
def pullback (t : D ≃ₗᵢ[ℝ] E) : OrthogonalSplit D F G :=
 ⟨t.toContinuousLinearEquiv.trans p.equiv,
  fun x => (p.normSq _).trans (congrArg (·^2) (t.norm_map x))⟩
@[simp] lemma lin_pullback (t : D ≃ₗᵢ[ℝ] E) (x : D) : (p.pullback t).equiv x = p.equiv (t x):=rfl
@[simp] lemma lin_pullback_symm (t : D ≃ₗᵢ[ℝ] E) (u : F × G) :
    (p.pullback t).equiv.symm u = t.symm (p.equiv.symm u) := rfl
lemma diff_norm (q : OrthogonalSplit D F G) (x : E) :
    ‖q.equiv.symm (p.equiv x)‖ = ‖x‖ := by
 nlinarith [norm_nonneg x, norm_nonneg (q.equiv.symm (p.equiv x)),
  (q.norm_sq_symm _).trans (p.normSq x)]

/-- The transition used in `OrthogonalSplit`, with type `E ≃ₗᵢ[ℝ] D`. -/
def transition (q : OrthogonalSplit D F G) : E ≃ₗᵢ[ℝ] D :=
 ⟨(p.equiv.trans q.equiv.symm).toLinearEquiv, p.diff_norm q⟩

end OrthogonalSplit

@[fun_prop] lemma SmoothAt.orth (t : E ≃ₗᵢ[ℝ] F) (x : E) :
    SmoothAt t x := SmoothAt.iso (t.toContinuousLinearEquiv) _
@[tangent_differential] lemma SmoothAt.orth.differentialRule (t : E ≃ₗᵢ[ℝ] F) (x u : E) :
    differential t x u = t u := differential_apply_iso (t.toContinuousLinearEquiv) x u

/-- Restrict a linear isometry to the unit spheres. -/
def sphereIsometry (t : E ≃ₗᵢ[ℝ] F) (x : unitSphere E) : unitSphere F :=
 ⟨t x, mem_sphere_zero_iff_norm.mpr ((t.norm_map _).trans x.unit)⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
@[simp] lemma sphereIsometry_val (t : E ≃ₗᵢ[ℝ] F) (x : unitSphere E) : (sphereIsometry t x).val = t
  x.val:=rfl

@[fun_prop] lemma smoothAt_sphereIsometry (t : E ≃ₗᵢ[ℝ] F) (x : unitSphere E)
  : SmoothAt (sphereIsometry t) x :=
 SmoothAt.of_embed (show SmoothAt (fun x => t x.val) x from by fun_prop)

@[tangent_differential] lemma smoothAt_sphereIsometry.differentialRule (t : E ≃ₗᵢ[ℝ] F)
  (x : unitSphere E) (v : E) :
    differential (sphereIsometry t) x v = t (tangentProjection x v) := by
 rw [←differential_comp_embed]
 exact (differential_apply_app (.sphere_inclusion x) (.orth t x.val) v).trans
   (SmoothAt.orth.differentialRule ..)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
@[simp] lemma sphereIsometry_symm (t : E ≃ₗᵢ[ℝ] F) (x : unitSphere E) : sphereIsometry t.symm
  (sphereIsometry t x) = x :=
 Subtype.ext (t.symm_apply_apply _)
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
@[simp] lemma symm_sphereIsometry (t : E ≃ₗᵢ[ℝ] F) (x : unitSphere F) : sphereIsometry t
  (sphereIsometry t.symm x) = x :=
 Subtype.ext (t.apply_symm_apply _)

lemma inverseGerms_sphereIsometry (t : E ≃ₗᵢ[ℝ] F) (x : unitSphere E) :
    InverseGerms (sphereIsometry t) (sphereIsometry t.symm) x :=
 ⟨⟨smoothAt_sphereIsometry t x, smoothAt_sphereIsometry _ _, Eventually.of_forall
   (sphereIsometry_symm t)⟩, Eventually.of_forall (symm_sphereIsometry t)⟩
omit [FiniteDimensional ℝ E] in
lemma sphereIsometry_point (x y : unitSphere E) : ∃ t : E ≃ₗᵢ[ℝ] E, sphereIsometry t x = y:= by
 exact ⟨_, Subtype.ext (Submodule.reflection_sub (x.unit.trans y.unit.symm))⟩

end DifferentialTopology

end

end

end ExoticFourSphere

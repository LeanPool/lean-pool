/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.Manifold
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.AG.Frame
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.AG.Coeff
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Affine

/-! # Points with finite affine coordinates -/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open CategoryTheory AG AG.Space C11EC

variable {A B : Type} [CommRing A] [Algebra KB A] [CommRing B] [Algebra KB B]

section
variable (u : Spec KB A ⟶ M)

/-- Every point pulled back along `u` has invertible `z` coordinate, so `u` avoids the point at
infinity. -/
@[expose] def FiniteXY : Prop := ∀ ⦃R⦄ (p : Spec KB A R), IsUnit (u p).z

/-- The affine `x`-coordinate of the curve point given by `u`. -/
@[expose] def xcoord : A := Spec.coeff (u.comap (Curve.aux.sx KB))

/-- The affine `y`-coordinate of the curve point given by `u`. -/
@[expose] def ycoord : A := Spec.coeff (u.comap (Curve.aux.sy KB))

end

namespace FiniteXY

variable {u v : Spec KB A ⟶ M}

theorem map (h : FiniteXY u) (φ : A →ₐ[KB] B) : FiniteXY (Spec.map φ ≫ u) :=
  fun _ p => h (Spec.map φ p)

theorem pull_theta (h : FiniteXY u) : theta.pull u = 0 :=
  Curve.theta_of_affine u (fun p => h p)

theorem comap_sz (h : FiniteXY u) : u.comap (Curve.aux.sz KB) = 1 :=
  Fn.ext _ _ fun p => (u p).z_eq_one (h p)

theorem comap_kum1 (h : FiniteXY u) : u.comap (kum 1) = 1 := by
  change u.comap (_ ^ 2) = _
  rw [map_pow, h.comap_sz, one_pow]

theorem sx_reg (h : FiniteXY u) :
    u.comap (Curve.aux.sx KB) ∈ (Spec KB A).Reg := by
  have g := (2 • theta).comap_mem u (Curve.aux.sx_mem KB)
  rwa [Line.pull_nsmul, h.pull_theta, smul_zero, Line.mem_zero] at g

theorem coord_x (h : FiniteXY u) :
    Spec.coord KB A (xcoord u) = u.comap (Curve.aux.sx KB) :=
  Spec.coord_coeff h.sx_reg

theorem eval_x (h : FiniteXY u) {R} (p : Spec KB A R) :
    p (xcoord u) = (u p).x :=
  Spec.eval_coeff h.sx_reg p

theorem map_x (h : FiniteXY u) (φ : A →ₐ[KB] B) :
    xcoord (Spec.map φ ≫ u) = φ (xcoord u) :=
  Spec.coord_injective KB B (Fn.ext _ _ fun p =>
    ((h.map φ).eval_x p).trans (h.eval_x (Spec.map φ p)).symm)

theorem sy_reg (h : FiniteXY u) :
    u.comap (Curve.aux.sy KB) ∈ (Spec KB A).Reg := by
  have g := (3 • theta).comap_mem u (Curve.aux.sy_mem KB)
  rwa [Line.pull_nsmul, h.pull_theta, smul_zero, Line.mem_zero] at g

theorem coord_y (h : FiniteXY u) :
    Spec.coord KB A (ycoord u) = u.comap (Curve.aux.sy KB) :=
  Spec.coord_coeff h.sy_reg

theorem eval_y (h : FiniteXY u) {R} (p : Spec KB A R) :
    p (ycoord u) = (u p).y :=
  Spec.eval_coeff h.sy_reg p

theorem map_y (h : FiniteXY u) (φ : A →ₐ[KB] B) :
    ycoord (Spec.map φ ≫ u) = φ (ycoord u) :=
  Spec.coord_injective KB B (Fn.ext _ _ fun p =>
    ((h.map φ).eval_y p).trans (h.eval_y (Spec.map φ p)).symm)

theorem on (h : FiniteXY u) : Curve.aux.On (xcoord u) (ycoord u) := by
  apply Spec.coord_injective KB A
  refine Fn.ext _ _ fun p => ?_
  change p (_ ^ 2) = p (_ + _)
  rw [map_pow, map_add, map_add, map_pow, map_mul, map_intCast, map_intCast, h.eval_x, h.eval_y]
  exact (u p).on (h p)

theorem ext (h : FiniteXY u) (g : FiniteXY v) (hx : xcoord u = xcoord v)
    (hy : ycoord u = ycoord v) : u = v := by
  refine Hom.ext _ _ fun p => ?_
  ext
  · rw [← h.eval_x, ← g.eval_x, hx]
  · rw [← h.eval_y, ← g.eval_y, hy]
  · rw [(u p).z_eq_one (h p), (v p).z_eq_one (g p)]

end FiniteXY

/-- The point of `M` with affine coordinates `(x, y)` satisfying the curve equation. -/
def affXY (x y : A) (h : Curve.aux.On x y) : Spec KB A ⟶ M :=
  Spec.map (Curve.Coord.lift KB x y h) ≫ Curve.aux.chart KB

variable (x y : A) (h : Curve.aux.On x y)

theorem affXY_apply {R} (p : Spec KB A R) :
    affXY x y h p = Curve.Proj.affine (p x) (p y)
      (Curve.Proj.on_map p.toRingHom x y h) := by
  unfold affXY
  ext <;> simp

theorem finiteXY_affXY : FiniteXY (affXY x y h) := by
  intro _ p
  rw [affXY_apply]
  exact isUnit_one

@[simp] theorem xcoord_affXY : xcoord (affXY x y h) = x := by
  refine Spec.coord_injective KB A (Fn.ext _ _ fun p => ?_)
  change p (xcoord _) = p x
  rw [(finiteXY_affXY x y h).eval_x, affXY_apply]
  rfl

@[simp] theorem ycoord_affXY : ycoord (affXY x y h) = y := by
  refine Spec.coord_injective KB A (Fn.ext _ _ fun p => ?_)
  change p (ycoord _) = p y
  rw [(finiteXY_affXY x y h).eval_y, affXY_apply]
  rfl

theorem FiniteXY.affXY {u : Spec KB A ⟶ M} (hu : FiniteXY u) :
    affXY (xcoord u) (ycoord u) hu.on = u :=
  (finiteXY_affXY ..).ext hu (xcoord_affXY ..) (ycoord_affXY ..)

end OAI.NumberTheory.BSD.RADCOM.C11

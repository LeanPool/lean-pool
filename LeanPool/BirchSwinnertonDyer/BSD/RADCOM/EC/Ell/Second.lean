/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Affine
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.GroupSpace

/-! The chart x invertible is affine via even-weight coordinate presentation. -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open AG AG.Space CategoryTheory
open scoped Polynomial

variable (E : Curve) (A : Type) [CommRing A]

/-- The subspace of the curve where the section `sx` is invertible. -/
@[expose] public def secondSub : (E.X A).Sub := Line.D _ (E.sx_mem A)

namespace Second

/-- The polynomial `X (1 + a X^2 + b X^3)` defining the second chart. -/
def poly : A[X] := Polynomial.X *
  (1 + (E.a : A[X]) * Polynomial.X^2 + (E.b : A[X]) * Polynomial.X^3)

/-- The coordinate ring of the second chart, a double cover of `A[X]`. -/
abbrev Ring := Double (poly E A)
/-- The affine space of the second chart. -/
abbrev Sp := Spec A (Ring E A)

variable {E A} {R : LR A}

/-- The Kummer triple of a point of the second chart, with first coordinate `1`. -/
def triple (f : Sp E A R) : Kum R :=
  ⟨1, f (Double.incl _ Polynomial.X), f (Double.gen _)⟩

theorem prim (f : Sp E A R) : (triple f).Prim :=
  (Kum.prim_iff _).mpr (.inl isUnit_one)

theorem exists_rep (f : Sp E A R) :
    ∃ P : E.Proj R, (triple f).Rep P.kum := by
  apply Kum.exists_rep (prim f)
  simp only [Kum.Eqn, Kum.cubic, triple, ← map_pow, Double.gen_sq]
  unfold Sp Ring poly at *; simp

/-- A chosen projective point representing the Kummer triple of a chart point. -/
def point (f : Sp E A R) := (exists_rep f).choose

theorem rep (f : Sp E A R) : (triple f).Rep (point f).kum :=
  (exists_rep f).choose_spec

theorem mem (f : Sp E A R) : IsUnit (point f).x := by
  obtain ⟨a,h⟩ := rep f
  exact IsUnit.of_mul_eq_one a (congrArg Kum.x h.symm)

/-- The morphism from the second chart spectrum into the subspace `secondSub`. -/
def hom : Sp E A ⟶ (E.secondSub A).space where
  app f := ⟨point f, mem f⟩
  natural g f := by
    apply Subtype.ext
    refine Proj.unique_of_rep (prim _) (rep _) ?_
    have e : (triple ((Sp E A).map g f)) = (Kum.pi fun i => triple (f i)).map g :=
      Kum.ext (map_one g).symm rfl rfl
    rw [e]
    exact ((Kum.pi_rep fun i => rep (f i)).map g.toRingHom).trans
      ⟨_,Proj.grid_kum g _⟩

theorem inj {f g : Sp E A R} (h : point f = point g) : f = g := by
  obtain ⟨a,ha⟩ := rep f
  rw [h] at ha
  obtain ⟨b,hb⟩ := rep g
  have xa : (point g).x * a = 1 := congrArg Kum.x ha.symm
  have xb : (point g).x * b = 1 := congrArg Kum.x hb.symm
  obtain rfl := (mem g).mul_left_cancel (xa.trans xb.symm)
  exact Double.algHom_ext_poly (congrArg Kum.u (ha.trans hb.symm))
    (congrArg Kum.v (ha.trans hb.symm))

theorem surj (P : E.Proj R) (h : IsUnit P.x) : ∃ f : Sp E A R, point f = P := by
  let K := P.kum.scale (h.unit⁻¹ : Rˣ)
  have hx : K.x = 1 := h.mul_val_inv
  let e : A[X] →ₐ[A] R := Polynomial.aeval K.u
  have hv : K.v ^ 2 = e (poly E A) := by
    rw [show K.v ^ 2 = K.u * K.cubic E from P.kum_eqn.scale _]
    simp [Kum.cubic, hx, e, poly]
  refine ⟨Double.liftAlg e _ hv, Proj.unique_of_rep (prim _) (rep _) ⟨(h.unit⁻¹ : Rˣ),?_⟩⟩
  change _ = K
  apply Kum.ext hx.symm
  · exact (Double.liftAlg_incl ..).trans (Polynomial.aeval_X _)
  · exact Double.liftAlg_gen ..

/-- The isomorphism between the second chart spectrum and the subspace where `sx` is invertible. -/
def iso : Sp E A ≅ (E.secondSub A).space :=
  hom.isoOfBijective (fun _ =>
    ⟨fun _ _ e => inj (congrArg Subtype.val e), fun P => by
      obtain ⟨f,h⟩ := surj P.val P.property
      exact ⟨f,Subtype.ext h⟩⟩)

end Second

public theorem secondSub_isAffine : (E.secondSub A).space.IsAffine :=
  ⟨_,_,_,⟨Second.iso.symm⟩⟩

end OAI.NumberTheory.BSD.RADCOM.Curve

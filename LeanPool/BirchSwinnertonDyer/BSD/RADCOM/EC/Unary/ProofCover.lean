/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Factor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Sections
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.Natural
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.Linear
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.Rational
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Metric.Extend
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Cube
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofRR
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Sections.Consequences

/-! Multiplication fibers. -/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open AG CategoryTheory Function

/-- Hypothesis class: a section vanishing at distinct points factors as the product of their `zAt`
sections times a section. -/
public class UnaryDivide : Prop where
  divide {E : Curve} {F : Type} [Field F] [E.Smooth F]
    {L : Line (E.X F)} {s : (E.X F).Fn} (hs : s ∈ L.sects)
    {ι : Type} [Fintype ι] (x : ι → E.Point F) (hi : Injective x)
    (hx : ∀ i, s (R := .self F) (x i).toProj = 0) :
    ∃ u ∈ (L - ∑ i, E.thetaAt (x i).toProj).sects, s = (∏ i, E.zAt (x i).toProj) * u

variable {E : Curve} {F : Type} [Field F] [E.Smooth F] {n : ℤ}

/-- The pullback by `[n]` of the section `zAt a`. -/
def pullZ (n : ℤ) (a : E.Point F) : (E.X F).Fn :=
  (n • 𝟙 (E.X F)).comap (E.zAt a.toProj)

lemma pullZ_mem (a : E.Point F) :
    pullZ n a ∈ ((E.thetaAt a.toProj).pull (n • 𝟙 _)).sects :=
  Line.comap_mem _ _ (E.zAt_mem _)

lemma pullZ_zero (a y : E.Point F) :
    pullZ n a (R := .self F) y.toProj = 0 ↔ n • y = a := by
  rw [← Curve.zAt_eq_zero_point]
  have e : (n • y).toProj = n • y.toProj := map_zsmul (E.project F) _ _
  rw [e]
  rfl

lemma pullZ_jet {a y : E.Point F} (hy : n • y = a) :
    E.jet y.toProj 1 (pullZ n a) = n := by
  rw [Curve.jet_def, Curve.taylor_apply, pullZ, Space.Hom.comap_apply,
    Curve.zAt_apply, Space.Hom.zsmul_apply, Space.id_apply, Curve.arcAt]
  have e : n • y.toProj = a.toProj := by rw [← hy]; exact (map_zsmul (E.project F) _ _).symm
  rw [smul_add, ← Curve.Proj.map_zsmul, e,
    show algebraMap F (LR.of F (PowerSeries F)) = PowerSeries.C from rfl, add_sub_cancel_right,
    Curve.coeff_one_arc_zsmul]

variable [IsAlgClosed F]

lemma unit_of {L : Line (E.X F)} {s : (E.X F).Fn} (hs : s ∈ L.sects)
    (h : ∀ x : E.Point F, s (R := .self F) x.toProj ≠ 0) : IsUnit s := by
  apply (Line.unit_iff_point hs).mpr
  intro x
  obtain ⟨p,rfl⟩ := (E.project F).surjective x
  exact h p

lemma point_infinite (E : Curve) (F : Type) [Field F] [IsAlgClosed F] [E.Smooth F] :
    Infinite (E.Point F) := by
  apply Infinite.of_surjective (fun p => p.x)
  intro x
  obtain ⟨y,hy⟩ : ∃ y, E.On x y := IsAlgClosed.exists_pow_nat_eq _ (by decide)
  exact ⟨E.affine x y hy,rfl⟩

lemma point_surj (hn : n ≠ 0) : Surjective ((n • ·) : E.Point F → E.Point F) := by
  intro a
  by_contra! h
  have e := ((Line.HasDiv.thetaAt a).pull_int n).pic_eq_zero_iff.mp
    (Line.pic_eq_zero.mpr ⟨_,pullZ_mem a,unit_of (pullZ_mem a) (fun x hx =>
      h x ((pullZ_zero ..).mp hx))⟩)
  exact (pow_ne_zero 2 hn) (by simpa using e.1)

end OAI.NumberTheory.BSD.RADCOM

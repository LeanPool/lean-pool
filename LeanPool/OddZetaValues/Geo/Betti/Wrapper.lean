/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module

public import LeanPool.OddZetaValues.Geo.Betti.Point
public import LeanPool.OddZetaValues.Geo.An.Arrow
public import LeanPool.OddZetaValues.Lefschetz.HB
public import LeanPool.OddZetaValues.Lefschetz.HSOps
public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Geo.Point.Yoneda

/-! # Wrappers for Betti cohomology at a complex point -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell

open Betti

variable {S : Scheme.{0}} (s : S.pt ℂ) (R : Type) [Ring R]
variable {X Y : Cell (SFT S)} {A B : SFT S}

/-- The `Cell` value assembled from `pullS (SFT.anFunctor s) R i f`. -/
abbrev pullB (i : ℤ) (f : X ⟶ Y) : Y.HB s R i →ₗ[R] X.HB s R i :=
  pullS (SFT.anFunctor s) R i f


/-- The `Cell` value assembled from `pullSIso (SFT.anFunctor s) R i e`. -/
abbrev pullBIso (i : ℤ) (e : X ≅ Y) : Y.HB s R i ≃ₗ[R] X.HB s R i :=
  pullSIso (SFT.anFunctor s) R i e

/-- The `Cell` value assembled from `singleS (SFT.anFunctor s) R i A`. -/
abbrev singleB (i : ℤ) (A : SFT S) : (single A).HB s R i ≃ₗ[R] cohom R (A.pt s) i :=
  singleS (SFT.anFunctor s) R i A

/-- The `Cell` value assembled from `pairS (SFT.anFunctor s) R i d`. -/
abbrev pairB (i : ℤ) (d : B ⟶ A) : (pair d).HB s R i ≃ₗ[R] relCohom R (d.an s) i :=
  pairS (SFT.anFunctor s) R i d

/-- The `Cell` value assembled from `δS (SFT.anFunctor s) R f h`. -/
abbrev δB (f : X ⟶ Y) {i j : ℤ} (h : i + 1 = j) :
    X.HB s R i →ₗ[R] (cone f).HB s R j :=
  δS (SFT.anFunctor s) R f h

/-- The `Cell` value assembled from `X.shiftS (SFT.anFunctor s) R h`. -/
abbrev shiftB (X : Cell (SFT S)) (s : S.pt ℂ) (R : Type) [Ring R]
    {d i j : ℤ} (h : d + j = i) : (X.shift d).HB s R i ≃ₗ[R] X.HB s R j :=
  X.shiftS (SFT.anFunctor s) R h

/-- Betti unit. -/
def unitB : R ≃ₗ[R] (single (SFT.base S)).HB s R 0 :=
  have : Nonempty ((SFT.base S).pt s) := ⟨SFT.basePt s⟩
  constEquiv _ R R ≪≫ₗ (singleB s R _ _).symm

lemma singleB_unitB (a : R) :
    singleB s R 0 _ (unitB s R a) = constClass _ a := by
  unfold unitB
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

lemma singleB_pullB (i : ℤ) (f : A ⟶ B) (x) :
    singleB s R i A (pullB s R i (singleMap f) x) =
      pullH R (f.an s) i (singleB s R i B x) :=
  singleS_pullS (SFT.anFunctor s) R f x

variable {A' B' : SFT S}

lemma _root_.AlgebraicGeometry.SFT.Hom.anSquare
    {f : B ⟶ A} {f' : B' ⟶ A'} {a : B ⟶ B'} {b : A ⟶ A'}
    (w : a ≫ f' = f ≫ b) :
    (b.an s).comp (f.an s) = (f'.an s).comp (a.an s) :=
  congrArg (fun t => t.an s) w.symm

lemma pairB_pullB (i : ℤ) (f : B ⟶ A) (f' : B' ⟶ A')
    (a : B ⟶ B') (b : A ⟶ A') (w : a ≫ f' = f ≫ b) (x) :
    pairB s R i f (pullB s R i (pairMap f f' a b w) x) =
      relPullH R _ _ _ _ (SFT.Hom.anSquare s w) i (pairB s R i f' x) :=
  pairS_pullS (SFT.anFunctor s) R f f' a b w x

lemma pairB_δB (f : B ⟶ A) {i j : ℤ} (h : i + 1 = j) (x) :
    pairB s R j f (δB s R (singleMap f) h x) =
      δH R (f.an s) h (singleB s R i B x) :=
  pairS_δS (SFT.anFunctor s) R f h x

lemma πH_pairB (f : B ⟶ A) (i : ℤ) (x) :
    πH R (f.an s) i (pairB s R i f x) =
      singleB s R i A (pullB s R i (inCone (singleMap f)) x) :=
  πH_pairS (SFT.anFunctor s) R f x

end OAI.NumberTheory.Transcendence.Cell

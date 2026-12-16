/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Geo.Point.Basic

/-! A few basic facts for uniqueness of extensions. -/

public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

universe u
variable {X Y : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B]

lemma sep_of_sep (f : X ⟶ Y) [IsSeparated f] [Y.IsSeparated] : X.IsSeparated := by
  rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from f]
  infer_instance

-- cf. Transcendence.Geo.Deligne.Density (dominant_sp_map)
lemma dominant_Sp (f : A →+* B) (hf : Function.Injective f) : IsDominant (Sp.map f) := by
  constructor
  change DenseRange (PrimeSpectrum.comap f)
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
    (RingHom.injective_iff_ker_eq_bot f).mp hf]
  exact bot_le

lemma pt_unique [X.IsSeparated] [_root_.IsReduced A] {x y : X.pt A}
    (f : A →+* B) (hf : Function.Injective f) (h : x.map f = y.map f) :
    x = y :=
  have := dominant_Sp f hf
  Scheme.pt.ext (ext_of_isDominant (Sp.map f) (congrArg Scheme.pt.hom h))

end OAI.NumberTheory.Vojta.Geometry

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Bose
public import LeanPool.BealConjecture.Gauss.Valid

/-! # Gauss in the Bose development -/

public section
noncomputable section

namespace OAI.NumberTheory.Beal

open Cone Gauss

/-- Law class: Bose universality. -/
class UnivBose : Prop where
  μ_eq_of_scale {B : Type} [Field B] [CharZero B] {p p'}
      (L : LocalModel B p) (L' : LocalModel B p') {g} (hg : 0 < g)
      (h : L'.toPriceAt = L.toPriceAt.scale hg) : L.μ = L'.μ
  μ_eq {K A : Type} [Field K] [NumberField K] [Field A] [CharZero A] [IsAlgClosed A]
      {i : K →+* A} {S : Gauss.System i} (hv : S.Valid)
      {v v' t t'} (ht : 0 < t) (ht' : 0 < t') (s : S.Ω v t) (s' : S.Ω v' t')
      {p p'} (L : LocalModel S.B p) (L' : LocalModel S.B p')
      (h : L.toPriceAt = S.lab s) (h' : L'.toPriceAt = S.lab s') :
    L.μ = L'.μ

end OAI.NumberTheory.Beal

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
public import Mathlib.RingTheory.WittVector.Compare
public import Mathlib.RingTheory.WittVector.Domain
public import Mathlib.RingTheory.WittVector.Teichmuller
public import LeanPool.GeneralizedRiemannHypothesis.Lib.LocalGL.Green.GreenTau

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! General lemmas of commutative and general algebra (textbook or folklore).

This file: A faithful complex character of the units of the algebraic closure of F_q exists. -/

@[expose] public section

namespace GRH

open WittVector Algebra IsIntegral Function RingHom

instance faithfulChar_injective {k} [Field k] [Finite k] : IsFaithfulMulChar _ (faithfulChar k) :=
  ⟨by
  have := (charZero_iff (map_injective _
    (ZMod.castHom_injective (AlgebraicClosure k)))).1 (toPadicInt _).charZero
  refine @Classical.epsilon_spec (MulChar ..) (Injective ·) ⟨.ringHomComp ⟨(teichmuller (ringChar
    k)).codRestrict (integralClosure ℤ _) fun x ↦ ?_, by
    simp; rfl⟩ (IsAlgClosed.lift (R := ℤ)).toRingHom,
    fun _ _ h ↦ congrArg (·.val.coeff 0) ((injective_iff_ker_eq_bot
    (IsAlgClosed.lift (R := ℤ)).toRingHom).2 (Ideal.eq_bot_of_liesOver_bot ℤ _
    (h := Ideal.comap_liesOver ..)) h)⟩
  have := Module.finite_iff_finite.1 (finite_adjoin_simple_of_isIntegral (R := k) (isIntegral x))
  simpa using! (isIntegral (.single ⟨x, by simp⟩ 1)).map
    (MonoidAlgebra.lift ℤ _ _ ((teichmuller _).domRestrict k[x]))⟩

end GRH

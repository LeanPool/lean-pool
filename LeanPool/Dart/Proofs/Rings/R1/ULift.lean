/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.Data.ZMod.QuotientRing

/-!
# `IntWitness`: `R1 = ℤ` in an arbitrary universe

`IntWitness : Type u := ULift.{u} ℤ` is the universe-polymorphic copy of DaRT's `R1` (`ℤ`),
used as a witness ring when refuting meta-properties. `MP_<n>` and `P_<n>` are stated for
`Type u`, so a `Type 0` witness such as `ℤ` itself cannot unify; facts about `ℤ` transport along
`ULift.ringEquiv : IntWitness ≃+* ℤ`.
-/

@[expose] public section

universe u

namespace DartLean

/-- `ℤ` (DaRT's `R1`) in an arbitrary universe. -/
abbrev IntWitness : Type u := ULift.{u} ℤ

/-- Every quotient of `ℤ` by a nonzero ideal is finite. -/
theorem finite_quotient_intWitness (I : Ideal IntWitness.{u}) (hI : I ≠ ⊥) :
    Finite (IntWitness.{u} ⧸ I) := by
  set e : IntWitness.{u} ≃+* ℤ := ULift.ringEquiv with he
  set J : Ideal ℤ := I.map (e : IntWitness.{u} →+* ℤ) with hJdef
  have hJ : J ≠ ⊥ := by
    intro hbot
    refine hI (le_antisymm (fun x hx => ?_) bot_le)
    have hex : (e : IntWitness.{u} →+* ℤ) x ∈ J := Ideal.mem_map_of_mem _ hx
    rw [hbot, Ideal.mem_bot] at hex
    exact Ideal.mem_bot.mpr (e.injective (by simpa using hex))
  obtain ⟨n, hn⟩ := (IsPrincipalIdealRing.principal J).principal
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hJ (by rw [hn]; simp)
  have hne : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.mpr hn0⟩
  have hfinJ : Finite (ℤ ⧸ J) := by
    have hJspan : J = Ideal.span {n} := hn
    rw [hJspan]
    exact Finite.of_equiv _ (Int.quotientSpanEquivZMod n).symm.toEquiv
  exact Finite.of_equiv _ (Ideal.quotientEquiv I J e hJdef).symm.toEquiv

end DartLean

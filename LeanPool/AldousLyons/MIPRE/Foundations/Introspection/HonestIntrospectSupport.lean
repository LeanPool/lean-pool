/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module
public import LeanPool.AldousLyons.MIPRE.Foundations.Introspection.HonestCompleteAux

/-! # Attained outputs of honest Introspect measurements

The honest Introspect readout has zero effect on every claimed question outside
the source computation's image. This support statement needs no assumption on
the source strategy's value or commutation.
-/

@[expose] public section

noncomputable section
namespace MIPRE.Introspection.Honest

open Finset Matrix
open scoped Kronecker

variable {F ι A PA : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [Fintype ι] [DecidableEq ι]
  [Fintype A] [DecidableEq A] [Fintype PA] {ℓ : ℕ}
  (L : Bool → CL.CLFun F ι ℓ) (D : (ι → F) → (ι → F) → A → A → Bool)
  (R : SyncStrategy (sourceGame L D).doubled)

omit [Algebra (ZMod 2) F] in
theorem coreOp_eq_zero_of_unattained (t : CoreType) (y : ι → F) (a : A)
    (hy : ¬ ∃ x, displayed L t x = y) : coreOp L D R t (y, a) = 0 := by
  have hz : readout (displayed L t) y = 0 := by
    ext x x'
    have hn : displayed L t x ≠ y := fun h => hy ⟨x,h⟩
    simp [readout, Matrix.diagonal_apply, hn]
  simp [coreOp, kronReadout, hz]

omit [Algebra (ZMod 2) F] in
theorem coreOp_displayed_attained (t : CoreType) (y : ι → F) (a : A)
    (ha : coreOp L D R t (y, a) ≠ 0) : ∃ x, displayed L t x = y := by
  by_contra hn
  exact ha (coreOp_eq_zero_of_unattained L D R t y a hn)

omit [Algebra (ZMod 2) F] in
/-- A nonzero honest Introspect answer reports an actual full source output. -/
theorem introspectOp_output_attained (w : Bool) (y : ι → F) (a : A)
    (ha : coreOp L D R (false, w) (y, a) ≠ 0) : ∃ x, (L w).eval x = y :=
  coreOp_displayed_attained L D R (false, w) y a ha

omit [Fintype PA] in
omit [Algebra (ZMod 2) F] in
theorem parsedIntrospectOp_output_attained (w : Bool) (y : ι → F) (a : A)
    (ha : parsedCoreOp (PA := PA) L D R (false, w) (.pair y a) ≠ 0) :
    ∃ x, (L w).eval x = y := introspectOp_output_attained L D R w y a ha

omit [Fintype PA] in
theorem auxOp_introspect_output_attained [Finite PA] (hL : ∀ w, (L w).SupportedOn univ)
    (w : Bool) (y : ι → F) (a : A)
    (ha : auxOp (PA := PA) L D R hL (.introspect, w) (.pair y a) ≠ 0) :
    ∃ x, (L w).eval x = y := by
  let : Fintype PA := Fintype.ofFinite PA
  exact parsedIntrospectOp_output_attained (PA := PA) L D R w y a ha

end MIPRE.Introspection.Honest

end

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
public import LeanPool.AldousLyons.MIPRE.Foundations.Introspection.AuxiliaryQuotientProgram
public import LeanPool.AldousLyons.MIPRE.Foundations.Introspection.AuxiliaryQuotientChecks
public import LeanPool.AldousLyons.MIPRE.Foundations.Introspection.AuxiliaryReadProgram

/-! # Executable comparisons for an interior hiding edge

The caller supplies the two extracted prefixes, the two raw triples, the
visited-register masks, and the queried next-factor matrix. This core performs
the four exact comparisons. The prefix scan separately certifies those inputs.
-/

@[expose] public section

noncomputable section
namespace MIPRE.Introspection.AuxiliaryHiding
open Cost Cost.PolyTimeFun LowDegree.BinaryLinear
open AuxiliaryProgram (andCheck andCheck_iff equal equal_iff toBits_injective)

/-- The claimed prefix, dual register, and computational tail of a hiding answer. -/
abbrev Triple := BitStr × BitStr × BitStr
/-- Both projected prefixes, both answers, and the masks and matrix for the adjacent-stage check.
-/
abbrev CoreInput := (BitStr × BitStr) × (Triple × Triple) ×
  (BitStr × BitStr × BitStr × List BitStr)

/-- Read the two prefix values that must agree. -/
def prefixes : PolyTimeFun CoreInput (BitStr × BitStr) := fst
/-- Read the original hiding triples from the comparison input. -/
def answers : PolyTimeFun CoreInput (Triple × Triple) := fst.comp snd
/-- Read both prefix-register masks, the new block mask, and its matrix. -/
def masks : PolyTimeFun CoreInput (BitStr × BitStr × BitStr × List BitStr) := snd.comp snd
/-- Read the dual component of the first hiding answer. -/
def leftDual : PolyTimeFun CoreInput BitStr := fst.comp (snd.comp (fst.comp answers))
/-- Read the dual component of the second hiding answer. -/
def rightDual : PolyTimeFun CoreInput BitStr := fst.comp (snd.comp (snd.comp answers))
/-- Read the remaining computational component of the first answer. -/
def leftTail : PolyTimeFun CoreInput BitStr := snd.comp (snd.comp (fst.comp answers))
/-- Read the remaining computational component of the second answer. -/
def rightTail : PolyTimeFun CoreInput BitStr := snd.comp (snd.comp (snd.comp answers))
/-- Read the mask for the already visited prefix register. -/
def visited : PolyTimeFun CoreInput BitStr := fst.comp masks
/-- Complement the new prefix-register mask to obtain the remaining coordinates. -/
def remaining : PolyTimeFun CoreInput BitStr := AuxiliaryBits.complement.comp (fst.comp (snd.comp
  masks))
/-- Read the coordinates of the block added at this hiding step. -/
def fresh : PolyTimeFun CoreInput BitStr := fst.comp (snd.comp (snd.comp masks))
/-- Read the binary linear map for the block introduced at the next stage. -/
def nextMatrix : PolyTimeFun CoreInput (List BitStr) := snd.comp (snd.comp (snd.comp masks))

/-- Check prefix agreement, the old dual register, the remaining tail, and the new dual quotient.
-/
def core : PolyTimeFun CoreInput Bool :=
  andCheck (equal (fst.comp prefixes) (snd.comp prefixes)) <|
    andCheck (equal (AuxiliaryBits.mask.comp (visited.pair leftDual))
      (AuxiliaryBits.mask.comp (visited.pair rightDual))) <|
    andCheck (equal (AuxiliaryBits.mask.comp (remaining.pair leftTail))
      (AuxiliaryBits.mask.comp (remaining.pair rightTail))) <|
      AuxiliaryBits.quotient.comp (fresh.pair (nextMatrix.pair (rightDual.pair leftTail)))

theorem core_correct {n ℓ : ℕ} (P : CL.CLFun CL.𝔽₂ (Fin n) ℓ) (k : ℕ)
    (y yp x z zp t : Fin n → CL.𝔽₂) :
    core ((CL.toBits (P.outputPrefix k y), CL.toBits (P.outputPrefix k z)),
      ((CL.toBits y, CL.toBits yp, CL.toBits x), (CL.toBits z, CL.toBits zp, CL.toBits t)),
      (CL.indicatorBits (CLChecks.prefixRegister P (k + 1) z),
       CL.indicatorBits (CLChecks.prefixRegister P (k + 2) z),
       CL.indicatorBits (P.factorOfPrefix (k + 1) z),
       matrixBits (LinearMap.toMatrix' (P.mapOfPrefix (k + 1) z)))) = true ↔
      AuxiliaryQuotient.hidingNext P k (y, yp, x) (z, zp, t) := by
  simp only [core, andCheck_iff, equal_iff, comp_apply, pair_apply, fst_apply, snd_apply,
    prefixes, answers, masks, visited, remaining, fresh, nextMatrix,
    leftDual, rightDual, leftTail, rightTail]
  rw [← CLChecks.stageLinear_toLinearMap P (k + 1) z, AuxiliaryBits.quotient_correct]
  simp only [AuxiliaryBits.complement_correct, AuxiliaryBits.mask_correct, toBits_injective.eq_iff]
  rfl

end MIPRE.Introspection.AuxiliaryHiding
end

end

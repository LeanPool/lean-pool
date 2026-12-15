/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate22Delta756Gap10Definitions
public import LeanPool.Freely290.RationalPeriodicTernaryTailCertificate

/-! # Candidate 22 delta 756 gap 10 residue data

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

/-- The candidate 22 delta 756 gap 10 good data used in the quadratic-form certificates. -/
def candidate22Delta756Gap10Good (w : Fin 4) (n : ℤ) : Bool :=
  (0x49492d8da : ℕ).testBit (w.val * 9 + (n % 9).toNat)

theorem candidate22Delta756Gap10Good_periodic (w : Fin 4) (n : ℤ) :
    candidate22Delta756Gap10Good w (n % 9) = candidate22Delta756Gap10Good w n := by
  simp only [candidate22Delta756Gap10Good, Int.emod_emod]

/-- The finite residue data for candidate 22 delta 756 gap 10. -/
def candidate22Delta756Gap10Rows (r : Fin 576) : Fin 4 :=
  ⟨(((freelyPackedNat%[
      0x40142040041040041070041040041040,
      0x0410400420700410401410400410400410700410401410400410400420700410,
      0x4004204004104004107004104014104004104004207004104014104004104004,
      0x1070041040041040041040042070041040142040041040041070041040141040,
      0x0410400420700410400410400410400410700410401410400410400420700410
    ] :
            ℕ) >>>
          (2 * r.val)) %
        4) %
      4,
    Nat.mod_lt _ (by decide)⟩

theorem candidate22Delta756Gap10Rows_checked :
    rationalPeriodicTailRowCheck oneTwoThreeDepthThreePeriodic 14 126
        candidate22Delta756Gap10Rows candidate22Delta756Gap10Good =
      true :=
  by decide +kernel

end Freely290

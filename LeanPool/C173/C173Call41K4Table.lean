/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173Call41GuardedCompression

/-! Numerical signature comparison on the occurrence-exact recurrence. -/

@[expose] public section
namespace C173.Call41

open Call35 (staticK4Signatures completeCount static_K4_counts)

private theorem guarded_table :
    guardedSignatureCounts = [331776, 995328, 1990656, 248832, 995328, 995328] := by
  decide +kernel

/-- The six exact literal occurrence counts reproduce the earlier certificate. -/
theorem literal_K4_signature_table :
    literalK4SignatureCounts = [331776, 995328, 1990656, 248832, 995328, 995328] :=
  guardedSignatureCounts_exact.symm.trans guarded_table

/-- The selected literal recurrence agrees with the earlier checked pruned
Call 35 table on every signature used by the static polynomial. -/
theorem literal_K4_matches_completeCount :
    literalK4SignatureCounts =
      (staticK4Signatures.map fun (m,a,c) ↦ completeCount 17 [4,4,4,4] 63 m a c) :=
  literal_K4_signature_table.trans static_K4_counts.symm

/-- Exact order-four static Wick contrast before the physical Gibbs
normalizer. It is independent of the identity coefficient and uses the
actual selected repeated-occurrence polynomial. -/
theorem staticWickNative_four_polynomial {R : Type} [Lean.Grind.Field R] [Lean.Grind.IsCharP R 0]
    (m u b c : R) :
    Call35.staticWickNative Call05.rookAdj 4 m u b c -
      Call35.staticWickNative Call05.shrikhandeAdj 4 m u b c =
      192 * (331776*b^6*m^4 + 995328*b^7*m^2 + 1990656*b^6*c*m^2 +
        248832*b^8 + 995328*b^7*c + 995328*b^6*c^2) :=
  staticWickNative_four_polynomial_of_counts m u b c literal_K4_signature_table

/-- The same literal static contrast in the manuscript's six-edge / ten
matching-extension form. The two covariance colors give d = bc+b²/2. -/
theorem staticWickNative_four_matching {R : Type} [Lean.Grind.Field R] [Lean.Grind.IsCharP R 0]
    (m u b c d half : R) (hh : 2*half = 1) (hd : d = b*c + half*b^2) :
    Call35.staticWickNative Call05.rookAdj 4 m u b c -
      Call35.staticWickNative Call05.shrikhandeAdj 4 m u b c =
        192 * (24^4 * (b^6*m^4 + 6*b^5*d*m^2 + 3*b^4*d^2)) := by
  rw [staticWickNative_four_polynomial, Call35.static_K4_matches_Call32 m b c d half hh hd,
    Call32.quartic_extension_polynomial]

end C173.Call41

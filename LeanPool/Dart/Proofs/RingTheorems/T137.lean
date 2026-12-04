/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Regular.CleanContinuous
public import LeanPool.Dart.RingProperties.P52.Def

/-! # Database of Ring Theory logic entry 000137 -/

@[expose] public section

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- DART's `LOG_000137`: "ring is continuous on the left or right ===> ring is clean".

Side codes checked against `dart_data/db/ringapp/logic/LOG_000137.yaml`:
`hyps = ring_deduced("has",4,92)` (side 4 = "left or right"), `concs = ring_deduced("has",0,52)`
(side 0 = symmetric).  `P92` (continuous) is a plain `RingProperty`, so the hypothesis is
`P92.left R` per this repo's left-handed convention; `P52` (clean) is a `SymmetricRingProperty`,
so the conclusion needs no suffix and DART's "left **or** right" is covered in full directly, via
`SymmetricRingProperty.of_left_or_right_imp`, exactly as in `T136`.

**Status: complete.**  The proof is

1. Utumi's theorem (`T136` / `isSemiregularRing_of_isCSRing_of_isC2`): a left continuous ring is
   semiregular, so idempotents lift modulo `J(R)` and `R ⧸ J(R)` is von Neumann regular;
2. Utumi's theorem again (`DartLean.CleanContinuous.isCSRing_quotient_jacobson` above): `R ⧸ J(R)`
    is again left
   CS (Nicholson–Yousif, Theorem 1.25(2)/1.26).
3. Camillo–Khurana–Lam–Nicholson–Zhou, *Continuous modules are clean*, J. Algebra **304** (2006)
   94–111, **Theorem 3.7** at `M = _R R`: a von Neumann regular (hence nonsingular, hence C2)
   left CS ring is clean.  This — the research content of the rule, which contains the
   Nicholson–Varadarajan theorem on clean linear transformations — is proved in
   `DartLean/Slop/Regular/CleanContinuous.lean`;
4. cleanness descends from `R ⧸ J(R)` once idempotents lift (`isClean_of_quotient_jacobson`). -/
@[dart_ring_theorem]
theorem T137 : P92.left R ∨ P92.right R → P52 R := by
  refine SymmetricRingProperty.of_left_or_right_imp (fun R _ ↦ ?_)
  intro h
  -- Utumi's theorem: a left continuous ring is semiregular (this is `T136`).
  have hsemi : IsSemiregularRing R := isSemiregularRing_of_isCSRing_of_isC2 h.1 h.2
  -- Semiregularity gives idempotent lifting modulo `J(R)` …
  have hlift : ∀ b : R ⧸ Ring.jacobson R, IsIdempotentElem b →
      ∃ e : R, IsIdempotentElem e ∧ Ideal.Quotient.mk (Ring.jacobson R) e = b := by
    intro b hb
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact liftRad_of_isSemiregularRing hsemi x hb
  -- … and von Neumann regularity of the quotient.
  have hreg : IsVonNeumannRegular (R ⧸ Ring.jacobson R) :=
    isVonNeumannRegular_quotient_of_isSemiregularRing hsemi
  refine p₅₂_iff_isClean.mpr (isClean_of_quotient_jacobson hlift ?_)
  -- CKLNZ Theorem 3.7 at `M = _R R`: a regular left CS ring is clean.
  exact CleanContinuous.isClean_of_isVonNeumannRegular_of_isCSRing hreg
    (DartLean.CleanContinuous.isCSRing_quotient_jacobson h.1 h.2)

end DartLean

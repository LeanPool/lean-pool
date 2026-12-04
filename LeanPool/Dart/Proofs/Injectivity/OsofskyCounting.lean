/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Regular.CleanContinuous
public import LeanPool.Dart.Proofs.Socle.HomogeneousCentralCover

/-!
# Osofsky's counting argument for a left self-injective ring

This assembles `DartLean/Slop/Framework/UltrafilterCardinality.lean` (more ultrafilters than
    points),
`DartLean/Slop/Socle/BooleanCentralIdempotents.lean` (a Boolean algebra of central idempotents
    forces
many simple modules) and `DartLean/Slop/Socle/HomogeneousCentralCover.lean` (homogeneous parts of
    the
socle have central covers) into the statement Osofsky's Theorem 1 actually runs on, with `Q`
specialised to `R ⧸ J(R)` for a left self-injective `R`:

**Given pairwise non-isomorphic minimal left ideals `T i` of `R ⧸ J(R)` indexed by `ι`, there are
maximal left ideals `M U` of `R ⧸ J(R)`, one for every ultrafilter `U` on `ι`, pairwise separated
by a central idempotent.**

`R ⧸ J(R)` is von Neumann regular (Utumi; `isVonNeumannRegular_quotient_of_isSemiregularRing`),
hence semiprime and left nonsingular, and it is left CS (`isCSRing_quotient_jacobson`) — exactly
the three hypotheses of `exists_isBooleanCentralIdempotents`.

What still separates this from `hasFiniteUniformDimension_of_injective_of_kasch` is not proved here.
-/

@[expose] public section



universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- A left self-injective ring satisfies Utumi's condition **C2**. -/
theorem isC2Ring_of_injective' (hinj : Module.Injective R R) : IsC2Ring R := by
  intro I D hD hiso
  obtain ⟨D', hD'⟩ := hD
  obtain ⟨f⟩ := hiso
  exact exists_isCompl_of_injective
    (injective_of_linearEquiv f.symm (injective_of_isCompl hinj hD'))

/-- For a left self-injective `R`, the ring `R ⧸ J(R)` is von Neumann regular. -/
theorem isVonNeumannRegular_quotient_jacobson_of_injective (hinj : Module.Injective R R) :
    IsVonNeumannRegular (R ⧸ Ring.jacobson R) :=
  isVonNeumannRegular_quotient_of_isSemiregularRing
    (isSemiregularRing_of_isCSRing_of_isC2 (isCSRing_of_injective hinj)
      (isC2Ring_of_injective' hinj))

/-- For a left self-injective `R`, the ring `R ⧸ J(R)` is left CS. -/
theorem isCSRing_quotient_jacobson_of_injective (hinj : Module.Injective R R) :
    IsCSRing (R ⧸ Ring.jacobson R) :=
  CleanContinuous.isCSRing_quotient_jacobson (isCSRing_of_injective hinj) (isC2Ring_of_injective'
    hinj)

/-- **Osofsky's Lemmas 6–8 and the counting step of Theorem 1, for `Q = R ⧸ J(R)`.**

A family of pairwise non-isomorphic minimal left ideals of `R ⧸ J(R)` indexed by `ι` produces a
maximal left ideal of `R ⧸ J(R)` for *every ultrafilter on `ι`*, any two of them separated by a
central element.  Since there are more than `#ι` ultrafilters
(`Cardinal.mk_lt_mk_ultrafilter`), this is a contradiction as soon as the simple quotients
`(R ⧸ J(R)) ⧸ M U` are classified by a type of cardinality at most `#ι`. -/
theorem exists_maximal_separating_quotient_jacobson_of_injective
    (hinj : Module.Injective R R) {ι : Type u} (T : ι → Ideal (R ⧸ Ring.jacobson R))
    (hT : ∀ i, IsSimpleModule (R ⧸ Ring.jacobson R) ↥(T i))
    (hTne : ∀ i j : ι, i ≠ j →
      IsEmpty (↥(T i) ≃ₗ[R ⧸ Ring.jacobson R] ↥(T j))) :
    ∃ M : Ultrafilter ι → Ideal (R ⧸ Ring.jacobson R), (∀ U, (M U).IsMaximal) ∧
      ∀ U V, U ≠ V → ∃ a : R ⧸ Ring.jacobson R,
        (∀ x, a * x = x * a) ∧ a ∉ M U ∧ a ∈ M V := by
  have hreg : IsVonNeumannRegular (R ⧸ Ring.jacobson R) :=
    isVonNeumannRegular_quotient_jacobson_of_injective hinj
  obtain ⟨e, he⟩ := exists_isBooleanCentralIdempotents T hT hTne
    (isSemiprime_of_isVonNeumannRegular hreg)
    (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg)
    (isCSRing_quotient_jacobson_of_injective hinj)
  exact he.exists_maximal_separating

end DartLean

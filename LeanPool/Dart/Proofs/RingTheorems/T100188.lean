/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P11.Def
public import LeanPool.Dart.Proofs.RingProperties.P51.Def
public import LeanPool.Dart.Proofs.RingProperties.P73.Def
public import LeanPool.Dart.Proofs.RingTheorems.T100188.PISemiprimeNonsingular

/-! # `T100188` — a semiprime PI ring is (left and right) nonsingular

**Citation** (`T100188/CITE.yaml`): L. H. Rowen, *Ring Theory*, Vol. II, Academic Press (1988),
Corollary 6.1.31, p. 100.  That proof goes through Rowen's theorem that every nonzero ideal of a
semiprime PI ring meets the centre (central polynomials).  The proof formalized here avoids
central polynomials and follows instead L. H. Rowen, *Polynomial Identities in Ring Theory*,
Academic Press (1980), Appendix B, Proposition B.11 (with `V = {a}`) and Theorem B.13(ii), plus
Klein's lemma (L. H. Rowen, *Ring Theory* I, Academic Press (1988), Proposition 2.6.26(i)); see
`DartLean/Slop/RingTheorems/T100188/PISemiprimeNonsingular.lean`.

**Scope.**  `T100188_right` records the mirror, and `T100188_both` the two-sided form.  Neither
hypothesis can be dropped (`ℤ/4` is PI and singular; semiprimeness is needed). -/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-- **T100188** (Rowen, *Ring Theory* II, Cor. 6.1.31): a semiprime ring satisfying a polynomial
identity is left nonsingular. -/
@[dart_ring_theorem]
theorem T100188 :
    P11 R ∧ P51 R → P73.left R :=
  fun ⟨hsp, hpi⟩ => P51.isLeftNonsingular_of_P11_of_P51 hsp hpi

/-- The mirror of **T100188**: a semiprime PI ring is right nonsingular. -/
theorem T100188_right (hsp : P11 R) (hpi : P51 R) : P73.right R :=
  T100188 ⟨(P11.symmetric hsp), (P51.symmetric hpi)⟩

/-- **T100188**, two-sided form. -/
theorem T100188_both (hsp : P11 R) (hpi : P51 R) : P73.left R ∧ P73.right R :=
  ⟨T100188 ⟨hsp, hpi⟩, T100188_right hsp hpi⟩

end DartLean

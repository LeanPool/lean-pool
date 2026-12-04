/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Completion.AlmostMaximalDomain
public import LeanPool.Dart.Proofs.RingProperties.P166.Def
public import LeanPool.Dart.Proofs.RingProperties.P169.Def

/-! # Database of Ring Theory logic entry 000502 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000502`: *"ring is almost maximal domain `===>` ring is `h`-local domain."*

Both `P169` (almost maximal domain) and `P166` (`h`-local domain) are
`SymmetricRingProperty`s built by `SymmetricRingProperty.ofCommRingProperty`, so no sidedness
is involved (DART records side code `0` on both).

**Proof.** This is the `h`-local half of the "⟹" direction of Brandal's Theorem 2.9 (W. Brandal,
*Almost maximal integral domains and finitely generated modules*, Trans. AMS **183** (1973),
Thm 2.9, p. 211; verbatim again as LNM 723 (1979), Thm 2.9, p. 20): *an integral domain is an
almost maximal ring iff it is `h`-local and locally almost maximal*.

It stopped being a triviality when `P169` was corrected to Brandal's own reading — "almost
maximal ring + domain", the parenthetical of DaRT's definition text — since `IsHLocal` is no
longer one of `P169`'s conjuncts, but a consequence.  The work is
`isHLocal_of_isLinearlyCompact_quotient` (`DartLean/Slop/Completion/AlmostMaximalDomain.lean`),
    whose two
clauses come out as:

* *finiteness*: `R ⧸ I` is linearly compact for `I ≠ 0`, hence semilocal
  (`p24_of_isLinearlyCompact`, via `R ⧸ J(R)` Artinian), hence has finitely many maximal
  ideals — which are exactly the maximal ideals of `R` above `I`;
* *uniqueness*: for a nonzero prime `P` the ring `R ⧸ P` is a linearly compact **domain**, hence
  local (`isLocalRing_of_isLinearlyCompact`, off minimal supplements plus idempotent lifting),
  so `P` lies under exactly one maximal ideal.

**This rule is only half of Brandal 2.9.** The theorem's "⟹" direction also says every `R_m` is
again an almost maximal ring, and the theorem is an *equivalence*; `LOG_000502` records neither,
because DaRT has no "locally almost maximal ring" property to state them with. The full statement
is the equivalence `brandal_2_9` (`P169_iff`) in
    `DartLean/Slop/Completion/AlmostMaximalDomain.lean`, which
cannot be filed as a real `LOG_<n>` rule until DaRT has a "locally almost maximal ring" property;
this rule is recoverable from it as that equivalence's `mp` followed by `And.left`.
-/
@[dart_ring_theorem]
theorem T502 : P169 R → P166 R := by
  rintro ⟨hcomm, hdom, hcomm', hq⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have _ : IsDomain R := hdom
  refine ⟨hcomm, hdom, isHLocal_of_isLinearlyCompact_quotient (fun I hI ↦ ?_)⟩
  exact (p170_left_iff_isLinearlyCompact (R ⧸ I)).mp (hq I hI).2

end DartLean

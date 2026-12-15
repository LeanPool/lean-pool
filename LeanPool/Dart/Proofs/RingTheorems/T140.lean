/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P70.Def
public import LeanPool.Dart.Proofs.RingProperties.P93.Def

/-! # Database of Ring Theory logic entry 000140 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000140` (`app = "ring"`, `active = true`, `variety = 0`):
"ring is free ideal ring on the right **===>** ring is hereditary on the right".

Raw DART: `hyps = ring_deduced("has", 3, 93)`, `concs = ring_deduced("has", 3, 70)` — side code
`3` = right on both sides, so the rule is the *same-handed* implication fir ⟹ hereditary.

## Sidedness

Both `PROP_000093` (fir) and `PROP_000070` (hereditary) are flagged `symmetric: false` in
    DART and
are formalized in this repo left-handedly (`P93`, `P70` are plain `RingProperty`s), per
    the repo
convention. So the statement below is `P93.left R → P70.left R`: every left ideal free (with
unique rank) implies every left ideal projective. Because it is stated for an *arbitrary*
    `Ring R`,
DART's literal right-handed reading `P93.right S → P70.right S` is the instance at `R
    := Sᵐᵒᵖ`
(`.right S` is by definition `.left Sᵐᵒᵖ`); no separate proof is needed.

## Proof

Purely the "free ⟹ projective" instance, `Module.Projective.of_free`
(`Mathlib/Algebra/Module/Projective.lean`), applied to each ideal: `P93.left R` supplies
`Module.Free R I` for every `I : Ideal R` (recall `Ideal R = Submodule R R` is the *left*
    ideals),
and `P70.left R` asks exactly for `Module.Projective R I`.

## Extra hypotheses

None — no `Nontrivial`, no commutativity. In fact the implication uses strictly *less*
    than DART's
hypothesis: only the "all left ideals are free" conjunct of `P93` is needed. The
`InvariantBasisNumber R`
conjunct (DART's own `PROP_000044`, encoding fir's "of unique rank" clause) is discarded, so this is
the stronger statement "all ideals free ⟹ hereditary". That is not a DART inaccuracy, just DART
stating the implication from the standard (stronger) definition of a fir. -/
@[dart_ring_theorem]
theorem T140 : P93.left R → P70.left R := by
  dsimp [P93, P70, RingProperty.left]
  rintro ⟨hfree, -⟩ I
  have : Module.Free R I := hfree I
  infer_instance

end DartLean

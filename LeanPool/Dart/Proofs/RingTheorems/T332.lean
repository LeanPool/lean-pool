/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.RingProperties.P63.Def
public import LeanPool.Dart.Proofs.RingProperties.P38.Def
public import LeanPool.Dart.Proofs.RingTheorems.T1
public import LeanPool.Dart.Proofs.RingTheorems.T112
public import LeanPool.Dart.Proofs.RingTheorems.T126
public import LeanPool.Dart.Proofs.RingTheorems.T149
public import LeanPool.Dart.Proofs.RingTheorems.T180
public import LeanPool.Dart.Proofs.RingTheorems.T335
public import LeanPool.Dart.Proofs.RingTheorems.T380
public import LeanPool.Dart.Proofs.RingTheorems.T390

/-! # Database of Ring Theory logic entry 000332 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000332` (no citation recorded upstream): *"ring is Artinian on the left and right
AND ring is commutative AND ring is directly irreducible `===>` ring is local."*

Raw DART: `hyps = ring_deduced("has",1,63) AND ring_deduced("has",0,1) AND
ring_deduced("has",0,38)`,
`concs = ring_deduced("has",0,23)`. Side `1` on `P63` is the two-sided conjunction; `P1`, `P38`,
`P23` all carry side `0` and are `SymmetricRingProperty`s.

**Extra hypothesis (flag).** `[Nontrivial R]` is required, and is not implied by DART's hypotheses:
the zero ring is Artinian, commutative, and vacuously directly irreducible (its only idempotent is
`0 = 1`, satisfying "only central idempotents are `0` and `1`"), but is not local (`IsLocalRing`
extends `Nontrivial`). This is exactly the zero-ring gap already flagged on `T380`'s own docstring
for `LOG_000380`/`LOG_000239`/`LOG_000462`.

**Chain**, composing the `derived_from` set:

1. `T335` (`LOG_000335`, forward direction: commutative Artinian `⟹` coherent ∧ perfect, both
   sides) gives `P82.left R` (left perfect) from `P63.left R` (Artinian) and `P1 R`
   (commutative).
2. `T390` (`LOG_000390`, via its left-handed core `T390_mirror`: perfect `↔` π-regular ∧ max
   ring ∧ orthogonally finite) extracts `P46 R` (π-regular) from `P82.left R`.
3. `T126` (`LOG_000126`, π-regular `⟹` exchange) turns `P46 R` into `P47 R`.
4. `T1` (`LOG_000001`, commutative `⟹` duo, both sides), `T112` (`LOG_000112`, duo `⟹`
   semicommutative) and `T180` (`LOG_000180`, semicommutative `⟹` Abelian) chain from `P1 R` to
   `P40 R` (every idempotent central).
5. `T149` (`LOG_000149`, strongly connected `↔` Abelian ∧ directly irreducible) combines `P40 R`
   with the given `P38 R` to give `P37 R` (strongly connected).
6. `T380` (`LOG_000380`, over `[Nontrivial R]`: exchange ∧ strongly connected `↔` local) combines
   `P47 R` and `P37 R` to close the goal. -/
@[dart_ring_theorem]
theorem T332 [Nontrivial R] :
    (P63.left R ∧ P63.right R) ∧ P1 R ∧ P38 R → P23 R := by
  rintro ⟨⟨hartL, -⟩, hcomm, hdi⟩
  have hperf : P82.left R := (T335_forward hartL hcomm).2
  have hreg : P46 R := (T390_mirror.mp hperf).1
  have hexch : P47 R := T126 hreg
  have hduo := T1 hcomm
  have hsc : P32 R := T112 (Or.inl hduo.1)
  have habel : P40 R := T180 hsc
  have hsconn : P37 R := T149.mpr ⟨habel, hdi⟩
  exact T380.mp ⟨hexch, hsconn⟩

end DartLean

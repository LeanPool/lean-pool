/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P149.Def
public import LeanPool.Dart.Proofs.Radicals.PrimitiveRing
public import LeanPool.Dart.Proofs.RingProperties.P9.Def
public import LeanPool.Dart.Proofs.RingProperties.P14.Def
public import LeanPool.Dart.Proofs.RingProperties.P74.Def

/-! # Database of Ring Theory logic entry 000577 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- The left-handed half of `T577`: a countable prime von Neumann regular ring is left
primitive.

This is the Fisher–Snider theorem; the proof lives in `DartLean/Slop/Radicals/PrimitiveRing.lean` as
`PrimitiveRing.isPrimitive_of_countable_of_prime_of_vonNeumannRegular`, together with the
reduction "maximal left ideal with zero core ⟹ left primitive" that `T583` performs by hand. -/
theorem T577_left [Nontrivial R] (h : P149 R ∧ P9 R ∧ P14 R) : P74.left R := by
  dsimp [P149, P9, P14, P74, RingProperty.left] at h ⊢
  obtain ⟨hcount, hprime, hreg⟩ := h
  exact PrimitiveRing.isPrimitive_of_countable_of_prime_of_vonNeumannRegular hprime hreg

/-- DART `LOG_000577`: *"ring is countable AND ring is prime AND ring is von Neumann regular
`===>` ring is primitive on the left and right."*

**Handedness.** `P149` (countable), `P9` (prime) and `P14` (von Neumann regular) are all
`SymmetricRingProperty`s with side code `0`, so the hypothesis carries no sidedness. `P74`
(primitive) is a plain `RingProperty` — left and right primitivity genuinely differ (Bergman) —
and DART's side code `1` ("on the left and right") is `P74.left R ∧ P74.right R`, exactly as in
`T583`. Since all three hypotheses are symmetric, the right half is the left half applied to
`Rᵐᵒᵖ`, so only `T577_left` carries mathematical content. (This matches the source, which also
concludes two-sided primitivity from left/right symmetric hypotheses.)

**Reference.** J. W. Fisher and R. L. Snider, *Prime von Neumann regular rings and primitive
group algebras*, Proc. Amer. Math. Soc. **44** (1974), 244–250: Theorem 1.1 with Corollary 1.3
on p. 245 — precisely DART's `CITE_000635`/`PUB_000347`. (Beware: the
*other* Fisher–Snider paper of 1974, *Von Neumann regularity of regular prime factor rings* (Proc.
    Amer. Math. Soc.), is about Kaplansky's
regularity conjecture and is **not** the reference for this rule.)

**Is countability load-bearing?** Yes — it is the whole point of the rule, which answers a
question of Kaplansky in the countable case. Domanov (*A prime but not primitive regular ring*,
Uspehi Mat. Nauk **32** (1977), 219–220) constructs a prime von Neumann regular ring that is not
primitive; by this theorem it is necessarily uncountable. So `P149` cannot be dropped.

**Extra hypothesis: `[Nontrivial R]` (DART discrepancy).** As literally formalized the rule is
false for the zero ring: `P9` is phrased elementwise (`∀ a b, (∀ r, a * r * b = 0) → a = 0 ∨
b = 0`), which the zero ring satisfies vacuously, and it is trivially countable and von Neumann
regular — yet it has no simple module whatsoever, so `P74` fails. Under the usual ideal-theoretic
definition of a prime ring ("`0` is a prime ideal", prime ideals being proper) the zero ring is
not prime, so this is an artefact of the elementwise phrasing of `P9`, not an error in DART. The
same `[Nontrivial R]` patch is used by `T182`, `T214` and `T225`, which have the same `P9`
hypothesis. -/
@[dart_ring_theorem]
theorem T577 [Nontrivial R] : P149 R ∧ P9 R ∧ P14 R → P74.left R ∧ P74.right R := by
  rintro ⟨h149, h9, h14⟩
  refine ⟨T577_left ⟨h149, h9, h14⟩, ?_⟩
  exact T577_left (R := Rᵐᵒᵖ)
    ⟨(P149.symmetric_iff R).mp h149, (P9.symmetric_iff R).mp h9, (P14.symmetric_iff R).mp h14⟩

end DartLean

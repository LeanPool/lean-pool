/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P19.Def
public import LeanPool.Dart.Proofs.RingProperties.P102.Def
public import LeanPool.Dart.Proofs.QuasiFrobenius.OsofskyPF
public import LeanPool.Dart.Proofs.Injectivity.FaithMixed

/-! # Database of Ring Theory logic entry 000211 -/

@[expose] public section

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- DART `LOG_000211`: *Noetherian* (`P64`, **on the left or right**) **and** *cogenerator ring*
(`P102`, **on the left and right**) `===>` *quasi-Frobenius* (`P19`).

`P19` is `IsNoetherianRing R ∧ Module.Injective R R`.

**The self-injectivity conjunct is Osofsky's theorem** (a cogenerator ring is self-injective),
which is available here as `injective_of_p102_of_p81_right`
    (`DartLean/Slop/QuasiFrobenius/OsofskyPF.lean`, the
Azumaya–Kato–Osofsky–Utumi implication (5) `⟹` (3) of Nicholson–Yousif, *Quasi-Frobenius Rings*,
Theorem 1.56): a **left cogenerator, right Kasch** ring is left self-injective.  DART's
side-code-`1` hypothesis supplies the cogenerator condition on *both* sides, and the right Kasch
condition is the mirror of `p81_left_of_p102` (`LOG_000202`: a cogenerator ring is Kasch) applied
to `Rᵐᵒᵖ`.  So both inputs are present.

**Sidedness .** `LOG_000211.yaml` reads
`hyps = ring_deduced("has",4,64) AND ring_deduced("has",1,102)`,
`concs = ring_deduced("has",0,19)`. Side code `4` is "left **or** right", side code `1` is "left
**and** right". The `P64` disjunction must not be collapsed to `.left`, since assuming
`P64.left` is
**stronger** than assuming the disjunction.  `P64.left R` is
`IsNoetherianRing R`, i.e. the *left* condition, so the left branch discharges `P19`'s Noetherian
conjunct immediately. The right branch supplies only
`IsNoetherianRing Rᵐᵒᵖ`, which does **not** give `IsNoetherianRing R` on its own — recovering it
is part of the theorem, and is Faith's mixed-handed theorem (Lam, *Lectures on Modules and
Rings*, (15.1), (2) `⟹` (1)): once self-injectivity is in hand, a *right* Noetherian, *left*
self-injective ring is left Artinian by the double-annihilator argument, hence left Noetherian by
Hopkins–Levitzki (`isNoetherianRing_of_isNoetherianRing_op_of_injective`,
`DartLean/Slop/Injectivity/FaithMixed.lean`).

**Universe note.** `P102`'s module quantifier is pinned to `R`'s own universe (`P102.{u}`),
which is the weakest reading of the hypothesis and the one `P102`'s own docstring justifies; it
is also what `injective_of_p102_of_p81_right` consumes. -/
@[dart_ring_theorem]
theorem T211 : (P64.left R ∨ P64.right R) ∧ (P102.{u}.left R ∧ P102.{u}.right R) →
    P19 R := by
  rintro ⟨hnoeth, ⟨hcogL, hcogR⟩⟩
  -- A right cogenerator ring is right Kasch (`LOG_000202` over `Rᵐᵒᵖ`) …
  have hkR : P81.right R := p81_left_of_p102 (R := Rᵐᵒᵖ) hcogR
  -- … and left cogenerator + right Kasch is left self-injective (Osofsky).
  have hinj : Module.Injective R R := injective_of_p102_of_p81_right hcogL hkR
  refine ⟨?_, hinj⟩
  rcases hnoeth with hL | hR
  · -- Left branch: `P64.left R` *is* `IsNoetherianRing R`.
    exact hL
  · -- Right branch: `IsNoetherianRing Rᵐᵒᵖ` plus left self-injectivity, via Faith (15.1).
    exact isNoetherianRing_of_isNoetherianRing_op_of_injective hR hinj

end DartLean

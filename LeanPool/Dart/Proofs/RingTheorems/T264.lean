/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P63.Def
public import LeanPool.Dart.RingProperties.P64.Def
public import LeanPool.Dart.Proofs.RingTheorems.T10
public import LeanPool.Dart.Proofs.RingTheorems.T116
public import LeanPool.Dart.Proofs.RingTheorems.T241
public import LeanPool.Dart.Proofs.RingTheorems.T417

/-! # Database of Ring Theory logic entry 000264 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000264` (no citation recorded upstream): *"ring is Noetherian on the right AND ring
is principally injective on the right `===>` ring is Artinian on the left and right."*

Raw DART: `hyps = ring_deduced("has",3,64) AND ring_deduced("has",3,95)`,
`concs = ring_deduced("has",1,63)`. Side `3` on both hypotheses is this repo's `.right`
(`P64.right`, `P95.right`); side `1` on the conclusion is two-sided, i.e. `P63.left R ∧
P63.right R`.

**Chain**, composing four already-proved theorems:

1. `T10` (`LOG_000010`, right Noetherian ⟹ right Goldie), read at `Rᵐᵒᵖ`, turns `P64.right R`
   into `P86.right R`.
2. `T116` (`LOG_000116`, right Goldie `↔` ACC right-annihilators ∧ finite right uniform
   dimension) projects `P86.right R` onto `P89.right R` (ACC on right annihilators).
3. `T417` (`LOG_000417`, Rutter: ACC right-annihilators + right P-injective ⟹ left Artinian)
   consumes `P89.right R` and the hypothesis `P95.right R` to give `P63.left R`.
4. `T241` (`LOG_000241`, left Artinian `↔` π-regular ∧ left Noetherian) is used twice: its `mp`
   direction extracts `P46 R` (π-regular, symmetric) from the `P63.left R` just obtained; its
   `mpr` direction, read at `Rᵐᵒᵖ`, then recombines that same `P46` fact (transported to `Rᵐᵒᵖ` via
   `SymmetricRingProperty.symmetric_iff`, since π-regularity is two-sided) with the *given*
   `P64.right R` (= `P64.left Rᵐᵒᵖ`) to produce `P63.right R`.

So both sides of `P63` are obtained, one via Rutter's theorem and one via the
Fitting-lemma/Hopkins–Levitzki characterization of Artinian rings (`T241`) applied at the
opposite ring, no `Rᵐᵒᵖ`-hypothesis needed beyond what the given right-Noetherian hypothesis
already supplies. -/
@[dart_ring_theorem]
theorem T264 : P64.right R ∧ P95.right R → P63.left R ∧ P63.right R := by
  rintro ⟨hnoeth, hpi⟩
  have h86 : P86.right R := T10 (R := Rᵐᵒᵖ) hnoeth
  have h89 : P89.right R := ((T116 (R := R)).mp h86).1
  have hleft : P63.left R := T417 ⟨h89, hpi⟩
  obtain ⟨hreg, _⟩ := T241_mp hleft
  have hregOp : P46 Rᵐᵒᵖ := SymmetricRingProperty.symmetric_iff R P46 |>.mp hreg
  have hright : P63.right R := T241_mpr (R := Rᵐᵒᵖ) ⟨hregOp, hnoeth⟩
  exact ⟨hleft, hright⟩

end DartLean

/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P19.Def
public import LeanPool.Dart.Proofs.RingProperties.P82.Def
public import LeanPool.Dart.Proofs.RingTheorems.T86
public import LeanPool.Dart.Proofs.RingTheorems.T87
public import LeanPool.Dart.Proofs.RingTheorems.T91
public import LeanPool.Dart.Proofs.RingTheorems.T105
public import LeanPool.Dart.Proofs.RingTheorems.T159
public import LeanPool.Dart.Proofs.RingTheorems.T198
public import LeanPool.Dart.Proofs.RingTheorems.T201
public import LeanPool.Dart.Proofs.RingTheorems.T202
public import LeanPool.Dart.Proofs.RingTheorems.T230
public import LeanPool.Dart.Proofs.RingTheorems.T551
public import LeanPool.Dart.Proofs.RingTheorems.T552

/-! # Database of Ring Theory logic entry 000374 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000374`: *"ring is perfect on the right AND ring is self-injective on the left and
right `===>` ring is quasi-Frobenius."*

`PROP_000082` (perfect) carries DART side code `3` ("on the right"), i.e. `P82.right R`;
`PROP_000080` (self-injective) carries side code `1` ("on the left and right"), i.e.
`P80.left R ∧ P80.right R`; `PROP_000019` (quasi-Frobenius) is symmetric.

**The chain**, composing eleven already-formalized theorems:

1. `T91` (self-injective `⟹` FI-injective) then `T159` (FI-injective `⟹` simple-injective),
   applied to each side of the self-injective hypothesis independently, give `P107.left R` and
   `P107.left Rᵐᵒᵖ` (`= P107.right R`) — simple-injectivity on both sides, using nothing but
   self-injectivity.
2. `T105_right` (perfect on the right `↔` T-nilpotent radical on the right ∧ semilocal), the
   right-handed corollary recorded alongside `T105` (`LOG_000105`), extracts `P24 R` (semilocal)
   from the perfect hypothesis.
3. `T551` (`LOG_000551`, mirror form `T551_mirror : P82.right R → P177.left R`) then `T552`
   (`LOG_000552`, mirror form `T552_mirror : P177.left R → P101.left R`) chain the same perfect
   hypothesis down to `P101.left R` (essential socle on the left).
4. `T86` (`LOG_000086`, PF `↔` essential socle ∧ self-injective ∧ semilocal), used backwards with
   the outputs of steps 1–3, gives `P78.left R` (`R` is a left PF ring).
5. `T87` (`LOG_000087`, PF `↔` right Kasch ∧ left cogenerator ring), used forwards, extracts
   `P81.right R` (Kasch on the right) and `P102.left R` (cogenerator on the left).
6. `T202` (`LOG_000202`, cogenerator `⟹` Kasch, stated entirely on the left) turns the
   cogenerator half of step 5 into `P81.left R` (Kasch on the left) — so both sides of Kasch are
   now available with no need to redo steps 2–5 mirrored, which would have needed perfection on
   the *left* (not given).
7. `T230` (`LOG_000230`, Kasch ∧ simple-injective `⟹` dual), applied on each side (`R` and
   `Rᵐᵒᵖ`), gives `P91.left R` and `P91.left Rᵐᵒᵖ` (`= P91.right R`) — dual on both sides.
8. `T201` (`LOG_000201`, dual on both sides `⟹` Ikeda–Nakayama on both sides) gives
   `P106.left R ∧ P106.right R`.
9. `T198` (`LOG_000198`, Ikeda–Nakayama on both sides ∧ perfect on the right `⟹`
   quasi-Frobenius), fed the result of step 8 together with the original perfect hypothesis,
   finishes. -/
@[dart_ring_theorem]
theorem T374 : P82.right R ∧ (P80.left R ∧ P80.right R) → P19 R := by
  rintro ⟨hperfR, hSIL, hSIR⟩
  have hSimpInjL : P107.left R := T159 (T91 hSIL)
  have hSimpInjR : P107.left Rᵐᵒᵖ := T159 (T91 hSIR)
  have hsemilocal : P24 R := (T105_right.mp hperfR).2
  have hessL : P101.left R := T552_mirror (T551_mirror hperfR)
  have hpf : P78.left R := T86.mpr ⟨hessL, hSIL, hsemilocal⟩
  obtain ⟨hKR, hcogL⟩ := T87.mp hpf
  have hKL : P81.left R := T202 hcogL
  have hdualL : P91.left R := T230 ⟨hKL, hSimpInjL⟩
  have hdualR : P91.left Rᵐᵒᵖ := T230 (R := Rᵐᵒᵖ) ⟨hKR, hSimpInjR⟩
  have hIN : P106.left R ∧ P106.right R := T201 ⟨hdualL, hdualR⟩
  exact T198 ⟨hIN, hperfR⟩

end DartLean

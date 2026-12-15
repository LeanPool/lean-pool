/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P63.Def
public import LeanPool.Dart.RingProperties.P64.Def
public import LeanPool.Dart.Proofs.RingProperties.P177.Def
public import LeanPool.Dart.Proofs.RingTheorems.T10
public import LeanPool.Dart.Proofs.RingTheorems.T103
public import LeanPool.Dart.Proofs.RingTheorems.T105
public import LeanPool.Dart.Proofs.RingTheorems.T116
public import LeanPool.Dart.Proofs.RingTheorems.T240
public import LeanPool.Dart.Proofs.RingTheorems.T241
public import LeanPool.Dart.Proofs.RingTheorems.T377
public import LeanPool.Dart.Proofs.RingTheorems.T378
public import LeanPool.Dart.Proofs.RingTheorems.T390
public import LeanPool.Dart.Proofs.RingTheorems.T555
public import LeanPool.Dart.Proofs.RingTheorems.T563

/-! # Database of Ring Theory logic entry 000559 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000559`: *"ring is Noetherian on the right AND ring is semi-Artinian on the right
`===>` ring is Artinian on the right."*

`PROP_000064` (Noetherian), `PROP_000177` (semi-Artinian) and `PROP_000063` (Artinian) all carry
DART side code `3` ("on the right"), i.e. `.right` on all three, per this repo's side-code
convention.

**The chain**, composing eleven already-formalized theorems. Write `hNoethR : P64.right R` and
`hsaR : P177.right R` for the two hypotheses.

1. `T555` (`LOG_000555`, semi-Artinian on the right `⟹` T-nilpotent radical on the left) applied
   to `hsaR` gives `P97.left R` directly.
2. `T563` (`LOG_000563`, semi-Artinian on the right `⟹` exchange) applied to `hsaR` gives
   `P47 R`.
3. `T378` (`LOG_000378`, exchange `⟹` potent) then `T377` (`LOG_000377`, potent `↔` `I₀` ∧
   lift/rad) extract `P48 R` (`I₀`) and `P26 R` (lift/rad) from step 2.
4. `T10` (`LOG_000010`, Noetherian `⟹` Goldie) then `T116` (`LOG_000116`, Goldie `↔` ACC
   annihilator ∧ finite uniform dimension), both read on the right, extract `P85.right R`
   (finite uniform dimension) from `hNoethR`.
5. `T240` (`LOG_000240`, `I₀` ∧ finite uniform dimension (either side) `⟹` semiperfect), fed the
   `P48 R` of step 3 and the `P85.right R` of step 4, gives `P25 R`.
6. `T103` (`LOG_000103`, semiperfect `↔` lift/rad ∧ semilocal) extracts `P24 R` (semilocal) from
   step 5.
7. `T105` (`LOG_000105`, perfect on the left `↔` T-nilpotent radical on the left ∧ semilocal),
   used backwards on the `P97.left R` of step 1 and the `P24 R` of step 6, gives `P82.left R`
   (`R` is left perfect).
8. `T390`'s left-handed core `T390_mirror` (`LOG_000390`, perfect `↔` π-regular ∧ max ring ∧
   orthogonally finite, all on the same side), used forwards on step 7, gives `P46 R`
   (π-regular — symmetric, so no side to track).
9. `T241` (`LOG_000241`, Artinian `↔` π-regular ∧ Noetherian), read at `Rᵐᵒᵖ` and fed the
   (symmetric) π-regularity of step 8 together with `hNoethR`, gives `P63.left Rᵐᵒᵖ`, i.e.
   `P63.right R`. -/
@[dart_ring_theorem]
theorem T559 : P64.right R ∧ P177.right R → P63.right R := by
  rintro ⟨hNoethR, hsaR⟩
  have hTnilpL : P97.left R := T555 hsaR
  have hexch : P47 R := T563 hsaR
  have hpotent : P146 R := T378 hexch
  obtain ⟨hI0, -⟩ := T377.mp hpotent
  have hGoldieR : P86.right R := T10 (R := Rᵐᵒᵖ) hNoethR
  have hFinUnifDimR : P85.right R := (T116.mp hGoldieR).2
  have hsp : P25 R := T240 ⟨hI0, Or.inr hFinUnifDimR⟩
  have hsemilocal : P24 R := (T103.mp hsp).2
  have hperfL : P82.left R := T105.mpr ⟨hTnilpL, hsemilocal⟩
  have hpiRegular : P46 R := (T390_mirror.mp hperfL).1
  have hpiRegularOp : P46 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff R P46).mp hpiRegular
  exact (T241 (R := Rᵐᵒᵖ)).mpr ⟨hpiRegularOp, hNoethR⟩

end DartLean

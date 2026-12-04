/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P82.Def
public import LeanPool.Dart.Proofs.RingProperties.P148.Def
public import LeanPool.Dart.Proofs.RingTheorems.T105
public import LeanPool.Dart.Proofs.RingTheorems.T390

/-! # Database of Ring Theory logic entry 000389 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000389`: "ring is perfect on the right `<==>` ring is max ring on the right AND ring
is semilocal".

**Sidedness.** `PROP_000082` (perfect) and `PROP_000148` (max ring) both carry DART side code `3`
("on the right"), i.e. `.right` directly; `PROP_000024` (semilocal) is `symmetric: true` in DART,
so no suffix. The rule is `P82.right R ↔ P148.right R ∧ P24 R`.

**Chain.**

* `⟹`: `T390` (Tuganbaev's π-regular/orthogonally-finite/max-ring characterization of right
  perfect rings, *Rings Close to Regular*, Remark 26.5) supplies the `P148.right R` conjunct
  directly out of `P82.right R`; `T105_right` unfolds Lean's definition of perfectness by
  the right-handed version of Bass's criterion and supplies the `P24 R` conjunct.
* `←`: `T388` (Hamsher's theorem) upgrades the max-ring hypothesis `P148.right R` to
  `P97.right R` (right T-nilpotence of `J(R)`), and `T105_right` repackages
  `P97.right R ∧ P24 R` as `P82.right R`. -/
@[dart_ring_theorem]
theorem T389 : P82.right R ↔ P148.right R ∧ P24 R := by
  constructor
  · intro h
    exact ⟨(T390.mp h).2.1, (T105_right.mp h).2⟩
  · rintro ⟨hmax, hsemi⟩
    exact T105_right.mpr ⟨T388 hmax, hsemi⟩

end DartLean

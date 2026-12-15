/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P82.Def
public import LeanPool.Dart.Proofs.RingProperties.P148.Def
public import LeanPool.Dart.Proofs.RingProperties.P39.Def
public import LeanPool.Dart.Proofs.RingProperties.P45.Def
public import LeanPool.Dart.Proofs.RingTheorems.T104
public import LeanPool.Dart.Proofs.RingTheorems.T125
public import LeanPool.Dart.Proofs.RingTheorems.T390

/-! # Database of Ring Theory logic entry 000391 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000391`: "ring is perfect on the right `<==>` ring is max ring on the right AND ring
is orthogonally finite AND ring is strongly π-regular".

**Sidedness.** `PROP_000082` (perfect) and `PROP_000148` (max ring) both carry DART side code `3`
("on the right"); `PROP_000039` (orthogonally finite) and `PROP_000045` (strongly π-regular) are
`symmetric: true` in DART. The rule is `P82.right R ↔ P148.right R ∧ P39 R ∧ P45 R`.

**Chain**, reusing `T390` (Tuganbaev's characterization `P82.right R ↔ P46 R ∧ P148.right R ∧
P39 R`, where `P46` is plain π-regular):

* `⟹`: `T390.mp` supplies the `P148.right`/`P39` conjuncts directly; `T104` (a one-sided
  perfect ring is strongly π-regular, via the powers case of Bass's Theorem P plus Dischinger's
  side-symmetry) supplies `P45 R` from `P82.right R`.
* `←`: `T125` (Azumaya/Dischinger: strongly π-regular implies π-regular) downgrades `P45 R` to
  `P46 R`, and `T390.mpr` repackages. -/
@[dart_ring_theorem]
theorem T391 : P82.right R ↔ P148.right R ∧ P39 R ∧ P45 R := by
  constructor
  · intro h
    obtain ⟨_, hmax, horth⟩ := T390.mp h
    exact ⟨hmax, horth, T104 (Or.inr h)⟩
  · rintro ⟨hmax, horth, h45⟩
    exact T390.mpr ⟨T125 h45, hmax, horth⟩

end DartLean

/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingTheorems.T50
public import LeanPool.Dart.RingTheorems.T65
public import LeanPool.Dart.Proofs.RingTheorems.T10
public import LeanPool.Dart.Proofs.RingTheorems.T42
public import LeanPool.Dart.Proofs.RingTheorems.T49
public import LeanPool.Dart.Proofs.RingTheorems.T51
public import LeanPool.Dart.Proofs.RingTheorems.T56
public import LeanPool.Dart.Proofs.RingTheorems.T139
public import LeanPool.Dart.Proofs.RingTheorems.T142
public import LeanPool.Dart.Proofs.RingTheorems.T254

/-! # Database of Ring Theory logic entry 000601 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- Left-handed core of `T601`: a left PID is exactly a left Noetherian left fir.

`⟹`: a left PID is a left PIR (`T50`), hence left Noetherian (`T49`), and a left fir
(`T51`).  `←`: a left fir is a semifir (`T139`), hence a domain (`T142`), hence reduced
(`T65`) and so semiprime (`T42`); left Noetherian gives left Goldie (`T10`), so the ring is
left Ore (`T254`), a left Ore domain (`T56`), and with left fir a left PID (`T51`). -/
theorem T601_mirror : P65.left R ↔ P64.left R ∧ P93.left R := by
  constructor
  · intro h
    exact ⟨(T49.mp (T50.mp h).2).1, (T51.mp h).2⟩
  · rintro ⟨h64, h93⟩
    have h8 : P8 R := T142 (T139 (Or.inl h93))
    have h11 : P11 R := (T42.mp (T65 h8)).2
    have h94 : P94.left R := T254 ⟨T10 h64, h11⟩
    exact T51.mpr ⟨T56.mpr ⟨h94, h8⟩, h93⟩

/-- DART `LOG_000601`: *"ring is principal ideal domain on the right `<==>` ring is Noetherian on
the right AND ring is free ideal ring on the right."*

**Citation.** `CITE_000411` = `PUB_000011` (P. M. Cohn, *Free Ideal Rings and Localization in
General Rings*, Cambridge, 2006), Proposition 2.2.2, p. 111.

The rule is a consequence of DaRT's existing rules; see `T601_mirror`.

**Sides.** Every atom carries side `3`, so all three are `.right`; proved from the left-handed
core at `Rᵐᵒᵖ`. -/
@[dart_ring_theorem]
theorem T601 : P65.right R ↔ P64.right R ∧ P93.right R := T601_mirror (R := Rᵐᵒᵖ)

end DartLean

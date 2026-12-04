/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P112.Def
public import LeanPool.Dart.Proofs.RingProperties.P87.Def

/-! # Database of Ring Theory logic entry 000330 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000330`: *"ring is Prüfer domain AND ring is commutative `===>` ring is coherent
on the right."* Citation `CITE_000009` → Lam, *Lectures on Modules and Rings*, GTM 189, p. 146.

`PROP_000112` (Prüfer domain) and `PROP_000001` (commutative) both carry DART side code `0` and
are `SymmetricRingProperty`s (`P112 R`, `P1 R`); `PROP_000087` (coherent) carries side code `3`
("on the right"), i.e. `P87.right R`.

**This turns out to need none of the eleven `LOG_*` rules in the redundancy certificate** — the
SAT solver's `derived_from` set is only a *sufficient* combination of core facts, not a minimal
or canonical one, and here a shorter route through Mathlib's general module theory closes the gap
directly:

* `P112 R` unfolds (via `SymmetricRingProperty.ofCommRingProperty`) to `IsDomain R ∧ ∀ I : Ideal
  R, I.FG → Module.Projective R I` — Prüfer domains are *by definition* exactly the commutative
  domains whose finitely generated ideals are projective.
* `P87.left R` asks for exactly the same finitely generated ideals to be *finitely presented*,
  which is weaker: `Module.finitePresentation_of_projective` (`Mathlib.Algebra.Module.
  FinitePresentation`) says a finitely generated **projective** module over *any* ring is finitely
  presented, with no commutativity or Noetherian hypothesis needed. Applied to each ideal `I`
  (finite as a module since `I.FG`, projective by the Prüfer hypothesis), this gives `P87.left R`
  outright.
* Converting `.left` to `.right` uses `RingProperty.left_iff_right_of_isMulCommutative`, since `R`
  is commutative. -/
@[dart_ring_theorem]
theorem T330 : P112 R ∧ P1 R → P87.right R := by
  rintro ⟨hprufer, hcomm⟩
  have hcommMul : IsMulCommutative R := hcomm
  obtain ⟨_hcommW, _hdom, hproj⟩ := hprufer
  have hP87L : P87.left R := by
    intro I hI
    have hfin : Module.Finite R I := ⟨(Submodule.fg_top I).mpr hI⟩
    have hprojI : Module.Projective R I := hproj I hI
    exact Module.finitePresentation_of_projective R I
  exact (RingProperty.left_iff_right_of_isMulCommutative hcommMul).mp hP87L

end DartLean

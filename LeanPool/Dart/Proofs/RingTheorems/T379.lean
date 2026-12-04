/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P12.Def
public import LeanPool.Dart.Proofs.RingProperties.P75.Def
public import LeanPool.Dart.Proofs.Socle.VRing

/-! # Database of Ring Theory logic entry 000379 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- The left-handed half of `T379`: a strongly regular ring is a left V ring.

Proved via `DartLean.sInf_coatoms_eq_bot_of_stronglyRegular` in `DartLean/Slop/Socle/VRing.lean`:
for `x ≠ 0` in `M` pick (Zorn) a submodule `N` maximal with respect to `x ∉ N`; in `M ⧸ N`
every nonzero submodule contains `xBar`, and strong regularity (via *centrality of idempotents in
a reduced ring*) forces `ann(xBar)` to annihilate all of `M ⧸ N`, whence `M ⧸ N` is simple and `N`
is a coatom avoiding `x`. -/
theorem T379_left (h : P12 R) : P75.left R := by
  dsimp [P12, P75, RingProperty.left] at h ⊢
  obtain ⟨hreg, hred⟩ := h
  exact fun M _ _ => sInf_coatoms_eq_bot_of_stronglyRegular hreg M

/-- DART `LOG_000379`: *"ring is strongly regular `===>` ring is V ring on the left and right"*.

`P12` (strongly regular = von Neumann regular + reduced) is a `SymmetricRingProperty`; `P75`
(V ring) is a plain `RingProperty` formalized on the left, so DART's "on the left and right"
(side code 1) is `P75.left R ∧ P75.right R`. Because `P12` is symmetric, the right-hand half is
the left-hand statement applied to `Rᵐᵒᵖ`, so the whole content is `T379_left`.

The statement is true: a strongly regular ring is a subdirect product of division
rings, all of its one-sided ideals are two-sided, and every left ideal is an intersection of
maximal left ideals — Villamayor's criterion for a left V ring (Goodearl, *von Neumann Regular
Rings*, Ch. 3; Michler–Villamayor, *On rings whose simple modules are injective*, J. Algebra 25
(1973) 185–201). -/
@[dart_ring_theorem]
theorem T379 : P12 R → P75.left R ∧ P75.right R := by
  intro h
  exact ⟨T379_left h, T379_left (R := Rᵐᵒᵖ) ((P12.symmetric_iff R).mp h)⟩

end DartLean

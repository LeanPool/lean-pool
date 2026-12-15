/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Injectivity.PInjective
public import LeanPool.Dart.Proofs.RingTheorems.T37

/-! # `T617` — a reduced right P-injective ring is strongly regular

DART `LOG_000617`: *"ring is reduced AND ring is principally injective on the right ===> ring is
strongly regular"* (`CITE_000729`: W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*,
Cambridge Tracts in Math. 158 (2003), Example 5.7, p. 98).  Side code `3` is transcribed
literally as `.right`; the left-handed form `P12_of_P10_of_P95_left` holds too, so the rule
is in fact side-independent.

Proof (left form): in a reduced ring `l(a²) = l(a)` (`y a a = 0 ⟹ a (y a) = 0 ⟹ (y a)² = 0`),
so left P-injectivity gives `a ∈ r(l(a)) = r(l(a²)) = a²R`, i.e. `a = a² c` — strong regularity
(`T37_strongly_regular_iff`). -/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-- Reduced ∧ left P-injective ⟹ strongly regular. -/
theorem P12_of_P10_of_P95_left (hred : P10 R) (hp : P95.left R) : P12 R := by
  have : IsReduced R := hred
  refine T37_strongly_regular_iff.mp fun a => ?_
  obtain ⟨c, hc⟩ := (P95_iff R).mp hp (a ^ 2) a fun y hy => by
    have h1 : y * a * a = 0 := by rw [mul_assoc, ← sq, hy]
    have h2 : a * (y * a) = 0 := DartLean.IsReduced.mul_eq_zero_comm this h1
    have h3 : (y * a) ^ 2 = 0 := by rw [sq, mul_assoc, h2, mul_zero]
    exact IsReduced.eq_zero _ ⟨2, h3⟩
  exact ⟨c, hc⟩

/-- DART `LOG_000617`: *reduced ∧ right P-injective ⟹ strongly regular*. -/
@[dart_ring_theorem]
theorem T617 : P10 R ∧ P95.right R → P12 R := fun ⟨hred, hp⟩ =>
  (SymmetricRingProperty.symmetric_iff R P12).mpr
    (P12_of_P10_of_P95_left (R := Rᵐᵒᵖ) (P10.symmetric hred) hp)

end DartLean

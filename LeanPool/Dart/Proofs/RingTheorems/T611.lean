/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P79.Def
public import LeanPool.Dart.Proofs.RingProperties.P25.Def
public import LeanPool.Dart.Proofs.RingProperties.P11.Def
public import LeanPool.Dart.RingProperties.P71.Def
public import LeanPool.Dart.Proofs.FPF.SemiperfectSemiprimeFPF

/-! # Database of Ring Theory logic entry 000611 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000611`: *"ring is finitely pseudo-Frobenius on the right AND ring is semiprime
AND ring is semiperfect `===>` ring is semihereditary on the left and right."*

**Citation.** `CITE_000720` = `PUB_000027` (C. Faith and S. Page, *FPF Ring Theory: Faithful
Modules and Generators of Mod-R*, LMS Lecture Note Series 88, Cambridge, 1984),
Proposition 3.25: such a ring is a finite product of matrix rings over (two-sided) valuation
domains, hence semihereditary on both sides.

**Proof** (`DartLean/Slop/FPF/SemiperfectSemiprimeFPF.lean`, elementwise, no Krull–Schmidt and no
quotient rings).  On `Rᵐᵒᵖ` (left FPF):
* FP 3.4 engine (`SPFPF.exists_central_idem`): in a semiprime left FPF ring the right annihilator
  of a two-sided ideal `T` is `Ru` for a central idempotent `u` (`R/T × R/r(T)` is faithful).
* Each local idempotent `e` of the semiperfect decomposition `1 = ∑ cᵢ` gets a *block* `f`
  (central, `e f = e`, `f ∈ ReR`, `SPFPF.exists_isBlock`); the block is prime
  (`SPFPF.eq_zero_or_eq_zero`), and FPF applied to `R ⧸ L × R(1-f)` shows `R e` uniform and
  `eRe` a left chain domain (`SPFPF.uniform`, `corner_mul_eq_zero`, `corner_chain`; this is
  FP 2.1A–2.1C), hence left semihereditary.
* `e` is full in its block, so the block is Morita equivalent to `eRe` (`MP1_P71`), and `R` is
  the finite product of its blocks (`MP5_P71`): `R` is left semihereditary (`SPFPF.P71_left`).
* The other side is Small's theorem (`isLeftSemihereditaryRing_of_op_of_orthogonallyFinite`):
  matrix rings over a semiperfect ring are semiperfect, hence orthogonally finite. -/
@[dart_ring_theorem]
theorem T611 : P79.{u}.right R ∧ P11 R ∧ P25 R → P71.left R ∧ P71.right R := by
  rintro ⟨h79, h11, h25⟩
  have hright : P71.right R :=
    SPFPF.P71_left (R := Rᵐᵒᵖ) (P11.symmetric h11) h79 (P25.symmetric h25)
  refine ⟨isLeftSemihereditaryRing_of_op_of_orthogonallyFinite hright fun n => ?_, hright⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rintro ⟨g, -, hg⟩
    exact hg 0 (Subsingleton.elim _ _)
  · exact orthogonallyFinite_of_isArtinianRing_quotient (MP2_P25 n hn h25).1

end DartLean

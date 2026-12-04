/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P10.Def
public import LeanPool.Dart.Proofs.RingProperties.P6.Def
public import LeanPool.Dart.Proofs.RingTheorems.T1
public import LeanPool.Dart.Proofs.RingTheorems.T42
public import LeanPool.Dart.Proofs.RingTheorems.T112
public import LeanPool.Dart.Proofs.RingTheorems.T261

/-! # Database of Ring Theory logic entry 000320 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000320`: "ring is commutative AND ring is semiprimitive ===> ring is reduced".

Derived entirely from rules already formalized in this repo, along the two independent strands
that `T42` (`P10 ↔ P34 ∧ P11`, reduced ↔ 2-primal ∧ semiprime) needs:

* 2-primal comes from commutativity alone:
  `T1` (`P1 → P84.left`, commutative ⟹ duo) then `T112` (duo on one side ⟹ semicommutative)
  then `T195` (semicommutative ⟹ 2-primal).
* semiprime comes from semiprimitivity alone: `T261` (`P21 ∧ P11 ↔ P6`, nilpotent radical ∧
  semiprime ↔ semiprimitive), read right-to-left and projected onto its second component.

Note that neither strand uses both hypotheses, so this rule is strictly weaker than the pair of
facts it is assembled from — commutative ⟹ 2-primal and semiprimitive ⟹ semiprime. -/
@[dart_ring_theorem]
theorem T320 : P1 R ∧ P6 R → P10 R := by
  rintro ⟨h₁, h₆⟩
  exact T42.mpr ⟨T195 (T112 (Or.inl (T1 h₁).1)), (T261.mpr h₆).2⟩

end DartLean

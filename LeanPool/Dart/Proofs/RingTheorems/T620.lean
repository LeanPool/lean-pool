/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P7.Def
public import LeanPool.Dart.Proofs.RingProperties.P72.Def
public import LeanPool.Dart.Proofs.RingProperties.P73.Def
public import LeanPool.Dart.Proofs.RingProperties.P110.Def
public import LeanPool.Dart.Proofs.Annihilators.CentralCover
public import LeanPool.Dart.Proofs.RingTheorems.T460
public import LeanPool.Dart.Proofs.RingTheorems.T61

/-! # `T620` — a right nonsingular, right CS ring is Baer

DART `LOG_000620`: *"ring is nonsingular on the right AND ring is CS on the right ===> ring is
Baer"* (`CITE_000731`: A. W. Chatters and S. M. Khuri, *Endomorphism rings of modules over
non-singular CS rings*, J. London Math. Soc. (2) **21** (1980), 434–444, Theorem 2.1, p. 435).
The same statement is G. F. Birkenmeier, J. K. Park and S. T. Rizvi, *Extensions of Rings and
Modules*, Birkhäuser (2013), Theorem 3.3.1 / Example 3.1.4(v).

Side code `3` is transcribed literally as `.right`; the left–right mirror
`DartLean.P7_of_P110_left_of_P73_left` holds too.  `T620_rickart` replaces *right
nonsingular* by *right Rickart* (BPR Exercise 3.3.6, Birkenmeier–Kim–Park).  That is no new rule:
right Rickart ⟹ right nonsingular is DaRT's own `LOG_000061` (`T61`).

Proof (left-handed): in a left nonsingular ring every left annihilator is a closed left ideal;
CS puts `l(X)` essentially inside a summand `R e`, and closedness gives `l(X) = R e`
(`exists_isIdempotentElem_leftAnnihilator`).  Baer is left–right symmetric (`P7` is a
`SymmetricRingProperty`), so the right-handed hypotheses are handled by passing to `Rᵐᵒᵖ`. -/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-- **Left-handed core of `T620`**: a left CS, left nonsingular ring is Baer. -/
theorem P7_of_P110_left_of_P73_left (h110 : P110.left R) (h73 : P73.left R) : P7 R := by
  intro X
  obtain ⟨e, he, hmem⟩ :=
    exists_isIdempotentElem_leftAnnihilator h73 (isCSRing_of_P110 h110) X
  refine (P7.isCompl_iff_eq_span _).mpr ⟨e, he, ?_⟩
  ext r
  rw [hmem, Ideal.mem_span_singleton']
  exact ⟨fun h => ⟨r, h⟩, fun ⟨a, ha⟩ => by rw [← ha, mul_assoc, he.eq]⟩

/-- DART `LOG_000620` (Chatters–Khuri, Thm 2.1): a right nonsingular, right CS ring is Baer. -/
@[dart_ring_theorem]
theorem T620 : P73.right R ∧ P110.right R → P7 R :=
  fun ⟨h73, h110⟩ => (SymmetricRingProperty.symmetric_iff' R P7).2
    (P7_of_P110_left_of_P73_left (R := Rᵐᵒᵖ) h110 h73)

/-- BPR Exercise 3.3.6: a right CS, right Rickart ring is Baer (and right nonsingular).  This is
`T620` composed with DaRT's `LOG_000061` (right Rickart ⟹ right nonsingular). -/
theorem T620_rickart (h110 : P110.right R) (h72 : P72.right R) :
    P7 R ∧ P73.right R :=
  have h73 : P73.right R := T61 (R := Rᵐᵒᵖ) h72
  ⟨T620 ⟨h73, h110⟩, h73⟩

end DartLean

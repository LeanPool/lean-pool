/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P7.Def
public import LeanPool.Dart.Proofs.RingTheorems.T100004

/-! # `T621` — an orthogonally finite right Rickart ring is Baer

DART `LOG_000621`: *"ring is orthogonally finite AND ring is Rickart on the right ===> ring is
Baer"* (`CITE_000732`: T. Y. Lam, *Lectures on Modules and Rings*, GTM 189, Springer (1999),
Theorem (7.55), p. 263, Small's theorem: in a ring with no infinite orthogonal set of nonzero
idempotents, Baer ↔ right Rickart ↔ left Rickart).

Side code `3` is transcribed literally as `.right`.  We also prove the full equivalence of the
source under orthogonal finiteness, with Rickart on either side (`T621_iff`, `T621_iff_left`);
the converse `Baer ⟹ Rickart` is already in DaRT.

All the work is `T100004Aux.exists_isIdempotentElem_leftAnnihilator` (Small's Theorem 1,
`DartLean/Slop/Annihilators/Rickart.lean` + `T100004.lean`). -/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-- Left-handed form: orthogonally finite ∧ left Rickart ⟹ Baer. -/
theorem P7_of_P39_of_P72_left (horth : P39 R) (hrick : P72.left R) : P7 R := by
  have hR := T100045Aux.p_72_left_iff_isLeftRickartRing.mp hrick
  refine P7_left_iff_exists_isIdempotentElem.mpr fun X => ?_
  obtain ⟨e, he, hx⟩ := T100004Aux.exists_isIdempotentElem_leftAnnihilator hR horth X
  exact ⟨e, he, (T100004Aux.eq_span_singleton_iff he _).mpr fun y => hx y⟩

/-- DART `LOG_000621` (side codes `0, 3 ⟹ 0`): *orthogonally finite ∧ right Rickart ⟹ Baer*. -/
@[dart_ring_theorem]
theorem T621 : P39 R ∧ P72.right R → P7 R := by
  rintro ⟨horth, hrick⟩
  exact P7_of_P39_of_P72_left horth (T100004_right ⟨horth, hrick⟩)

/-- Baer ⟹ left Rickart (the left annihilator of `{x}` is a summand). -/
theorem P72_left_of_P7 (h : P7 R) : P72.left R := by
  intro x
  rw [ker_mulRight_eq_leftAnnihilator]
  exact h {x}

/-- Lam (7.55) in full: under orthogonal finiteness, Baer ↔ left Rickart. -/
theorem T621_iff_left (horth : P39 R) : P7 R ↔ P72.left R :=
  ⟨P72_left_of_P7, P7_of_P39_of_P72_left horth⟩

/-- Lam (7.55) in full: under orthogonal finiteness, Baer ↔ right Rickart. -/
theorem T621_iff (horth : P39 R) : P7 R ↔ P72.right R :=
  ⟨fun h => P72_left_of_P7 (R := Rᵐᵒᵖ) ((P7.symmetric_iff R).mp h),
    fun h => T621 ⟨horth, h⟩⟩

end DartLean

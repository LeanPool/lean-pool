/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module
public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Shared.Rank

/-! Rank and specialization. -/

namespace Matrix

variable {m n K : Type*} [Fintype m] [Finite n] [Field K]
variable {R L : Type*} [CommRing R] [Field L]

omit [Fintype m] in
/-- Rank can only drop on specializing from one field-valued point to another. -/
public lemma rank_map_le_of_ker_le [Finite m] (M : Matrix m n R) (f : R →+* K) (g : R →+* L)
    (h : RingHom.ker f ≤ RingHom.ker g) : (M.map g).rank ≤ (M.map f).rank := by
  let := Fintype.ofFinite m
  let := Fintype.ofFinite n
  obtain ⟨r, c, hne⟩ := ((M.map g).le_rank_iff_minor _).mp le_rfl
  refine ((M.map f).le_rank_iff_minor _).mpr ⟨r, c, fun he => hne ?_⟩
  exact (g.map_det (M.submatrix r c)).symm.trans (RingHom.mem_ker.mp
    (h (RingHom.mem_ker.mpr ((f.map_det (M.submatrix r c)).trans he))))

omit [Fintype m] in
public lemma rank_map_le_of_injective [Finite m] (M : Matrix m n R) (f : R →+* K) (g : R →+* L)
    (h : Function.Injective f) : (M.map g).rank ≤ (M.map f).rank := by
  let := Fintype.ofFinite m
  let := Fintype.ofFinite n
  exact M.rank_map_le_of_ker_le f g (by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp h]
    exact bot_le)

end Matrix

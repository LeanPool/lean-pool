/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Ring.Semireal.Defs
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.Periods.FiniteBesselGroup

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Transfer of Bessel and Fourier–Jacobi periods under a theta lift (one unfolding step)
(known result; see Lib.Weil.Periods.UnfoldingStep).

This file: Minus the additive valuation, −ord_w, of a finite idele. The base point T: degree,
invariance modulo degree zero, T*T equals the shift. -/

@[expose] public section

namespace GRH

/-- For a finite idele x, the integer −ord_w(x): the logarithm of its multiplicative valuation
at w, equal to −1 on a uniformiser. -/
noncomputable def ideleLogVal {E} [Field E] [NumberField E] (x : (𝔸f E)ˣ) w :=
  (Valued.v (x.val w)).log

attribute [-instance] IsAddTorsionFree.of_isDomain_charZero instCharZeroOfIsSemireal

attribute [local simp] HasDegreeGe Grading.stringMap Grading.mem_besselGroup_iff entrywise

variable {E ι ι' X X' : Type} [Field E] [CMType E] [Fintype ι] [Fintype ι'] [Fintype X] [Fintype X']
  {s ε ε' N} {V : Space E ι ε} {V' : Space E ι' ε'} (Y : Grading V N X s) {Y' :
  Grading V' N X' (s - 1)}

omit [Fintype X] [Fintype X'] in
lemma Grading.hasDegreeGe_neg_one_stringMap : HasDegreeGe Y'.gradeOf Y.gradeOf (-1)
  (Y.stringMap Y') := by simp [reindex_equiv Y.indexEquiv, reindex_equiv Y'.indexEquiv]; lia

omit [Fintype X] [Fintype X'] in
/-- Let s' = s − 1. For g in `Grading.besselGroup` of Y and δ in that of Y', the map δTg − T has
degree at least 0, where T = `Grading.stringMap` and δ, g are read in rational coordinates. -/
lemma Grading.hasDegreeGe_zero_mul_stringMap_mul_sub {g δ} :
    g ∈ Y.besselGroup → δ ∈ Y'.besselGroup → HasDegreeGe Y'.gradeOf Y.gradeOf 0
  (V'.ratCoordMatrix δ * (Y.stringMap Y' * V.ratCoordMatrix g) - Y.stringMap Y') := by
  let : Fintype X := Fintype.ofInjective (Y.indexEquiv ∘ Sum.inl)
    (Y.indexEquiv.injective.comp Sum.inl_injective)
  let : Fintype X' := Fintype.ofInjective (Y'.indexEquiv ∘ Sum.inl)
    (Y'.indexEquiv.injective.comp Sum.inl_injective)
  simp only [mem_besselGroup_iff, Matrix.one_apply, reindex_equiv Y.indexEquiv,
    Equiv.symm_apply_apply, Sum.forall, gradeOf_inl, Sum.isRight_inl, Bool.false_eq_true,
    or_false, gradeOf_inr, Sum.isRight_inr, or_true, forall_const, EmbeddingLike.apply_eq_iff_eq,
    Std.le_refl, Sum.inl.injEq, IsEmpty.forall_iff, implies_true, Int.sub_nonneg,
    Order.le_sub_one_iff, reduceCtorEq, ↓reduceIte, true_and, tsub_le_iff_right, zero_add,
    Sum.inr.injEq, reindex_equiv Y'.indexEquiv, HasDegreeGe, add_zero, stringMap, ne_eq,
    mul_ite, mul_neg, ite_mul, one_mul, mul_one, Matrix.sub_apply, entrywise, Matrix.map_apply,
    Matrix.submatrix_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply,
    map_zero, zero_mul, Finset.sum_const_zero, Matrix.fromBlocks_apply₁₂, mul_zero,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, sub_eq_zero,
    lt_self_iff_false, Int.sub_pos, sub_neg, Order.sub_one_lt_iff, and_imp]
  repeat' first | intro _ | constructor | grind [Finset.sum_eq_zero] | rw
    [Fintype.sum_eq_single ‹_›]

omit [Fintype X] [Fintype X'] in
/-- For s' = s − 1, 𝐓*𝐓 is the shift `Grading.shift` of Y (X ↦ 0, e_i ↦ c·e_{i+1}, times −N at grade
0 and −Nc at grade 1); if Y, Y' have the same c, 𝐓𝐓* is the shift of Y'. -/
lemma Grading.formAdjoint_stringMap_mul_stringMap : V.formAdjoint V' (Y.stringMap Y') * Y.stringMap
  Y' = Y.shift ∧ (Y'.c = Y.c → Y.stringMap Y' * V.formAdjoint V' (Y.stringMap Y') =
  Y'.shift) := by
  let : Fintype X := Fintype.ofInjective (Y.indexEquiv ∘ Sum.inl)
    (Y.indexEquiv.injective.comp Sum.inl_injective)
  let : Fintype X' := Fintype.ofInjective (Y'.indexEquiv ∘ Sum.inl)
    (Y'.indexEquiv.injective.comp Sum.inl_injective)
  cases s <;> simp [reindex_equiv Y.indexEquiv, reindex_equiv Y'.indexEquiv, Fin.sum_univ_castSucc,
    shift, ne_of_lt, apply_ite toAdele, Fin.forall_fin_succ', Fin.val_inj]
  simp [Y.formAdjoint_apply Y', apply_ite star, gradedGram, stringReversal]
  grind -etaStruct (splits := 20) [Y.N_spec]

end GRH

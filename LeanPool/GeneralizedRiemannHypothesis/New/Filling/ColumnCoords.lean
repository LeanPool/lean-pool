/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.PoincareSeries

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Set-up for this proof: dictionaries between two encodings of the same objects.

This file: Dictionary between adelic groups and frame coordinates; columns in orthonormal
coordinates. -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

open Equiv Grading Matrix

namespace Filling.Fits

attribute [local simp] adelicEquiv adelicToFin inclHFin basisScale inclX Shape.besselIndexEquiv
  U.map U.reindex U.sum Units.ext_iff toBesselH

variable {E 𝔰} [Field E] [CMType E] {S : Filling E 𝔰} {ε l kw V Y η} [Frame 𝔰 ε]
  (h : S.Fits V l kw Y η)

lemma mem_unipotent_iff {g} : (g ∈ Y.unipotent ↔ h.adelicEquiv g ∈ besselU) ∧ (g ∈ Y.besselGroup ↔
  h.adelicEquiv g ∈ besselS) := by constructor <;> apply forall₂_congr <;> simp! [h.index_eq,
  gradeOf, FI.level, Functor.map, Space.ratCoordMatrix] <;> grind-ring -linarith

lemma adelicToFin_adelicEquiv_inclX a : S.adelicToFin (h.adelicEquiv (Y.inclX a)) =
  S.inclHFin a.2 := by
  simp only [adelicToFin, U.map, adelicEquiv, inclX, U.reindex, h.index_eq,
    Shape.besselIndexEquiv, MulEquiv.toEquiv_eq_coe, MulEquiv.toMonoidHom_eq_coe,
    MulEquiv.toMonoidHom_trans, U.sum, MonoidHom.coe_comp, MonoidHom.coe_ofClass,
    MulEquiv.coe_mk, Function.comp_apply, MonoidHom.prod_apply, MonoidHom.one_apply,
    MonoidHom.codRestrict_apply, MonoidHom.coe_prodMap, Subgroup.coe_subtype,
    Prod.map_apply, OneMemClass.coe_one, subtypeEquiv_apply, EquivLike.coe_coe,
    MulEquiv.trans_apply, MulEquiv.apply_symm_apply, MulEquiv.subgroupCongr_apply,
    inclHFin, toBesselH, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq, Units.ext_iff,
    GeneralLinearGroup.val_map_apply, val_reindexGL_apply, val_blockGL_apply,
    Units.val_one, one_classical, symm_symm, coe_ofBijective, RingHom.coe_snd,
    Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk, ← ext_iff, map_apply, submatrix_apply,
    Sum.forall, Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₂₂, Matrix.one_apply,
    Fin.mk.injEq, apply_ite Prod.snd, Prod.snd_one, Prod.snd_zero, fromBlocks_apply₁₁,
    fromBlocks_apply₂₁, Matrix.zero_apply, fromBlocks_apply₁₂, implies_true,
    ite_eq_right_iff, one_ne_zero, imp_false, forall_const, true_and, and_true,
    and_self]
  and_intros <;> intros <;> first | rfl | grind

lemma finiteEquiv_inclX a : h.finiteEquiv (Y.inclX a).2 = S.inclHFin a.2 := by
  rw [finiteEquiv_eq_adelicToFin, adelicToFin_adelicEquiv_inclX,
      ((h.central _).map _).inv_mul_cancel]

lemma adelicToInf_inclX a : S.adelicToInf (h.adelicEquiv (Y.inclX a)) = (toBesselH 𝔰 1 ⟨a.1 ·,
  @signMatrix_one .. ▸ (a.1 _).property⟩) := by
  ext _ (_ | (_ | _) | _) (_ | (_ | _) | _) <;>
    simp only [adelicEquiv, inclX, U.reindex, h.index_eq, Shape.besselIndexEquiv,
      MulEquiv.toEquiv_eq_coe, MulEquiv.toMonoidHom_eq_coe, MulEquiv.toMonoidHom_trans,
      U.sum, MonoidHom.coe_comp, MonoidHom.coe_ofClass, MulEquiv.coe_mk,
      Function.comp_apply, MonoidHom.prod_apply, MonoidHom.one_apply,
      MonoidHom.codRestrict_apply, MonoidHom.coe_prodMap, Subgroup.coe_subtype,
      Prod.map_apply, OneMemClass.coe_one, subtypeEquiv_apply, EquivLike.coe_coe,
      MulEquiv.trans_apply, MulEquiv.apply_symm_apply, adelicToInf_apply,
      MulEquiv.subgroupCongr_apply, val_reindexGL_apply, val_blockGL_apply, Units.val_one,
      one_classical, symm_symm, coe_ofBijective, submatrix_apply, Sum.elim_inl,
      fromBlocks_apply₂₂, Matrix.one_apply, Fin.mk.injEq, apply_ite Prod.fst, Prod.fst_one,
      Prod.fst_zero, ite_apply, Pi.one_apply, Pi.zero_apply, basisScale,
      Complex.ofReal_div, Complex.ofReal_pow, tsub_self, pow_zero, one_div,
      Complex.ofReal_inv, ite_mul, one_mul, zero_mul, toBesselH, Units.coe_map,
      MonoidHom.coe_mk, OneHom.coe_mk, fromBlocks_apply₁₁, Sum.elim_inr,
      fromBlocks_apply₂₁, Matrix.zero_apply, inv_div, fromBlocks_apply₁₂, ite_eq_right_iff,
      div_eq_zero_iff, inv_eq_zero, Complex.ofReal_eq_zero, Nat.cast_nonneg,
      Real.sqrt_eq_zero, Nat.cast_eq_zero, N_prime, Nat.Prime.ne_zero, pow_eq_zero_iff',
      kappa_ne_zero, ne_eq, false_and, or_self, imp_false, Pi.inv_apply, div_one,
      one_ne_zero, not_false_eq_true, div_self, mul_one, div_inv_eq_mul,
      isUnit_iff_ne_zero, IsUnit.div_mul_cancel, mul_eq_zero] <;>
    first | rfl | lia | (split_ifs <;> simp_all; lia)

/-- A linear isomorphism A from Weyl coordinates of type kw to Bessel coordinates with Av·W(gy)
= A(S_kw(gᵀ)v)·W(y) for g in ∏_v U(X₀), W the Bessel function, S_kw the Schur matrix. -/
noncomputable def weylBesselEquiv : {A : _ ≃ₗ[ℂ] _ // ∀ (g : _ → _) y v, A v ⬝ᵥ S.besselFn (σ :=
  .full)
  ((toBesselH 𝔰 1 <| g ·) * y) = A (schur kw (fun w ↦ (g w).val.valᵀ) *ᵥ v) ⬝ᵥ S.besselFn (σ :=
      .full) y}
    := by
  choose A A' _ _ t using (h.isBessel · |>.equiv_schur)
  let e := (funUnique Unit (WeylIndex 𝔰.κ kw)).symm.trans (piComm _)
  use toLinearEquivRight'OfInv (?_ : (kroneckerPi A').submatrix id e * (kroneckerPi A).submatrix e
    id = 1) ?_
  all_goals
    first
    | solve | simp [← coe_refl, ← kroneckerPi_mul, *]
    | simp only [toBesselH, MonoidHom.codRestrict_apply, MonoidHom.coe_comp,
        Subgroup.coe_subtype, Function.comp_apply]
  intros; rw [← vecMul_transpose]; repeat erw [← dotProduct_mulVec]
  congr 1; ext; simpa [mulVec_eq_sum, Fintype.prod_sum, reindex_equiv e,
    schur_apply_eq_prod (κ := kw)] using! congr(∏ v, $(t v ..) _)

/-- The isomorphism from algebraic forms of weight (kw, 0) and level Kc on U(X₀) to ℓ²(classes ×
coordinates): evaluate at class representatives, then change coordinates by
`Filling.Fits.weylBesselEquiv`. -/
noncomputable def columnCoords : levelSpace (algFormRep kw 0) S.columnLevel ≃ₗ[ℂ] EuclideanSpace ℂ
  (S.Classes × S.BesselCoord) := freeLevelEquiv _ _ 1 S.aut_columnLevel ≪≫ₗ .piCongrRight (fun _ ↦
  h.weylBesselEquiv.val) ≪≫ₗ .symm (WithLp.linearEquiv .. ≪≫ₗ .curry ..)

end Filling.Fits

end GRH

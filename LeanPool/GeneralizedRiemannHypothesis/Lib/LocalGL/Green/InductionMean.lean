/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.LocalGL.Green.MackeyFormula

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Green's characters of GL_n(F_q) and the parabolic-induction ring (known result; see
Lib.LocalGL.Green.LabelDegree).

This file: Frobenius reciprocity between parabolic induction and block means on GL_n(F_q). -/

@[expose] public section

namespace GRH

open Finset Fint LinearMap Module MulAction Pointwise Submodule GeneralLinearGroup

attribute [local simp] LinearMap.ext_iff

variable {k V} [Field k] [Finite k] [AddCommGroup V] [Module k V] [Module.Finite k V] {F H} (n)

omit [Finite k] in
lemma Hall.simClassOf_out_eq_one_iff {a : End k V} : (∀ x, (simClassOf a).out.2 x = x) ↔ a = 1 :=
  (exists_equiv_simClassOf_out a).rec (by simp [·.surjective.forall, ← ·])

lemma Hall.rankInner_eq_classInner_simClassOf : rankInner (finrank k V) F H =
  @classInner (End k V)ˣ (F <| simClassOf ·.val) (H <| simClassOf ·.val) :=
  finMean_equiv (congrLinearEquiv _).toEquiv (by congr! <;> exact (Quot.sound ⟨_, rfl⟩).symm)

/-- For class functions F, H on matrices over the finite field k, the average over GL_ι(k) of
conj F(g) · H(g) is the inner product `Hall.rankInner` of F and H in rank |ι|. -/
lemma Hall.classInner_evalGL {ι} [Fintype ι] : @classInner (GL ι k) F.evalGL H.evalGL =
  rankInner (Fintype.card ι) F H := by simp_rw [← finrank_pi k, rankInner_eq_classInner_simClassOf,
  classInner, finMean_equiv Matrix.GeneralLinearGroup.toLin.toEquiv]; rfl

/-- Frobenius reciprocity for the induction product over a finite field k: the rank n pairing
⟨A∗B, X⟩ equals the sum over i + j = n of the rank i pairings of A with `Hall.skew` j B
X. -/
lemma Hall.rankInner_mul_eq_sum_skew (X A B : Hall k) :
    rankInner n (A * B) X = ∑ p ∈ antidiagonal n, rankInner p.1 A (skew p.2 B X) := by
  let d (U : Submodule k (Fin n → k)) := finrank k U
  have S g {U y} h (H : d y = _) := eq_of_le_of_finrank_eq (map_le_iff_le_comap.2 h)
    (((toLinearEquiv g).finrank_map_eq U).trans H.symm)
  rw [Nat.antidiagonal_eq_map, sum_map, rankInner, finMean, ← fun M ↦ (sum_comp (M · / (#_ : ℂ))
    d).trans (.symm (sum_congr (f := M) (Subset.antisymm (fun _ _ ↦ mem_image.2 ⟨_, mem_univ _,
    (finrank_range_of_inj (finrank_le_iff_exists_linearMap.1 (by aesop)).choose_spec).trans
    (finrank_fin_fun k)⟩) (by simp [subset_iff, (finrank_le _).trans, d])) (by simp [field])))]
  simp only [↓finsum_eq_sum_of_fintype, mul_simClassOf, map_sum, map_mul, sum_mul, sum_sigma',
    univ_sigma_univ, Nat.card_eq_fintype_card]
  let pairs : (Σ U : Submodule k (Fin n → k), stabilizer (GeneralLinearGroup k _) U) ≃
      Σ g : GeneralLinearGroup k (Fin n → k), StableSubspace g.val :=
    .mk (⟨_, _, map_le_iff_le_comap.1 ·.2.property.le⟩) fun ⟨g, U, h⟩ ↦ ⟨U, g, S _ h rfl⟩
  rw [← pairs.sum_comp, Fintype.sum_sigma, sum_div]
  congr with U
  have mem_orbit (Y : Submodule k (Fin n → k)) :
      d Y = d U ↔ Y ∈ orbit (GeneralLinearGroup k (Fin n → k)) U := by
    refine ⟨fun equal ↦ ?_, ?_⟩
    · obtain ⟨g, hg⟩ := exists_linearEquiv_restrict_eq (.ofFinrankEq U Y equal.symm)
      exact ⟨ofLinearEquiv g, S (ofLinearEquiv g) (by simp [← hg ⟨·, ·⟩]) equal⟩
    · rintro ⟨g, rfl⟩
      exact (toLinearEquiv g).finrank_map_eq U
  obtain ⟨Z, h⟩ := U.exists_isCompl
  let e := Z.prodEquivOfIsCompl U h.symm
  let blocks : (GeneralLinearGroup k U × GeneralLinearGroup k Z × (Z →ₗ[k] U)) ≃
      stabilizer (GeneralLinearGroup k (Fin n → k)) U :=
    ⟨fun t ↦ ⟨congrLinearEquiv e (ofLinearEquiv (.skewProd t.2.1.toLinearEquiv
        t.1.toLinearEquiv t.2.2)), S (congrLinearEquiv e _) (Subtype.forall'.2 (by simp [e])) rfl⟩,
      fun ⟨g, H⟩ ↦ (ofLinearEquiv (g.toLinearEquiv.ofSubmodules _ _ (id H)),
        congrLinearEquiv (U.quotientEquivOfIsCompl Z h)
          (ofLinearEquiv (Quotient.equiv U U g.toLinearEquiv (id H))),
        U.projectionOnto Z h ∘ₗ domRestrict g Z),
      by aesop_cat, fun _ ↦ by
        ext : 2
        simp [e]
        grind [projection_add_projection_eq_self]⟩
  rw [← card_orbit_mul_card_stabilizer_eq_card_group _ U,
    Fintype.card_of_subtype {Y | d Y = d U} fun Y ↦ (mem_filter_univ Y).trans (mem_orbit Y),
    Nat.cast_mul, div_mul_eq_div_div_swap, ← finMean_eq, finMean_equiv blocks fun _ ↦ rfl]
  have subClass (a : GeneralLinearGroup k U) (b : GeneralLinearGroup k Z) (x : Z →ₗ[k] U) :
      simClassOf (pairs ⟨U, blocks (a, b, x)⟩).2.endOnSub = simClassOf a.val := by
    refine congrArg simClassOf (LinearMap.ext fun u ↦ Subtype.ext ?_)
    simp [pairs, blocks, e, StableSubspace.endOnSub]
  have quotClass (a : GeneralLinearGroup k U) (b : GeneralLinearGroup k Z) (x : Z →ₗ[k] U) :
      simClassOf (pairs ⟨U, blocks (a, b, x)⟩).2.endOnQuot = simClassOf b.val :=
    simClassOf_endOnQuot _ (by simp [pairs, blocks, e]) _
      (projectionOnto_surjective h.symm) (by simp [pairs])
  have wholeClass (a : GeneralLinearGroup k U) (b : GeneralLinearGroup k Z) (x : Z →ₗ[k] U) :
      simClassOf (pairs ⟨U, blocks (a, b, x)⟩).1.val =
          simClassOf (blockTriangularEnd a.val b.val x) :=
    simClassOf_eq_of_equiv e.symm (by simp [pairs, blocks, e, add_comm])
  have dim_eq : n = finrank k Z + finrank k U := by simpa using e.finrank_eq.symm
  simp only [subClass, quotClass, wholeClass, finMean_prod, dim_eq, Function.Embedding.coeFn_mk,
    add_tsub_cancel_right, rankInner_eq_classInner_simClassOf, classInner, skew,
    blockAverage_simClassOf, ← finMean_const_mul, ne_eq, Nat.cast_eq_zero, card_eq_zero,
    filter_eq_empty_iff, mem_univ, forall_const, not_forall, Decidable.not_not,
    exists_apply_eq_apply, div_left_inj₀, d]
  apply congrArg (finMean (G := GeneralLinearGroup k U))
  funext a
  apply congrArg (finMean (G := GeneralLinearGroup k Z))
  funext b
  apply congrArg (finMean (G := Multiplicative (Z →ₗ[k] U)))
  funext x
  exact _root_.mul_assoc _ _ _

end GRH

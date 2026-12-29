/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.FillingData
public import LeanPool.GeneralizedRiemannHypothesis.New.Seesaw.GoodDatumExists

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Set-up for this proof: general results applied to the objects of this proof.

This file: Names for column coordinates and projection to rows on the data. Transformation law,
support and normal form of the Bessel seed of the Poincaré series. -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

variable {P} (D : Data P) {E 𝔰} [Field E] [CMType E] {S : Filling E 𝔰} {ε l kw V Y η}
  [Frame 𝔰 ε] (h : S.Fits V l kw Y η)

/-- The filling data of D fit the space Y₀ with its lattice, in the sense of `Filling.Fits`. -/
lemma Data.filling_fits : D.filling.Fits _ D.paramW D.κ (D.gradingY 0) (scalarFin _
  (D.latticeScale 0))⁻¹ := ⟨(D.exists_besselSystem · |>.choose_spec), rfl,
  D.isCuspKernel_paramW.toIsIdempotentKernel,
  ((D.exists_spaceY 0).choose_spec.2 D.nat_le_of_hasLogBound).2.imp fun _ ⟨b, e⟩ ↦ ⟨(b ⟨·, ·⟩),
  Unitary.toUnits (D.latticeScale 0),
  Units.ext (e ▸ congrArg (· * _) (show gradedLatticeBasis D.shape.besselIndexEquiv _ _ _ = _ by
  rw [Units.val_mul, Units.val_smul, val_toBesselH_apply_coe, ← map_inv]
  simp only [gradedLatticeBasis, Shape.besselIndexEquiv, even_two, Even.mul_right, Even.add_one,
    ↓reduceIte,
    Units.coe_star_inv, mul_inv_rev, Units.val_mul, mul_one, diagonal_classical,
      Matrix.reindex_apply, Equiv.symm_symm,
    Equiv.coe_ofBijective, scalarFin, ← Unitary.star_eq_inv, Gf.codRestrict_apply,
      MonoidHom.coe_comp,
    Function.comp_apply, Matrix.GeneralLinearGroup.coe_scalar, Unitary.val_toUnits_apply,
      Unitary.coe_star,
    Matrix.scalar_apply, Units.smul_def, filling, besselLatticeBasis, Algebra.smul_mul_assoc,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.diagonal_mul_diagonal, mul_ite, Matrix.one_mul, zero_add, ← Matrix.ext_iff,
      Matrix.submatrix_apply,
    Matrix.smul_apply, smul_eq_mul, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      Matrix.fromBlocks_apply₂₂,
    Matrix.diagonal_apply, Fin.mk.injEq, Matrix.fromBlocks_apply₁₁, Matrix.one_apply, mul_zero,
    Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Pi.zero_apply, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply,
    implies_true, ite_eq_right_iff, forall_const, true_and, SetLike.coe_mem,
      Unitary.mul_star_self_of_mem, and_true,
    Sum.inl.injEq, Pi.one_apply, reduceCtorEq, and_self]
  and_intros <;> grind [Unitary.mem_iff]))⟩, (commute_scalarFin · |>.inv_left)⟩

/-- The isomorphism that translates a column on X₀ by the central element `Data.latticeScale` 0,
then takes its values at the class representatives in the coordinates of
`Filling.Fits.columnCoords`. -/
noncomputable def Data.columnCoords :=
  .ofBijective _ (D.centralRep.apply_bijective (D.latticeScale 0)) ≪≫ₗ D.filling_fits.columnCoords

/-- For s in 𝐆, the linear map y ↦ |𝐆|·e₀(sy) from the forms `Data.principalForms` on Y₀ to the
image of the good idempotent e₀. -/
noncomputable abbrev Data.goodProjTranslate s := (Nat.card D.G : ℂ) •
    ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ D.principalRep _ s

attribute [local simp] Filling.Fits.adelicEquiv_ratEquiv Filling.Fits.finiteEquiv_inclX mul_assoc
  conjWeylRep

/-- The Poincaré series of φ over a subgroup Δ is left Δ-invariant: it takes the same value at
γg and at g for every γ in Δ. -/
lemma Filling.Fits.poincare_rat_mul φ {Δ} γ (o : γ ∈ Δ) g : h.poincare φ Δ (γ * g) =
  h.poincare φ Δ g := congr(∑ _, _ * $(.trans (by simp) ((Equiv.mulRight ⟨γ, o⟩).tsum_eq _)))

/-- If 𝐖_φ, the Poincaré series over the rational points of the Bessel subgroup of Y, is nonzero
at g, some finite adelic element of that subgroup moves g_f into the principal level
`Filling.stdPrincipalLevel`. -/
lemma Filling.Fits.exists_besselFin_mul_mem_of_ne_zero φ {g} (hg : h.poincare φ Y.ratBessel g ≠ 0) :
  ∃ r ∈ Y.besselFin, r * g.2 ∈ S.stdPrincipalLevel := by
  by_contra!; have (γ : Y.ratBessel) a :=
    this _ (Y.snd_mem_besselFin (mul_mem (Y.inclX_mem_besselGroup (a⁻¹ * η)) γ.property.2))
  simp_all [poincare, cutBessel, h.mem_stdPrincipalLevel_iff, -Subtype.forall]

variable [WeilData E]

/-- For a column ψ of level Kc, n unipotent, a in U(X₀)(𝔸) and x_f in `Filling.stdPrincipalLevel`,
the Poincaré series of ψ over `Grading.ratBessel` at nax is χ(n)·A(a_∞⁻¹ψ(a_f η))·W(x_∞) (dot
product), with χ(n) = `stdAddChar`(−σ(n)/(gϖ)), σ = `simpleRootSum`, A =
`Filling.Fits.weylBesselEquiv`. -/
lemma Filling.Fits.poincare_bessel_normal_form ψ [S.IsAdmissible] {n} (hn :
  n ∈ Y.unipotent) a {x} (hx : x.2 ∈ S.stdPrincipalLevel) :
  h.poincare (h.columnCoords ψ) Y.ratBessel (n * (Y.inclX a * x)) = stdAddChar E
  (toAdele (-(S.g * S.ϖ : E)⁻¹) * simpleRootSum (h.adelicEquiv n)) * h.weylBesselEquiv.val
  (conjWeylRep _ 0 a.1⁻¹ (ψ.val.val (a.2 * η))) ⬝ᵥ S.besselFn (σ := .full) (h.realHomeo x.1) := by
  have A {g} o : S.adelicToFin (h.adelicEquiv g) ∈ besselU :=
    toLatBasis_mem_besselU.2 (Membership.mem.map_mem_unitriangularOn _ (H := (S.ratMiddle _).G)
      (h.mem_unipotent_iff.1.1 o))
  obtain ⟨⟨d : S.Classes, γ, k, e⟩, u, hu, l⟩ := exists_eq_map_mul_rep_mul stdEmbFin S.columnLevel
    (·.out_eq) (a.2 * η), exists_besselU_approx (A hn) (S.inclHFin (a.2 * η))
  have U u (o : u ∈ besselU) :=
    h.mem_unipotent_iff.1.2 ((h.adelicEquiv_ratEquiv u).substr
      (Membership.mem.map_mem_unitriangularOn _ (H := (S.ratMiddle E).G) o))
  have Q g (k : (S.h d)⁻¹ * (S.inclHFin η * h.finiteEquiv g.2) ∈ S.principalLevel) :
      h.poincare (h.columnCoords ψ) Y.ratBessel g =
    h.weylBesselEquiv.val (ψ.val.val d.out) ⬝ᵥ S.besselFn (σ := .full) (h.realHomeo g.1) := by
    have key γ w {c i} (o : h.cutBessel (c, i) (γ * g) ≠ 0) : c = d ∧ ∃ u : S.classUnip c,
      Subtype.mk _
      (Subgroup.mem_inf.2 ⟨(h.ratEquiv u).property, Y.unipotent_le_besselGroup (U u u.property.1)⟩)
          = ⟨γ, w⟩ := by
      obtain ⟨σ, e⟩ := h.ratEquiv.surjective ⟨γ, w.1⟩; obtain rfl := congr($(e).val)
      rw [h.cutBessel_ratEquiv_mul] at o
      have integral : (S.h c)⁻¹ * (S.ratToFin σ * (S.inclHFin η * h.finiteEquiv g.2)) ∈
          S.principalLevel := by
        by_contra excluded
        exact o (ite_eq_right excluded)
      exact .imp_right (⟨⟨_, ·⟩,
        rfl⟩) (eq_and_mem_classUnip_of_besselS (toAdele.injective <| by
        simpa using! h.mem_unipotent_iff.2.1 w.2 · · ·)
        (by simpa [termPosition] using mul_mem integral (inv_mem k)))
    rw [poincare, Fintype.sum_prod_type,
      Fintype.sum_eq_single d (by simp +contextual [Not.imp_symm (key _ _)]), dotProduct]; congr! 2
    rw [← Function.Injective.tsum_eq (by simp [Function.Injective]) (key _ ·.2 · |>.2),
      tsum_cutBessel_classUnip (d, _), ite_eq_left k]
  obtain ⟨r, _⟩ := U _ (inv_mem hu), levelSpace_smoothFormRep_apply ψ.property γ d.out k
  rw [← poincare_rat_mul (o := Subgroup.mem_inf.2 ⟨(h.ratEquiv _).property,
      Y.unipotent_le_besselGroup r⟩),
    ← mul_assoc, ← poincare_rat_mul (o := Y.inclX_mem_ratBessel ⟨γ⁻¹, rfl⟩), Q]
  · simp only [realHomeo_mul, adelicToInf_inclX, h.weylBesselEquiv.property,
      besselFn_adelicToInf_mul
      (h.mem_unipotent_iff.1.1 (mul_mem r hn)), dotProduct_smul, ← coe_map_conj_inv_eq_transpose]
    rw [unipotentChar_eq_of_mem_principalLevel (one_mem _) (A (mul_mem r hn)) (a.2 * η)
      (by simpa using! inv_mem l), map_mul h.adelicEquiv, simpleRootSum_mul] <;> simp_all [mul_add,
      AddChar.map_add_eq_mul, Space.weightRep, weylRep, ←
      map_mul, -map_neg, -map_inv, (stdSpace ..).ratEmbed.map_inv, h.mem_unipotent_iff]
  · simpa [↓finiteEquiv_eq_adelicToFin, adelicToFin_adelicEquiv_inclX,
      eq_mul_inv_of_mul_eq e] using!
      mul_mem (IsAdmissible.columnLevel_eq.le k.property).out (mul_mem
        (inv_mem l) (h.mem_stdPrincipalLevel_iff.1 hx))

/-- Under `Filling.IsAdmissible`, if jc = −(gϖ)⁻¹ (j = `WeilData.j`, c the scale of the grading),
the
Poincaré series over the rational Bessel subgroup of an algebraic form ψ of level Kc
satisfies the hypotheses `Grading.IsGeneric` of the unfolding step on Y. -/
lemma Filling.Fits.isGeneric_poincare ψ [S.IsAdmissible] (hjc : WeilData.j * Y.c = -(S.g * S.ϖ :
  E)⁻¹) : Y.IsGeneric (h.poincare (h.columnCoords ψ) Y.ratBessel) := by
  choose F L C using fun g ↦ (by_contra fun H ↦ H ⟨0, fun u y k ↦ .trans (by_contra fun e ↦ H
    ((h.exists_besselFin_mul_mem_of_ne_zero _ e).elim fun r ⟨hr, l⟩ ↦
    (Y.exists_unipotent_mul_inclX
        (inv_mem (mul_mem hr (Y.unipotent_le_besselGroup u.property)))).elim
    fun m ⟨_, a, d⟩ ↦ ⟨_, fun n x i ↦ by
    nth_rw 1 [← inv_mul_cancel_left _ x, d, mul_assoc, ← mul_assoc, poincare_bessel_normal_form,
      map_mul h.adelicEquiv, simpleRootSum_mul, mul_add, AddChar.map_add_eq_mul, Circle.coe_mul,
      mul_assoc] <;> simp [*, mul_mem, ← h.mem_unipotent_iff.1]
    simpa using mul_mem l (mul_mem (inv_mem k) i), by fun_prop⟩)) (by simp), by fun_prop⟩ :
    ∃ F, (∀ (n : Y.unipotent) x,
    (g⁻¹ * x).2 ∈ S.stdPrincipalLevel → h.poincare (h.columnCoords ψ) _ (n * x) =
    stdAddChar E (toAdele (-(S.g * S.ϖ : E)⁻¹) * simpleRootSum (h.adelicEquiv n)) * F x) ∧
    Continuous F)
  have K g x := by simpa [simpleRootSum_eq_zero_of_mem_besselH] using L g 1 x
  use continuous_of_cover_nhds (⟨·, S.stdPrincipalLevel.2.preimage_of_continuous.mem_nhds
    (by simp)⟩) (C · |>.continuousOn.congr (K _)), h.poincare_rat_mul _, fun g n hn _ ↦ ?_
  erw [L g ⟨n, hn⟩, K g, (?_ : Y.shift = toAdele Y.c.val • besselCharMatrix _), smul_mul_assoc,
    Matrix.trace_smul, trace_besselCharMatrix_mul (h.adelicEquiv n), simpleRootSum_inv,
    ← stdAddChar_half (E := E), ← hjc]
  · simp only [ne_eq, map_mul, mul_assoc, star_mul', star_toAdele, WeilData.star_j, map_neg,
      Y.c.property, neg_mul, mul_add, mul_neg, div_eq_inv_mul, star_neg, smul_eq_mul]
  · exact mem_unitriGroup_of_mem_besselU (h.mem_unipotent_iff.1.1 hn)
  on_goal 1 => simp only [ne_eq]
  on_goal 2 => simp only [inv_mul_cancel, one_mem]
  on_goal 2 => simp only [inv_mul_cancel, Prod.snd_one, one_mem]
  rcases 𝔰 with ⟨_ | _⟩
  · simp only [Grading.shift, Nat.mul_zero, Nat.reduceAdd, h.index_eq, Shape.besselIndexEquiv,
    Fin.zero_eta,
    Fin.isValue, mul_zero, zero_tsub, Fin.val_eq_zero, zero_add, zero_ne_one, ↓reduceIte,
      besselCharMatrix,
    Finset.univ_eq_empty, besselFrame, splitGram, middleGram, Finset.sum_add_distrib,
      Finset.sum_empty, add_zero,
    Matrix.smul_of, ← Matrix.ext_iff, Matrix.map_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Equiv.ofBijective_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, map_eq_zero,
      Sum.forall, Sum.elim_inl,
    IsEmpty.forall_iff, Sum.elim_inr, forall_const, and_true, true_and,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
    implies_true, Matrix.fromBlocks_apply₂₂, and_self, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂]
  · simp only [Grading.shift, h.index_eq, Shape.besselIndexEquiv, ne_eq, Nat.add_right_cancel_iff,
    mul_eq_mul_left_iff, OfNat.ofNat_ne_zero, or_false, neg_mul, mul_ite, mul_neg, mul_one,
      besselCharMatrix,
    besselFrame, splitGram, middleGram, Finset.sum_add_distrib, Matrix.smul_of, ← Matrix.ext_iff,
      Matrix.map_apply,
    Matrix.submatrix_apply, Equiv.symm_symm, Equiv.ofBijective_apply, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul,
    Sum.forall, Sum.elim_inl, Sum.inl.injEq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Fin.forall_fin_succ',
    Fin.val_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.val_last, Fin.succ_last,
      Nat.succ_eq_add_one,
    Fin.snoc_last, Sum.elim_inr, reduceCtorEq, Finset.sum_const_zero, zero_add,
      Matrix.fromBlocks_apply₂₂, add_zero,
    mul_zero, Nat.left_eq_add, one_ne_zero, map_eq_zero, ite_eq_right_iff,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
    map_zero, implies_true, neg_eq_zero, mul_eq_zero, Nat.cast_eq_zero,
      N_prime,
    Nat.Prime.ne_zero, forall_const, true_and, IsEmpty.forall_iff, and_true, Sum.inr.injEq,
      Matrix.fromBlocks_apply₁₂,
    and_self, Matrix.fromBlocks_apply₁₁, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      Matrix.one_apply,
    Matrix.fromRows_apply_inl]
    clear * -
    grind (splits := 20) [map_natCast]

end GRH

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.GLn.SchurModule.WeightRepBasic
public import LeanPool.GeneralizedRiemannHypothesis.Lib.GLn.SchurModule.SchurContinuous
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.Construction.DataProduct
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Theta.LocalThetaCorrespondence

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Lemmas on Weyl representations, their Gram form and the highest vector, used to turn algebraic
forms into functions on G.

Part of: Contravariant form on Weyl's lattice, Fischer product, irreducibility under U(n) (known
result; see Lib.Adelic.CuspForms.DeltaForms).

Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms (known
result; see Lib.Adelic.CuspForms.Petersson).

This file: Maps between algebraic forms and scalar functions on the adelic group. Schur
orthogonality on products of U(n); highest coefficient as product of principal minors. -/

@[expose] public section

namespace GRH

variable {E n} [Field E] [CMType E] [Fintype n] (l) {κ e}

/-- For a linear functional L on vectors of weight κ, the linear map sending an algebraic form φ
to the function g ↦ L(gBar_∞⁻¹ φ(g_f)) on G, acting through `conjWeylRep`. -/
@[simps! -isSimp apply] noncomputable def algFormCoeff (s : n → _) (L :
  (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ) : AlgForm (E :=
  E) n κ e →ₗ[ℂ] G E s → ℂ := .pi fun g ↦ L ∘ₗ conjWeylRep κ e g.1⁻¹ ∘ₗ .domRestrict (.proj g.2) _

/-- The linear map φ ↦ F_φ from algebraic forms of weight (κ, e) to functions on G, F_φ(g) =
⟨v⁺, ρ(g_∞⁻¹) φ(g_f)⟩, with v⁺ = `highestVector` for l. -/
noncomputable abbrev ofAlgForm s :=
  algFormCoeff (E := E) (e := e) s (gramForm (n := n) (highestVector κ l))

lemma Space.IsStd.eq_stdSpace V [IsStd V] : V = stdSpace E n := ext point_eq_one

@[elab_as_elim, induction_eliminator] lemma Space.IsStd.std_induction {p : ∀ _ V, V.IsStd →
    Prop} (h : p 1 (stdSpace E n) ⟨rfl, rfl⟩) {s V} i : p s V i := by
    cases i.signs_eq_one; simpa [eq_stdSpace]

open MeasureTheory Matrix ComplexConjugate Finset Fintype Fin Norms.Operator PolyRep
variable {Φ n : Type} [Fintype Φ] [Fintype n] {κ : Φ → _} {e : _} {l : _ → n → _} {s : n → _}

omit [Fintype Φ] in
instance [Finite Φ] : Nonempty (WeylIndex n κ) := by
  let _ := Fintype.ofFinite Φ
  by_contra!
  simpa [weylNormSq] using weylNormSq_weylEval_permArray (κ := κ) (rowPos n)

/-- The vector v⁺ = `highestVector` κ l equals its complex conjugate. -/
lemma star_highestVector : star (highestVector κ l) = highestVector κ l :=
  (star_weylEval _).trans (by rcongr; simp [permArray])

attribute [local simp] gramForm_apply Function.comp_def filter_lt_eq_Ioi conjWeylRep weylRep
  val_eq_val

lemma conj_gramForm (ξ η : WeylIndex n κ → ℂ) : conj (gramForm ξ η) = gramForm η ξ :=
  star_form weylGram_posDef.1 ..

lemma exists_equiv_decrPosition {l} (h : l.Injective) : ∃ e : n ≃ Fin (card n), ∀ a,
  decrPosition l a = e a ∧ decrPosition (-l) a = (e a).rev :=
  (exists_equiv_fin_lt_iff (neg_injective.comp h)).imp' .symm fun e _ ↦ (reindex_equiv e).1.2
  (by simp_all [decrPosition, card_filter, reindex_equiv e, filter_gt_eq_Iio]; lia)

@[fun_prop] lemma continuous_conjWeylRep ξ :
  Continuous (conjWeylRep (s := s) κ e · ξ) := by
  simp only [conjWeylRep, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_ofClass, MulEquiv.coe_mk, AlgEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
    weylRep, MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_def, MonoidHom.pi_apply,
    Subgroup.coe_subtype, Pi.coe_evalMonoidHom, Function.eval, Function.comp_apply,
    GeneralLinearGroup.val_map_apply, toLinAlgEquiv'_apply, smul_mulVec]
  fun_prop

/-- For matrix representations S, R of a compact group with Haar measure ν and M with g ↦
S(g)MR(g⁻¹) continuous, some B has BR(y) = S(y)B for all y and ∫ L(S(g)MR(g⁻¹)) dν = L(B)
for every complex linear functional L. -/
lemma exists_intertwining_mean {G} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] ν [Measure.IsHaarMeasure ν] (S : G →* Matrix Φ
  Φ ℂ) (R : G →* Matrix n n ℂ) (M : Matrix Φ n ℂ) (h : Continuous fun g ↦ S g * M * R g⁻¹ := by
  fun_prop) : ∃ B, (∀ y, B * R y = S y * B) ∧ ∀ L : _ →ₗ[ℂ] ℂ, ∫ g, L (S g * M * R g⁻¹) ∂ν = L B :=
  ⟨_, (iff_and_self.2 fun H y ↦ sub_eq_zero.1 <| (Module.forall_dual_apply_eq_zero_iff ℂ _).1
  fun L ↦ (map_sub L ..).trans <| sub_eq_zero.2 <|
  ((integral_mul_left_eq_self _ y).trans (H (L ∘ₗ mulRightLinearMap ..))).symm.trans (by
    simpa [Matrix.mul_assoc, ← R.map_mul y⁻¹] using! H (_ ∘ₗ mulLinearMap ℂ _))).1
    (·.toContinuousLinearMap.integral_comp_comm integrable_of_compactSpace)⟩

attribute [-simp] Fintype.card_pi

/-- Let v be the evaluation vector of weight κ at the permutation matrices of orderings p_τ. For
g in ∏_τ GL(n_τ, ℂ), the coefficient ⟨v, ρ(g)v⟩ of weight (κ, e) is ∏_τ m(g_τ), m = `weightMinors`
for the weight e_τ + λ(τ, p_τ(i)). -/
lemma weylRep_coeff_eq_prod_weightMinors {n} [∀ τ, Fintype (n τ)] (p : ∀ τ, n τ ≃ Fin (rankAt n τ))
  g : let v := weylEval n κ (permArray p); v ⬝ᵥ weylGramOver *ᵥ weylRep κ e g *ᵥ v = ∏ τ,
    weightMinors (e τ + diagramWeight (rankAt n) κ ⟨τ, p τ ·⟩) (g τ) := by
  simp only [weylRep, Units.smul_def, Units.coe_prod, Units.val_zpow_eq_zpow_val,
    GeneralLinearGroup.val_det_apply, MonoidHom.coe_mk, OneHom.coe_mk, smul_mulVec, ←
    eval_toPoly, map_smul, FitsRanks.refl, toPoly_schur, toPoly_weylEval, weylKernel,
    highestPoly, tableauPoly, minor, Function.comp_apply, Finset.prod_const, card_univ,
    Fintype.card_fin, map_prod, map_pow, schurDetExp_self, detPow_zero, mul_one,
    MvPolynomial.smul_eval, eval_rowSubst, transpose_apply, of_apply, RingHom.map_det,
    RingHom.mapMatrix_apply, ← prod_mul_distrib, diagramWeight, sum_range (n := rankAt ..),
    FunLike.coe_sum, FunLike.coe_smul, nsmul_eq_mul, Finset.sum_apply, Pi.mul_apply,
    Pi.natCast_apply, Nat.cast_id, Finsupp.single_apply, Prod.mk.injEq, ite_and, sum_ite_irrel,
    Finset.sum_ite_eq', mem_range, sum_const_zero, mul_ite, mul_zero, mem_univ, ↓reduceIte,
    val_fin_lt, Nat.cast_sum, Nat.cast_ite, CharP.cast_eq_zero]
  congr!
  induction @univ (Fin _) _ using cons_induction
  · simp only [Finset.prod_empty, mul_one, Finset.sum_empty, add_zero, ne_eq,
      GeneralLinearGroup.det_ne_zero, not_false_eq_true, weightMinors_const]
  · simp only [cons_eq_insert, not_false_eq_true, prod_insert, mul_left_comm (_ ^ e _),
      sum_insert, add_comm (ite ..), ← add_assoc, *]
    rename_i h _ _ _
    rw [weightMinors_add_ite, mul_comm, ← det_reindex_self (.trans (castLEquiv h.is_le')
      ((p _).subtypeEquiv fun _ ↦ .rfl).symm), ← det_transpose] <;>
      rcongr <;> simp_intro .. [permArray]
    gcongr
    lia

/-- Schur orthogonality for the representation ρ = `conjWeylRep` of weight (κ, e) of the compact
group ∏ U(n): for a linear functional f and vectors a, b, c, ∫ f(ρ(x)c) ⟨a, ρ(x⁻¹)b⟩ dx =
(dim ρ)⁻¹ ⟨a, c⟩ f(b). -/
lemma schur_orthogonality e (f : _ →ₗ[ℂ] ℂ) a b c : ∫ x, f (conjWeylRep κ e x c) * gramForm (n :=
  n) a (conjWeylRep κ e (s := 1) x⁻¹ b) = (card (WeylIndex n κ) : ℂ)⁻¹ * gramForm a c * f b := by
  have ⟨B, hB, hL⟩ := exists_intertwining_mean volume (conjWeylMatrix (s := 1) κ e) (conjWeylMatrix
    κ e) ((gramForm a).smulRight c).toMatrix' (by
      simp only [MonoidHom.coe_comp, weylRep, MonoidHom.coe_mk, OneHom.coe_mk,
        Function.comp_apply, MonoidHom.pi_apply, Subgroup.coe_subtype, Pi.coe_evalMonoidHom,
        Function.comp_def, Function.eval, GeneralLinearGroup.val_map_apply, smul_mul,
        Matrix.mul_smul]
      fun_prop)
  obtain ⟨_, _, z, ⟨⟩⟩ := hL (traceLinearMap ..), hL (f ∘ₗ toLin'.toLinearMap.flip b),
      scalar_of_commute_schur
    fun g h ↦ by simpa [smul_left_cancel_iff] using! hB fun τ ↦ U.of (by simp) (.map _ conj) (by
    simpa using! congr($(h τ)ᵀᴴ))
  simp_all [trace_mul_cycle (weylRep κ e _), ← map_mul, ← trace_mulVecLin_eq,
    ↓trace_diagonal, -weylRep, mul_comm]

/-- If each l_w is injective, the vector v⁺ = `highestVector` κ l is a unit vector for the Gram form
of weight κ: ⟨v⁺, v⁺⟩ = 1. -/
lemma gramForm_highestVector_self (h : ∀ w, (l w).Injective) : gramForm (highestVector κ l)
  (highestVector κ l) = 1 := by choose _ _ using (exists_equiv_decrPosition <| h ·); simp_all
  [← coe_weylNormSq, highestVector, weylNormSq_weylEval_permArray]

end GRH

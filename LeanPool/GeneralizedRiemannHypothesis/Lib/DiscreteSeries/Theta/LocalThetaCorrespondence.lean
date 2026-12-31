/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Theta.HoweArgument
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.Fock.OscillatorPair
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Rigidity.KernelFixes

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: Theta correspondence of discrete series for real unitary dual pairs, and joint
harmonics. Only matched parameters with large gaps are treated, on Fock space. The joint harmonic
exists and is unique up to scalar, its projection is fixed by the partner's projector, and the
projection of every polynomial vector is a compactly supported smoothing of it under the second
group. Source: J.-S. Li, Theta lifting for unitary representations with nonzero cohomology, Duke
Math. J. 61 (1990) 913-937; R. Howe, Transcending classical invariant theory, J. Amer. Math. Soc. 2
(1989); A. Paul, Howe correspondence for real unitary groups, J. Funct. Anal. 159 (1998).

This file: Local theta correspondence: positivity, fixed by partner projector, generation by the
joint harmonic. -/

@[expose] public section

namespace GRH

namespace OscillatorPair

variable {R C I} [Fintype R] [Fintype C] [Fintype I] {η} {ε ε' l l' Φ} {T :
  @FockDualPair R C ε ε' I} {π π'}
  (hp : OscillatorPair (η := η) T π π') [Nonempty R] (hΦ : IsJointHarmonic T l l' Φ)
open Finset MeasureTheory Fintype GlModule Matrix.Norms.L2Operator
include hp

omit [Nonempty R] in
/-- If π, π' is an oscillator pair for T, then π', π is one for the data `FockDualPair.swap` T: rows
and columns exchanged, sign −σ, integers γ', γ. -/
lemma swap : OscillatorPair T.swap π' π := by grind [OscillatorPair, T.swap_swap]

include hΦ

/-- For an oscillator pair π, π' on Fock space and a joint harmonic Φ of parameters λ, λ', the
real part of ⟨Φ, π(e_λ)Φ⟩ is positive. -/
lemma re_inner_integratedRep_pos : 0 < (realInner Φ (integratedRep π l.dsKernel Φ)).re :=
  re_integratedRep_dsKernel_pos hΦ.hasLargeGap hp.unitary_rep hp.derives hΦ.isJointHighest.2.2.2.1
  (hp.inner_pos Φ · hΦ.isJointHighest.1 hΦ.isJointHighest.2.2.1)

lemma isDerivedAction_integratedRep :
  IsDerivedAction π' ((integratedRep π l.dsKernel).toLinearMap ∘ₗ polyVector η) T.swap.oscRows :=
  let m := map_integratedRep hp.unitary_rep hΦ.hasLargeGap.integrable_norm_pow_smul_dsKernel; fun _
    _ ↦ funext (fun _ ↦ (m ..).trans
  ((m 1 _).trans congr(∫ _, _ • $(hp.commute ..) _)).symm) ▸
    GRH.HasDerivAt.map_clm (hp.column_rep.derives ..) _

variable [Nonempty C]

omit hp [Nonempty R] [Nonempty C] [Fintype I] in
attribute [-simp] nsmul_eq_mul zsmul_eq_mul ite_smul in
attribute [local simp] E smul_smul glOp DFunLike.ite_apply in
private lemma exists_jointCasimir_scalar [Finite I] : ∃ κ : ℝ,
    κ • Φ + T.swap.oscRows.casimirK 1 Φ = T.oscRows.casimirK 1 Φ := by
  let := Fintype.ofFinite I
  obtain ⟨-, -, -, w, -⟩ := hΦ.isJointHighest
  let degree : ℝ := (∑ r, (l.lowestKType r : ℝ)) - (card R : ℝ) * T.γ
  have number : (∑ r : R, ∑ c : C, raiseOp T.η (T.varEquiv (r, c))
      (lowerOp T.η (T.varEquiv (r, c)) Φ)) = degree • Φ := by
    have diagonal : (∑ r : R, ∑ c : C, raiseOp T.η (T.varEquiv (r, c))
        (lowerOp T.η (T.varEquiv (r, c)) Φ)) + card R • T.γ • Φ =
          ∑ r, (l.lowestKType r : ℂ) • Φ := by
      simpa [oscRows, sum_add_distrib, glOp] using
        (Fintype.sum_congr _ _ fun r ↦ w.1 r)
    rw [eq_sub_of_add_eq diagonal]
    simp only [degree, ← sum_smul, sub_smul, mul_smul]
    match_scalars
    norm_cast
  refine ⟨(card R : ℝ) * T.γ ^ 2 - (card C : ℝ) * ((T.γ' : ℝ) - card R) ^ 2 +
    ((card R : ℝ) + 2 * T.γ - ((card C : ℝ) + 2 * card R - 2 * T.γ')) * degree, ?_⟩
  simp only [↓casimir.eq_1, Pi.one_apply, filter_true, ↓swap_oscRows_E, FockDualPair.η, smul_neg,
    @eq_comm ℤˣ, LinearMap.coe_sum, FunLike.coe_mul_eq_comp, LinearMap.coe_add, LinearMap.coe_neg,
    LinearMap.coe_smul, Finset.sum_apply, Function.comp_apply, Pi.add_apply, Pi.neg_apply,
    Pi.smul_apply, (canonical_commutation ..).2.2, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
    true_and, sum_add_distrib, sum_ite_irrel, sum_const, card_univ, smul_add,
    smul_ite, smul_zero, neg_add_rev, DFunLike.ite_apply, intCast_apply_eq_smul,
    LinearMap.zero_apply, map_add, map_neg, apply_ite (raiseOp ..), map_smul,
    LinearMap.map_smul_of_tower, map_zero,
    map_sum, apply_ite (lowerOp ..), and_true, Finset.sum_ite_eq, mem_univ, ↓reduceIte,
    sum_neg_distrib, ← smul_sum, smul_smul, mul_ite, mul_one, ite_mul, one_mul, ← Int.cast_mul,
    Int.units_coe_mul_self, Int.cast_one, neg_neg, Finset.sum_ite_eq', one_smul, E, oscRows,
    Matrix.liftLinear_single, LinearMap.coe_smulRight, LinearMap.id_coe, id_eq, glOp]
  rw [@sum_comm C _ C]
  simp +contextual only [@sum_comm R _ C, ↓reduceIte, ite_self, one_smul, sum_const, card_univ,
    (canonical_commutation ..).2.1, ← eq_sub_iff_add_eq]
  simp only [← smul_sum, number]
  match_scalars <;> ring

/-- Let π, π′ be an oscillator pair of ranks n, n′ ≥ 1, Φ a joint harmonic for matching λ, λ′.
If ‖g‖^{nn′}f(g) is integrable on U(diag ε′) and ∫ f(y)e_{λ′}(y⁻¹g) dy = e_{λ′}(g) for all
g, then π′(f) fixes π(e_λ)Φ. -/
lemma integratedRep_fix {f : _ → ℂ} (hf : Integrable fun g ↦ f g * ‖g.val.val‖ ^ card I) (hr : ∀ g,
    ∫ y,
    f y * l'.dsKernel (y⁻¹ * g) = l'.dsKernel g) :
    letI v := integratedRep π l.dsKernel Φ; integratedRep π' f v = v := by
  obtain ⟨κ, casimirSum⟩ := exists_jointCasimir_scalar hΦ
  obtain ⟨-, highestColumn, -, highestRow, -⟩ := hΦ.isJointHighest
  have swapped := hp.swap
  have jointSwapped := hΦ.swap
  let rowProject : MvPolynomial I ℂ →ₗ[ℂ] fockSpace η :=
    (integratedRep π l.dsKernel).toLinearMap ∘ₗ polyVector η
  let columnProject : MvPolynomial I ℂ →ₗ[ℂ] fockSpace η :=
    (integratedRep π' l'.dsKernel).toLinearMap ∘ₗ polyVector η
  have rowEval : rowProject (T.oscRows.casimirK 1 Φ) = (l.casimirValue : ℂ) • rowProject Φ :=
    integratedRep_dsKernel_casimir hΦ.hasLargeGap hp.unitary_rep hp.derives
  have columnEval : columnProject (T.swap.oscRows.casimirK 1 Φ) =
      (l'.casimirValue : ℂ) • columnProject Φ :=
    integratedRep_dsKernel_casimir jointSwapped.hasLargeGap swapped.unitary_rep swapped.derives
  have rowAfterColumn : columnProject (T.oscRows.casimirK 1 Φ) =
      (↑(κ + l'.casimirValue) : ℂ) • columnProject Φ := by
    rw [← casimirSum, map_add, columnEval, Complex.ofReal_add, add_smul]
    simp
  have columnAfterRow : rowProject (T.swap.oscRows.casimirK 1 Φ) =
      (↑(l.casimirValue - κ) : ℂ) • rowProject Φ := by
    rw [eq_sub_of_add_eq' casimirSum, map_sub, rowEval, Complex.ofReal_sub, sub_smul]
    simp
  have enough : l'.casimirValue ≤ l.casimirValue - κ := by
    rcases le_total (κ + l'.casimirValue) l.casimirValue with below | opposite
    · linarith
    have nonzero : columnProject Φ ≠ 0 := fun hz ↦
      (swapped.re_inner_integratedRep_pos jointSwapped).ne' (by
        change (realInner Φ (columnProject Φ)).re = 0
        simp [hz])
    have eqValue := eq_casimirValue_of_ge hΦ.hasLargeGap hp.unitary_rep
      (T.swap_swap ▸ swapped.isDerivedAction_integratedRep jointSwapped) highestRow
      rowAfterColumn opposite nonzero
    linarith
  exact integratedRep_fix_of_isKHighest (ι := rowProject) jointSwapped.hasLargeGap
    swapped.unitary_rep (hp.isDerivedAction_integratedRep hΦ) hf highestColumn
    columnAfterRow enough hr

/-- For an oscillator pair π, π' on Fock space, a joint harmonic Φ of parameters λ, λ' and any
polynomial P, there is a compactly supported smooth α on the second group with π(e_λ)P =
π'(α)π(e_λ)Φ. -/
lemma exists_bump_integratedRep_eq P : ∃ α : Bumps ε', integratedRep π l.dsKernel (polyVector η P) =
  integratedRep π' (α.val.val ·⁻¹) (integratedRep π l.dsKernel Φ) := by
  obtain ⟨d, v, ⟨⟩, ⟨⟩⟩ := hp.isDerivedAction_integratedRep hΦ, hp.column_rep.unitary_rep,
    exists_integration_by_parts hΦ.hasLargeGap hp.unitary_rep hp.derives,
    isKHighest_dsGenerator hΦ.gap.neg, hΦ.gap
  let ι : MvPolynomial I ℂ →ₗ[ℂ] fockSpace η :=
      (integratedRep π l.dsKernel).toLinearMap ∘ₗ polyVector η
  let G : Bumps ε' →ₗ[ℂ] fockSpace η := .proj 1 ∘ₗ smear _ (v.continuous (ι Φ))
  have integrableBump (α : Bumps ε') :
      Integrable fun g : USign ε' ↦ α.val.val g⁻¹ * (↑‖g.val.val‖ : ℂ) ^ card I := by
    simpa only [smul_eq_mul] using integrable_bump_inv_smul
      (fun g : USign ε' ↦ (↑‖g.val.val‖ : ℂ) ^ card I) α (by fun_prop)
  have translated (α : Bumps ε') (g : USign ε') :
      π' g (integratedRep π' (α.val.val ·⁻¹) (ι Φ)) = smear _ (v.continuous (ι Φ)) α g := by
    rw [map_integratedRep v (integrableBump α), smear_apply]
    simp only [rep_apply_apply]
  have a (α : Bumps ε') : integratedRep π' (α.val.val ·⁻¹) (ι Φ) = G α := by
    simpa [G] using translated α 1
  have stable (Y : Matrix C C ℂ) (y : MvPolynomial I ℂ) (hy : ι y ∈ G.range) :
      ι (T.swap.oscRows Y y) ∈ G.range := by
    obtain ⟨β, e⟩ := hy
    have direction (Z : unitaryLie (signMatrix ε')) :
        ι (T.swap.oscRows Z.val y) = G (bumpDeriv Z.val β) := by
      have orbit (g : USign ε') : π' g (ι y) = smear _ (v.continuous (ι Φ)) β g := by
        rw [← e, ← a β, translated]
      have differentiated : HasDerivAt (fun t : ℝ ↦ π' (expU (t • Z)) (ι y))
          (G (bumpDeriv Z.val β)) 0 := by
        simpa [G, orbit] using hasDerivAt_smear _ β (v.continuous (ι Φ)) (hasDerivAt_expU Z 1 0)
      exact (d Z y).unique differentiated
    refine ⟨bumpDeriv Y β, ?_⟩
    rw [eq_unitaryLiePart_add_I_smul ε' Y]
    simp [map_add, direction]
  refine ((hΦ.howe_argument (G.range.comap ι) stable
    ((hΦ.swap.hasLargeGap le_rfl).exists_bump_conv_dsKernel.imp fun α hα ↦
      (a α).symm.trans (hp.integratedRep_fix hΦ (integrableBump α) hα))
    (fun Q Y h k ↦ eq_unitaryLiePart_add_I_smul ε Y ▸
      by simp [ι, integratedRep_eq_zero_of_notMem_rootCone hΦ.hasLargeGap
        hp.unitary_rep hp.derives h k, ← (GRH.HasDerivAt.map_clm (hp.derives ..) _).deriv]) ?_
    ?_).ge (x := P) ⟨⟩).imp (a · ▸ symm) <;> simp +contextual [ι, *]

end OscillatorPair

end GRH

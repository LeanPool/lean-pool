/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Theta.FischerDecomposition

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Theta correspondence of discrete series for real unitary dual pairs; joint harmonics
(known result; see Lib.DiscreteSeries.Theta.LocalThetaCorrespondence).

This file: Weights of matched parameters; uniqueness up to scalar of the joint harmonic. -/

@[expose] public section

namespace GRH

open scoped WithCStarModule

open Fintype (card)


variable {R C ι} [Fintype R] [Fintype C] [Fintype ι] {ε ε' l l'} {T : @FockDualPair R C ε ε' ι}
  (hm : IsMatch T l l')

@[local grind .] lemma int_unit_val_eq_one_or_neg_one (x : ℤˣ) : x.val = 1 ∨ x.val = -1 :=
  Int.isUnit_iff.1 x.isUnit

open MvPolynomial Finset InnerProductSpace ComplexOrder Fischer Int Units FockDualPair
attribute [local simp] sum_eq_zero_iff_of_nonneg IsRowHarmonic IsJointHighest coeff_sum glOp

omit [Fintype ι] in
/-- Let l be injective, P killed by compact raising row operators and column Laplacians, D_ab =
Σ_{X_bc of sign s} X_ac∂_bc. Then D_abP = 0 if ε_a = ε_b, s·l_b < s·l_a. If E_aaP = Λ_aP, k
= s·`FockDualPair.relWeight`(a) ≥ 0, then D_aaP = kP and ∂_acP = 0 for X_ac of sign −s. -/
lemma polarisation_eq_of_isCompactPrimitive {P} (hl : l.Injective) (h :
  T.oscRows.IsCompactPrimitive l P) (hP : T.swap.IsRowHarmonic P) a (s : ℤˣ) :
  (∀ b, ε a = ε b → s * l b < s * l a → T.polarisation P a b s = 0) ∧
  (T.oscRows.E a a P = (l.lowestKType a : ℂ) • P → let k := s * T.relWeight l a
  0 ≤ k → T.polarisation P a a s = (k : ℂ) • P ∧ ∀ c, T.varSign (a, c) = -s →
    pderiv (T.varEquiv (a, c)) P = 0) := by
  let u a p := -pderiv (T.varEquiv (a, Prod.fst p)) (pderiv (T.varEquiv (a, p.2)) P)
  let N a b := ∑ p ∈ .product {c | T.varSign (a, c) = 1} {c | T.varSign (a, c) = -1}, ⟪u a p,
    u b p⟫_ℂ
  have G s a b (q : ε a = ε b) : ⟪T.polarisation P b a (-s), T.polarisation P a b s⟫_ℂ = N a b := by
    fin_cases s
    · simp +zetaDelta only [polarisation, pairSign.eq_1, q, CStarModule.inner_sum_right,
        CStarModule.inner_sum_left, inner_X_mul, Derivation.leibniz, _root_.smul_eq_mul,
        pderiv_X, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, ite_and,
        mul_ite, mul_one, mul_zero, CStarModule.inner_add_left, pderiv_comm, product_eq_sprod,
        inner_neg_right, inner_neg_left, neg_neg, ↓sum_product]
      congr!; grind [inner_zero_left, neg_units_ne_self]
    · erw [sum_inner]
      simp +zetaDelta only [pairSign.eq_1, q, neg_neg, polarisation, CStarModule.inner_sum_right,
        inner_X_mul, Derivation.leibniz, pderiv_comm, _root_.smul_eq_mul, pderiv_X,
        Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, ite_and, mul_ite, mul_one,
        mul_zero, CStarModule.inner_add_left, product_eq_sprod, inner_neg_right, inner_neg_left,
        ↓sum_product]
      congr!; grind [inner_zero_left, neg_units_ne_self]
  simp +contextual only [GlModule.IsCompactPrimitive, GlModule.E, oscRows_E_eq_polarisation_sub,
    ite_smul, zero_smul] at h
  replace hP a := (sum_eq_zero_iff_of_nonneg (s := {b | ε b = ε a}) (f := N a) (by
    unfold polarisation at *; grind [G 1, G (-1), neg_neg, sum_nonneg,
      CStarModule.inner_self_nonneg])).1 (sum_comm.trans (sum_eq_zero fun p k ↦ by
    rw [← inner_sum, inner_eq_zero_of_right]; specialize hP p.1 p.2
    cases int_unit_val_eq_one_or_neg_one T.σ <;> simp_all [u, ↓sum_filter,
      ← _root_.eq_inv_mul_iff_mul_eq]))
  simp +contextual only [mem_filter, mem_univ, and_self, hP] at G
  use by fin_cases s <;> simp <;> grind [inner_self_eq_zero]
  intro w k o; specialize G s a a; have p : T.polarisation P a a s = T.polarisation P a a (-s) +
    (k : ℂ) • P := by fin_cases s <;> simp [k, sub_smul, ← w, oscRows_E_eq_polarisation_sub]
  simp (disch := simp [polarisation] <;> positivity) [p, add_eq_zero_iff_of_nonneg] at G
  simp [*]
  simpa [polarisation] using congr(⟪$(G.1), P⟫_ℂ)

omit [Fintype ι] in
lemma FockDualPair.IsJointHighest.isPreJointHarmonic {Φ ν} : T.IsJointHighest l l' Φ l.lowestKType
  ν → T.IsPreJointHarmonic l l' Φ := by simp_all [IsPreJointHarmonic, sum_eq_zero]

omit [Fintype ι] in
@[local grind .] lemma HCParam.HasGap.two_mul_lowestKType_sub_vacuumWeight {h} r (g :
  l.HasGap h) : 2 * T.relWeight l r = l r + ∑ j,
  ε r * ε j * (l j - l r).sign - (2 * T.γ - (card C - ∑ c, (T.varSign (r, c) : ℤ))) := by
  push_cast [two_mul_lowestKType, ← add_sub, vacuumWeight, mul_sub, twoRho,
    Fintype.card_eq_sum_ones, card_filter, ← sum_sub_distrib, mul_sum]
  congr <;> simp [Units.ext_iff] <;> grind

include hm

lemma IsMatch.hasLargeGap {A} (h : A ≤ card ι := by simp) : l.HasLargeGap A := hm.gap.mono (by
  grw [gapThreshold, h, ← Fintype.card_congr T.varEquiv]; norm_cast; simp; cases card C <;> lia)

section

omit [Fintype ι]

lemma IsMatch.sum_cols_le_sum_rows (F : R → ℤ) (G : C → ℤ) (e : (∀ r c, T.IsMatchedPair l l' r c →
  G c ≤ F r) ∧ (∀ r, |T.centredParam l r| < card R - card C → 0 ≤ F r) ∧
  ∀ c, |T.swap.centredParam l' c| < card C - card R → G c ≤ 0) : ∑ c, G c ≤ ∑ r, F r := by
  trans ∑ r, ∑ c, ite (T.IsMatchedPair l l' r c) (F r) 0
  focus rw [sum_comm]
  all_goals gcongr; obtain ⟨⟨⟩⟩ := (by first | apply hm.left ‹_› | apply hm.right ‹_›) <;>
    (try rw [sum_eq_single ‹_›]) <;> grind [IsMatch, HasGap, sum_eq_zero]

/-- Let λ, λ' match, for groups of ranks n, n'. If ξ_r = −ξ'_c, where ξ_r = λ_r − γ + n'/2 and
ξ'_c = λ'_c − γ' + n/2, then Λ_r − v_r = −(Λ'_c − v'_c), with v, v' the weights of the vacuum 1. -/
lemma IsMatch.lowestKType_sub_vacuumWeight_eq_neg {r c} (e : T.IsMatchedPair l l' r c) :
  T.relWeight l r = -T.swap.relWeight l'
  c := by have k s := (by simpa [← mul_sum, -pairSign] using hm.sum_cols_le_sum_rows (fun j ↦
  s * (T.swap.varSign (c, j) - ε r * ε j * (l j - l r).sign)) (fun d ↦ s * (ε' c * ε' d * (l' d - l'
  c).sign - T.varSign (r, d))) (by refine ⟨?_, ?_, ?_⟩ <;> grind [pairSign, val_mul,
  Units.val_neg])); grind [k 1, k (-1), IsMatch, hm.gap'.two_mul_lowestKType_sub_vacuumWeight (T :=
    T.swap)]

lemma IsMatch.sign_mul_lowestKType_sub_nonneg r (s : ℤˣ) (e :
  card C - card R < ↑s * T.centredParam l r) : 0 ≤ s * T.relWeight l r := by
  have ⟨i, p, g⟩ := hm.gap.mono (h' := card R) (mod_cast by cases card R <;> lia); norm_cast at g
  let v j := (s * T.centredParam l j + card R - card C) / 2
  let S := Icc 0 (v r)
  have : #{j | v j ∈ S} ≤ #S := by apply card_le_card_of_injOn v <;> intro <;> grind
  specialize p r; grind [IsMatch,
    card_Icc, by simpa [← mul_sum, sum_ite, -pairSign] using hm.sum_cols_le_sum_rows (fun j ↦
    s * (ε r * ε j * (l j - l r).sign) + ite (v j ∈ S) 2 0 - 1) (s * T.varSign ⟨r, ·⟩ - 1) (by
      simp_all [Units.ext_iff]; grind)]

end

omit [Fintype ι] in
/-- For matching parameters l, l' (`IsMatch`), any two polynomials P, Q satisfying
`FockDualPair.IsPreJointHarmonic` are proportional: P = cQ for some complex number c.

Known result: Theta correspondence of discrete series for real unitary dual pairs; joint
harmonics. -/
lemma IsMatch.unique {P Q} (hP : T.IsPreJointHarmonic l l' P) (hQ : T.IsPreJointHarmonic l l' Q) :
    ∃ c : ℂ, P = c • Q := by
  let f (x : ι → ℂ) : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ := aeval (X + (.C <| x ·))
  let M := T.IsMatchedPair l l'; let x i : ℂ := ite (M.uncurry (T.varEquiv.symm i)) 1 0
  have hf P i : f x (pderiv i P) = pderiv i (f x P) := by
    induction P using induction_on <;> simp_all [f, apply_ite]
  have N F : T.IsPreJointHarmonic l l' F → (f x F).coeff 0 ≠ 0 := fun ⟨o, L', D, ⟨W, L⟩, D'⟩ h ↦ by
    have ⟨n, p, z⟩ := (f x F).support.exists_min_image (·.degree) (support_nonempty.2 fun k ↦ by
      simpa [f, comp_aeval_apply, aeval_X_left_apply, o] using congr(f (-x) $k))
    have ⟨(r, c), k⟩ := (reindex_equiv T.varEquiv).2.1.1 (n.ne_iff.1 (by grind : n ≠ 0))
    obtain ⟨t, rfl⟩ := le_iff_exists_add'.1 (n.single_le_iff.2 k.pos)
    have K {κ S G} {a b : κ → ι} j (E : ∑ k ∈ S, X (a k) * pderiv (b k) F = G)
        (k' : (f x G).coeff t = 0 := by simp <;> grind [Finsupp.degree_single])
        (h : j ∈ S ∧ ∀ d, x (a d) ≠ 0 ↔ d = j) : b j ≠ T.varEquiv (r, c) := by
      simp only [ne_eq, GlModule.IsCompactPrimitive, GlModule.E, IsRowHarmonic,
        units_ne_iff_eq_neg, fockLaplacian, pairSign.eq_1, glOp, raiseOp, η, Function.comp_apply,
        Equiv.symm_apply_apply, lowerOp, mul_ite, ite_mul, neg_mul, LinearMap.coe_sum,
        Finset.sum_apply, DFunLike.ite_apply, mul_apply_eq_comp, Derivation.coeFn_coe,
        LinearMap.mulLeft_apply, LinearMap.neg_apply, Derivation.leibniz, _root_.smul_eq_mul,
        pderiv_X, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, and_true,
        mul_one, mul_zero, neg_add_rev, neg_inj, Equiv.symm_trans, Equiv.prodComm_symm,
        Equiv.coe_trans, Equiv.coe_prodComm, Equiv.trans_apply, Equiv.prodComm_apply,
        Prod.swap_prod_mk, true_and, Nat.succ_eq_add_one, zero_add, mem_support_iff, map_add,
        Finsupp.degree_single, Order.add_one_le_iff, FunLike.coe_add, Pi.add_apply,
        Finsupp.single_eq_same, FunLike.coe_zero, Pi.zero_apply, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, not_false_eq_true, ← E, map_sum, map_mul, aeval_X, add_mul,
        AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_add, FunLike.coe_sum,
        coeff_X_mul', Finsupp.mem_support_iff, ite_not, coeff_C_mul, f] at *
      rw [sum_eq_single j] at k' <;> grind
        [coeff_pderiv, Finsupp.degree_single, t.sub_add_single_one_cancel, Nat.cast_add_one_ne_zero]
    let s := T.varSign (r, c); have V s :=
        (polarisation_eq_of_isCompactPrimitive hm.gap.injective L D' r s).2
      (W r) ∘ hm.sign_mul_lowestKType_sub_nonneg r s
    have : _ ∧ _ ∧ _ ∧ _ := ⟨fun d ↦
      (K r <| (polarisation_eq_of_isCompactPrimitive hm.gap'.injective L' (by rwa [swap_swap]) d
      (-s)).1 c · ·),
      fun a ↦ (K c <| (polarisation_eq_of_isCompactPrimitive hm.gap.injective L D' a s).1
      r · ·), (K c <| V s · |>.1), fun g ↦ congr((f x $((V (-s) g).2 c (by simp [s]))).coeff t)⟩
    simp only [Units.val_neg, neg_mul, neg_lt_neg_iff, pairSign.eq_1, neg_inj, mem_filter,
      mem_univ, true_and, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
      Equiv.symm_apply_apply, Function.uncurry_apply_pair, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, Decidable.not_not, not_true_eq_false, not_and, not_forall, centredParam, hf,
      coeff_pderiv, map_zero, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply,
      mul_eq_zero, mem_support_iff.1 p, false_or, x] at this
    clear * - this hm
    cases hm.left r <;> grind [pairSign, hm.right c, val_mul, Units.ext, hm.gap.injective,
        hm.gap'.injective]
  use (f x P).coeff 0 / (f x Q).coeff 0, by_contra (N _ ⟨sub_ne_zero.2 ·, by
    simp_all [IsPreJointHarmonic, smul_sub, smul_comm (_ / _), -fockLaplacian]⟩ (by simp [*]))

end GRH

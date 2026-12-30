/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.Positive
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Rigidity.HighestVectors

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: Lowest K-type and Casimir value determine a discrete series coefficient; analytic
vectors. The statement here is for U(p,q) and parameters with large gaps, assumes no irreducibility,
and concludes with the matrix coefficient of the highest vector. The proof is a growth estimate for
the compact Casimir operator along the filtration, with explicit norm bounds. Source: R.
Parthasarathy, Classification of discrete series by minimal K-type, Represent. Theory 19 (2015)
167-185, Thm 1.1; earlier Hotta-Parthasarathy, Invent. Math. 26 (1974) 133-178; Schmid, Ann. of
Math. 102 (1975) 535-564; Vogan-Zuckerman, Compositio 53 (1984) Prop 6.1; Nelson, Analytic vectors,
Ann. of Math. 70 (1959) 572-615.

This file: Casimir bounds and linear growth of the Lie algebra action along the filtration. Compact
Casimir grows along the filtration, so the lowest K-type occurs once. -/

@[expose] public section

namespace GRH

open scoped WithCStarModule

open Int Calc Complex ComplexOrder Finset Fintype GlModule InnerProductSpace Module Sgn Submodule

variable {n} [Fintype n] {H I} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I] (ε : n →
  ℤˣ) (ρ : GlModule n H) (J : I → End ℂ H) {ν : n → ℤ} {l : HCParam ε} {x : H} {y s A} [hg :
  l.HasGap A]

/-- For finitely many endomorphisms J_i of H: some operator D commuting with all E_cd, ε_c =
ε_d, has Σ_i⟨J_i u, J_i v⟩ = ⟨u, Dv⟩ for all u, v. -/
def IsKInvariantForm := ∃ D, (∀ c d, ε c = ε d → Commute (ρ.E c d) D) ∧ ∀ u v, ∑ i, ⟪J i u,
  J i v⟫_ℂ = ⟪u, D v⟫_ℂ

variable {ε} {ρ : GlModule n H} {J : I → End ℂ H} {x : H} {y : _} {s : ℕ} {A : ℝ}

lemma IsKInvariantForm.mul_E (h : IsUnitaryCasimirGe l ρ) : IsKInvariantForm ε ρ J →
  IsKInvariantForm ε ρ fun (p, q, i) ↦ J i * ρ.E q p := fun ⟨_, k, i⟩ ↦ ⟨_,
  (ρ.commute_E_sum_E_mul_mul_E (· * ·) ‹_› <| k · · ·), by simp_all [sum_prod_type, h.1, mul_comm]⟩

lemma IsKInvariantForm.sum_inner_casimirK (h : IsUnitaryCasimirGe l ρ) : IsKInvariantForm ε ρ J →
  ∀ u v, ∑ i, ⟪J i u, J i (ρ.casimirK ε v)⟫_ℂ = ∑ i, ∑ c, ∑ d with
  ε c = ε d, ⟪J i (ρ.E d c u), J i (ρ.E d c v)⟫_ℂ := fun ⟨D, k, i⟩ ↦ by
  intro u v
  have move (c d : n) (equal : ε c = ε d) (z : H) :
      ⟪u, D (ρ.E c d z)⟫_ℂ = ⟪ρ.E d c u, D z⟫_ℂ := by
    have commutes : D (ρ.E c d z) = ρ.E c d (D z) :=
      DFunLike.congr_fun (k c d equal).eq.symm z
    rw [commutes, h.1, equal]
    simp
  suffices sumMove : ∑ c : n, ∑ d : n with ε c = ε d, ⟪u, D (ρ.E c d (ρ.E d c v))⟫_ℂ =
      ∑ c : n, ∑ d : n with ε c = ε d, ⟪ρ.E d c u, D (ρ.E d c v)⟫_ℂ by
    simpa [sum_comm (γ := I), GlModule.casimir, i] using sumMove
  exact sum_congr rfl fun c _ ↦ sum_congr rfl fun d hd ↦ move c d (by simpa using hd) _

/-- Assume a gap, `IsUnitaryCasimirGe`, `IsKInvariantForm`, x K-highest, U ⊆ M_s finite-dimensional,
𝔨-stable. If β ≤ α·`HCParam.casimirKValue`(weight of wx) for words w of length ≤ s with wx not
orthogonal to some K-highest z ∈ U of that weight, then βΣ‖J_i y‖² ≤ α·ReΣ⟨J_i y, J_iΩ_K y⟩ on U. -/
lemma HCParam.IsKHighest.casimirK_bound_of_highest {J : I → End ℂ H} (hx : l.IsKHighest ρ ν x) (h :
  IsUnitaryCasimirGe l ρ) [hg : l.HasGap A] (α β : ℝ) {U} (hs : U ≤ ρ.filtration ε x s)
  [Module.Finite ℂ U] (hU : ∀ a b, ε a = ε b → U ∈ (ρ.E a b).invtSubmodule) (hJ :
  IsKInvariantForm ε ρ J) (hy : y ∈ U) (H : ∀ w, (∃ z ∈ U, l.IsKHighest ρ (wordWeight ν w)
  z ∧ ⟪ρ.word w x, z⟫_ℂ ≠ 0) → w.length ≤ s → β ≤ α * l.casimirKValue (wordWeight ν w)) :
  β * ∑ i, ‖J i y‖ ^ 2 ≤ α * re (∑ i, ⟪J i y, J i (ρ.casimirK ε y)⟫_ℂ) := hJ.elim fun D ⟨k, i⟩ ↦ by
  let A := α • D * ρ.casimirK ε - β • D
  let B := U.orthogonalProjectionOnto.toLinearMap ∘ₗ A.domRestrict U
  have S : B.IsSymmetric :=
    fun _ ↦ by simp [B, A, ← inner_conj_symm (D _), ← i, hJ.sum_inner_casimirK h]
  suffices B.IsPositive by simpa [B, A, ← i, sq] using this.re_inner_nonneg_right ⟨_, hy⟩
  suffices nonnegative : ∀ i, 0 ≤ S.eigenvalues rfl i by
    simpa [← B.posSemidef_toMatrix_iff (S.eigenvectorBasis rfl), S.toMatrix_eigenvectorBasis]
      using nonnegative
  intro eigenIndex
  obtain ⟨μ, z, ⟨u, f⟩, o, _, T⟩ := l.exists_highest_vector (U ⊓ Uᗮ.comap (A - ofReal _ • 1))
    ((S.hasEigenvalue_eigenvalues rfl eigenIndex).imp bot_unique fun u ↦ by
    simpa [B, ← orthogonalProjectionOnto_eq_zero_iff] using ·.le (x := u))
    fun a b equal y ↦ .imp (by tauto) fun t u v ↦ by
      have commuteA : Commute (ρ.E a b) A :=
        (((k a b equal).smul_right α).mul_right (commute_E_casimirK equal)).sub_right
          ((k a b equal).smul_right β)
      let scalar : ℂ := ofReal (S.eigenvalues rfl eigenIndex)
      have commuteShift : Commute (ρ.E a b) (A - scalar • 1) :=
        commuteA.sub_right ((Commute.one_right _).smul_right scalar)
      have interchange : (A - scalar • 1) (ρ.E a b y) =
          ρ.E a b ((A - scalar • 1) y) :=
        DFunLike.congr_fun commuteShift.eq.symm y
      change ⟪u, (A - scalar • 1) (ρ.E a b y)⟫_ℂ = 0
      rw [interchange]
      simpa [h.1, equal] using t _ (hU b a equal.symm v)
  have ⟨w, hw, e⟩ := not_forall₂.1 (inner_self_ne_zero.2 o <| hx.filtration_le_of_word_mem
    (innerSLFlip ℂ z).ker (by simp_all [h.1]) · (hs u))
  have p : l.IsKHighest ρ (wordWeight ν w) z := ⟨fun a ↦ by
    have := h.1 a a (ρ.word w x) z; simp_all [field, hx.E_word_eq_wordWeight_smul], T⟩
  nlinarith [H w (by tauto) hw, pow_pos (norm_pos_iff.2 o) 2, Finset.sum_nonneg (s := univ)
    (fun i _ ↦ mul_self_nonneg ‖J i z‖),
    by simpa [A, p.casimirK_eq_smul, sq, ← i] using congr(re $(f z u))]

open Matrix.Norms.L2Operator in
/-- Let l have some gap, `IsUnitaryCasimirGe` hold, x be K-highest of weight ν, |ν_a| ≤ L. For y in
M_s (`GlModule.filtration`) and any matrix X: Xy ∈ M_{s+1} and ‖Xy‖ ≤ (n+1)⁴(L+1+s)‖X‖‖y‖, with ‖X‖
the operator norm. -/
lemma HCParam.IsKHighest.norm_apply_le_of_mem_filtration {L : ℕ} (hx : l.IsKHighest ρ ν x) (h :
  IsUnitaryCasimirGe l ρ) [hg : l.HasGap A] (hR : ∀ a, |ν a| ≤ L) (hy : y ∈ ρ.filtration ε x s) X :
  ρ X y ∈ ρ.filtration ε x (s + 1) ∧ ‖ρ X y‖ ≤ (card n + 1) ^ 4 * (L + 1 + s) * ‖X‖ * ‖y‖ := by
  have := hx.finite_filtration h
  have f := hx.casimirK_bound_of_highest h (-1) _ le_rfl (by grind [E_mem_filtration]) (J := ![1])
    ⟨1, by simp⟩ hy fun w _ _ ↦ antitone_mul_left (by simp) (cast_mono (sum_mono fun a ↦ by
    apply @mul_le_mul_of_natAbs_le _ _ (L + s) (L + s + card n) <;> grind [twoRho,
      hx.E_word_eq_wordWeight_smul w a]))
  simp only [Nat.cast_add, sum_const, card_univ, Int.nsmul_eq_mul, cast_mul, cast_natCast, cast_add,
    neg_mul, one_mul, Nat.succ_eq_add_one, Nat.reduceAdd, univ_unique, Fin.default_eq_zero,
    Fin.isValue, Matrix.cons_val_fin_one, one_apply_eq_self, card_singleton, one_smul,
    neg_le_neg_iff,
    ρ.apply_eq_sum X, ← sum_product', univ_product_univ, LinearMap.coe_sum, LinearMap.coe_smul,
    Finset.sum_apply, Pi.smul_apply, mem_univ, E_mem_filtration_succ hy, imp_self, implies_true,
    sum_smul_mem, true_and, ge_iff_le] at *
  grw [← sq_le_sq₀ ?_ (by bound), norm_sum_le, norm_smul_le, norm_apply_le_l2_opNorm, ← mul_sum,
    mul_pow, sq_sum_le_card_mul_sum_sq,
    le_trans (a := ∑ _, _) ?_ (add_le_add_three f f (_root_.neg_le_neg
    (h.2 y)))] <;> simp only [sq, card_univ, card_prod, Nat.cast_mul, sum_prod_type_right,
      h.inner_casimir, Units.val_mul, cast_mul, sum_filter, ofReal_sum, re_sum, ofReal_re,
      ← sum_add_distrib, Pi.one_apply, filter_true, ofReal_mul, ofReal_intCast, mul_re, intCast_re,
      intCast_im, mul_zero, sub_zero, ofReal_im, mul_im, zero_mul, add_zero, le_add_neg_iff_add_le,
      norm_nonneg]
  · grw [casimirValue, (sq_abs _).ge, cast_abs.ge, abs_twoRho_le, ← sub_nonneg]
    simp [sub_div, -sub_nonneg]
    ring_nf
    positivity
  · congr! 2
    split <;> simp_all [← cast_mul]

attribute [-simp] Module.End.ofNat_apply

attribute [local simp ←] ofReal_pow mul_sum

attribute [local simp] sum_prod_type E_mem_filtration Ring.lie_def add_mul mul_add mul_sub

private structure FiltrationDetector {n : Type} [Fintype n] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε} (l : HCParam ε) (ρ : GlModule n H)
    (x : H) (k : ℕ) {I : Type} [Fintype I] (J : I → End ℂ H) : Prop where
  invariant : IsKInvariantForm ε ρ J
  vanishes : ∀ a ∈ (ρ.filtration ε x k)ᗮ, ∀ i, J i a = 0
  crossBound : ∀ a ∈ (ρ.filtration ε x k)ᗮ, ∀ i,
    ∑ p, ∑ q, 2 * ‖J i (ρ.E q p a)‖ ^ 2 ≤
      ∑ p, ∑ q, ∑ c, ∑ d with ε c = ε d,
        2 * re ⟪ρ.E d c (J i (ρ.E q p a)), J i (⁅ρ.E q p, ρ.E d c⁆ a)⟫_ℂ
  detects : ∀ a, (∀ m < k, a ∈ (ρ.filtration ε x m)ᗮ) → (∀ i, J i a = 0) →
    a ∈ (ρ.filtration ε x k)ᗮ
  casimirBound : ∀ a, (∀ m < k, a ∈ (ρ.filtration ε x m)ᗮ) →
    (l.casimirKValue l.lowestKType + 2 * k) * ∑ i, ‖J i a‖ ^ 2 ≤
      ∑ i, ∑ c, ∑ d with ε c = ε d, (‖J i (ρ.E d c a)‖ ^ 2 - ‖⁅ρ.E d c, J i⁆ a‖ ^ 2)

private lemma FiltrationDetector.succ {n : Type} [Fintype n] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε} {l : HCParam ε}
    {ρ : GlModule n H} {x : H} {k : ℕ} {I : Type} [Fintype I] {J : I → End ℂ H}
    (h : IsUnitaryCasimirGe l ρ) (detector : FiltrationDetector l ρ x k J) :
    FiltrationDetector l ρ x (k + 1) fun (p, q, i) ↦ J i * ρ.E q p := by
  have lowers {m a X} : a ∈ (ρ.filtration ε x (m + 1))ᗮ → ρ X a ∈ (ρ.filtration ε x m)ᗮ := by
    simp_all [ρ.apply_eq_sum X, mem_orthogonal', h.1, E_mem_filtration_succ]
  have lowerSteps {a : H} (earlier : ∀ m < k + 1, a ∈ (ρ.filtration ε x m)ᗮ) (p q : n) :
      ∀ m < k, ρ.E q p a ∈ (ρ.filtration ε x m)ᗮ :=
    fun m hm ↦ lowers (X := .single q p 1) (earlier (m + 1) (Nat.succ_lt_succ hm))
  refine ⟨detector.invariant.mul_E h,
    fun a ha (p, q, i) ↦ detector.vanishes _ (lowers (X := .single q p 1) ha) i,
    ?_, ?_, ?_⟩
  · rintro a ha ⟨p, q, i⟩
    have killed (X : Matrix n n ℂ) : J i (ρ X a) = 0 :=
      detector.vanishes _ (lowers ha) i
    have interchange (Y : Matrix n n ℂ) :
        J i (ρ Y (ρ.E q p a)) = J i (ρ.E q p (ρ Y a)) := by
      rw [ρ.apply_apply_eq_swap_add_bracket, map_add, killed, add_zero]
    simpa [interchange, ← map_bracket, -map_sub, Ring.lie_def] using
      detector.crossBound (ρ.E q p a) (lowers (X := .single q p 1) ha) i
  · intro a earlier killed
    have images (p q : n) : a ∈ ((ρ.filtration ε x k).map (ρ.E p q))ᗮ := by
      rintro _ ⟨y, hy, rfl⟩
      have earlierImage := detector.detects _ (lowerSteps earlier p q) (fun i ↦ killed (p, q, i))
      simp [h.1, earlierImage y hy]
    simp [filtration, ← inf_orthogonal, ← iInf_orthogonal, earlier k k.lt_succ_self, images]
  · intro a earlier
    have level := sum_mono fun p ↦ sum_mono fun q ↦
      detector.casimirBound (ρ.E q p a) (lowerSteps earlier p q)
    have cross := sum_mono fun i ↦ detector.crossBound a (earlier k k.lt_succ_self) i
    have expand (i : I) (p q c d : n) :
        ‖J i (ρ.E q p (ρ.E d c a))‖ ^ 2 - ‖⁅ρ.E d c, J i * ρ.E q p⁆ a‖ ^ 2 =
          ‖J i (ρ.E d c (ρ.E q p a))‖ ^ 2 - ‖⁅ρ.E d c, J i⁆ (ρ.E q p a)‖ ^ 2 +
            2 * re ⟪ρ.E d c (J i (ρ.E q p a)), J i (⁅ρ.E q p, ρ.E d c⁆ a)⟫_ℂ := by
      simp [Ring.lie_def, norm_sub_sq (𝕜 := ℂ)]
    have applyProduct (p q : n) (i : I) (v : H) :
        (J i * ρ.E q p) v = J i (ρ.E q p v) := rfl
    simp only [sum_prod_type, applyProduct, expand, sum_add_distrib]
    simpa [↓sum_comm (α := I), mul_add, add_mul, ← mul_sum, sum_add_distrib, add_assoc]
      using add_le_add level cross

private lemma exists_filtration_detector {n : Type} [Fintype n] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε A} {l : HCParam ε} {ρ : GlModule n H}
    {x : H} [hg : l.HasLargeGap A] (h : IsUnitaryCasimirGe l ρ)
    (hx : l.IsKHighest ρ l.lowestKType x) (k : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (J : I → End ℂ H), FiltrationDetector l ρ x k J := by
  induction k with
  | succ k inductionHypothesis =>
    obtain ⟨I, _, J, detector⟩ := inductionHypothesis
    exact ⟨n × n × I, inferInstance, _, detector.succ h⟩
  | zero =>
    let F := ρ.filtration ε x
    have r {s a X} : a ∈ (F (s + 1))ᗮ → ρ X a ∈ (F s)ᗮ := by simp_all [F, ρ.apply_eq_sum X,
      mem_orthogonal', h.1, E_mem_filtration_succ]
    have := hx.finite_filtration h; let P := (F 0).starProjection.toLinearMap
    have pc c d (e : ε c = ε d) v : P (ρ.E c d v) = ρ.E c d (P v) := by
      apply eq_starProjection_of_mem_of_inner_eq_zero <;>
        simp_all [P, F, ← map_sub, h.1, ↓starProjection_inner_eq_zero]
    have pk {a} : P a = 0 ↔ _ := starProjection_apply_eq_zero_iff _
    have hj : IsKInvariantForm ε ρ ![P] := ⟨P * P, by
      simp_all [commute_iff_eq, DFunLike.ext_iff, P, inner_starProjection_left_eq_right]⟩
    have g a := by simpa +contextual [h.inner_casimir, sum_filter, -Units.val_mul] using (congr(re
      ⟪P a, $(casimirK_eq_smul_of_mem_filtration (y := P a) (coe_mem _) hx.casimirK_eq_smul)⟫_ℂ))
    refine ⟨Fin 1, inferInstance, ![P], hj, fun a h0 0 ↦ pk.2 h0, ?_,
      fun a _ killed ↦ pk.1 (killed 0), ?_⟩
    swap
    · intro a _
      simp +contextual [sum_filter, pc, g, Ring.lie_def]
    intro a h0 i
    have index : i = 0 := Subsingleton.elim _ _
    subst i
    obtain ⟨y, u, z, q, rfl⟩ := (F 1).exists_add_mem_mem_orthogonal a
    have bracketZero (a b c d : n) : P (⁅ρ.E a b, ρ.E c d⁆ z) = 0 := by
      change P ((ρ.ρ (Matrix.single a b 1) * ρ.ρ (Matrix.single c d 1) -
        ρ.ρ (Matrix.single c d 1) * ρ.ρ (Matrix.single a b 1)) z) = 0
      rw [← map_bracket]
      exact pk.2 (r q)
    simp only [Fin.isValue, Matrix.cons_val_fin_one, map_add, r q, pk.2, bracketZero, add_zero,
      ← mul_sum, Nat.ofNat_pos, mul_le_mul_iff_right₀, ge_iff_le]
    have := hx.casimirK_bound_of_highest h 1 (l.casimirKValue l.lowestKType + 4 * card n + 2)
      inf_le_left (by
        intro a b equal v hv
        refine ⟨E_mem_filtration hv.1 equal, pk.1 ?_⟩
        rw [pc a b equal, pk.2 hv.2, map_zero])
      (hj.mul_E h) ⟨u, (add_mem_cancel_right (orthogonal_le le_sup_left q)).1 h0⟩ ?_
    focus
      have := show ∑ p, ∑ q, ∑ c, ∑ d with ε c = ε d, ‖P (⁅ρ.E d c, ρ.E q p⁆ y)‖ ^ 2 ≤ _ by
        simp only [Ring.lie_def, ← map_bracket, map_sub, map_single_mul_single,
          LinearMap.sub_apply]
        grw [filter_subset, norm_sub_le, add_sq_le]
      rw [(hj.mul_E h).sum_inner_casimirK h] at *
      simp +contextual only [pc, implies_true, Nat.succ_eq_add_one, Nat.reduceAdd, g,
        Matrix.cons_val_fin_one, mul_apply_eq_comp, sum_prod_type, univ_unique,
        Fin.default_eq_zero, Fin.isValue, sum_const, card_singleton, one_smul, add_mul, ↓re_sum,
        inner_self_eq_norm_sq_to_K, coe_algebraMap, ← ofReal_pow, ofReal_re, sum_filter, one_mul,
        Ring.lie_def, LinearMap.sub_apply, map_sub, @norm_sub_sq ℂ, RCLike.re_to_complex,
        sum_add_distrib, sum_sub_distrib, ← mul_sum, DFunLike.ite_apply, LinearMap.zero_apply,
        apply_ite (‖P ·‖), map_zero, norm_zero, ite_pow, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_add, mul_ite, mul_zero, sum_ite_irrel,
        Finset.sum_ite_eq, ↓reduceIte, Finset.sum_ite_eq', card_univ, nsmul_eq_mul,
        CStarModule.inner_sub_right, sub_re, ge_iff_le] at *
      rw [sum_comm] at *; linarith
    rintro (_ | ⟨⟨a, b⟩, ⟨⟩⟩) ⟨z, ⟨_, v⟩, hν, k⟩ (_ | ⟨⟨⟩⟩)
    · cases k (v _ self_mem_filtration)
    obtain ⟨e, t⟩ := hg.gap a b (k ∘ v _ ∘ E_mem_filtration self_mem_filtration),
      hν.casimir_bound h (by bound)
    simp [HCParam.casimirKValue, sub_mul, wordWeight] at *
    norm_cast at *; grind [two_mul_lowestKType, twoRho, card_pos_iff.2 ⟨a⟩, le_self_pow₀]

/-- Let λ have gap 500n³+A, `IsUnitaryCasimirGe` hold, x be K-highest of weight Λ, M_s =
`GlModule.filtration`. If Ω_K a = θa with real θ ≤ |Λ+ρ_c|²−|ρ_c|²+s and a is orthogonal to M_s,
then a is orthogonal to every M_t. -/
lemma mem_orthogonal_filtration_of_casimirK {n : Type} [Fintype n] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε A} {l : HCParam ε} {ρ : GlModule n H}
  {x θ} (s : ℕ) [hg :
  l.HasLargeGap A] (h : IsUnitaryCasimirGe l ρ) (hx : l.IsKHighest ρ l.lowestKType x) a
  (ha : ρ.casimirK ε a = ofReal θ • a) (hs : θ - l.casimirKValue l.lowestKType ≤ s) (h0 :
  a ∈ (ρ.filtration ε x s)ᗮ) t : a ∈ (ρ.filtration ε x t)ᗮ := by
  refine t.strongRec fun t hm ↦ ?_
  obtain ⟨I, _, W, detector⟩ := exists_filtration_detector h hx t
  by_cases early : t ≤ s
  · exact orthogonal_le (filtration_mono early) h0
  apply detector.detects a hm
  intro i
  by_contra nonzero
  have positive : 0 < ∑ i : I, ‖W i a‖ ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero (by simpa)⟩
  have bound := detector.casimirBound a hm
  rify at hs early
  grw [sub_le_self] at bound <;>
    nlinarith [by simpa [ha] using congr(re $(detector.invariant.sum_inner_casimirK h a a))]

end GRH

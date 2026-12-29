/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.LinearAlgebra.BlockMatrices
public import LeanPool.GeneralizedRiemannHypothesis.Lib.LocalGL.Shintani.ShintaniLifting

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Local-global compatibility at tame level, away from and at l (known result; see
Lib.GaloisRep.LocalGlobal.LabelCompatibility).

This file: Parahoric types and depth-zero labels; type implies label by Frobenius reciprocity. -/

@[expose] public section

namespace GRH

open NumberField Matrix Polynomial Fintype Function Fint Fin Set MulChar Finset
variable {E n M K ρ : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] {w :
  FinPlace E} [Field K] [Algebra (ResField w) K] [Fintype ρ] {s V} [AddCommGroup V] [Module ℂ V]
  {σ : Representation ℂ (GL ρ (ResField w)) V}

/-- Parahoric type: block 0 of b is the image of e; each k in GL_n(O_w), block triangular mod w
with block 0 equal to x, sends f to ∏χ_l(det k_{l+1})·ψ(det x)·F(x), k_j its block j mod w. -/
def HasParahoricType f hw (e : ρ ↪ n) b (ψ : MulChar (ResField w) ℂ) (χ : Fin s →
  MulChar (ResField w) ℂ) (F : GL ρ (ResField w) → _) := (∀ i, b i = 0 ↔ i ∈ range e) ∧ ∀ k x h,
  submatrix (reduceGL k) e e = x.val → rightRegular ℂ _ (M → ℂ)
  (atSplit hw k.val) f = (∏ l, χ l (blockHom b l.succ ⟨reduceGL k, h⟩).det.val) • ψ x.det • F x

/-- c is monic squarefree of degree d, c(0) ≠ 0, c∏(X − x_{χ_l}) is separable, d + Σt_l = n, and
f has label Ξ_c * ∏(χ_l∘det on GL_{t_l}) at w. -/
def HasProductLabel (f : Gf E n → M → ℂ) hw T [IsFaithfulMulChar K T] d (c : (ResField w)[X])
  (χ : _ → _) (t : Fin s → ℕ) := IsLabel d c ∧ Separable (c * ∏ l, (X - C (charName T (χ l)).val)) ∧
  d + ∑ l, t l = card n ∧ HasLabel f hw (labelChar T c * ∏ l, (detChar (χ l)).rankPart (t l)).evalGL

/-- Type implies label (Frobenius reciprocity): let c be a label of degree |ρ|, c' its roots
scaled by x_ψ, the χ_l distinct, c'(x_{χ_l}) ≠ 0, and Σ conj(Ξ_c(x))F(x) ≠ 0. Then
`HasParahoricType` gives `HasProductLabel` for c', the χ_l and the block sizes. -/
lemma HasParahoricType.hasProductLabel {f hw e y b c ψ} {χ : Fin s → _} (L : V →ₗ[ℂ] Gf E n →
  M → ℂ) (hL : Injective L) (h₂ : σ.asAlgebraHom (labelIdem ρ c) y ≠ 0) (h :
  HasParahoricType f hw e b ψ χ (L <| σ · y)) (hχ : Injective χ) : let T := faithfulChar (ResField
    w); let a := c.scaleRoots (charName T ψ); (∀ l, ¬a.IsRoot
      (charName T (χ l)).val) → HasProductLabel f hw T (card ρ) a χ (card {i // b i = ·.succ}) := by
  intro T a hψ
  let Ξ := (labelChar (faithfulChar (ResField w)) c).evalGL (n := ρ)
  have nonzero : IsLabel (card ρ) c ∧
      (∑ x, (Ξ 1 / (card (GL ρ (ResField w)) : ℂ) * starRingEnd ℂ (Ξ x)) • σ x y) ≠ 0 := by
    simpa [Ξ, labelIdem, asAlgebraHom_eq_sum, apply_ite, ite_apply] using h₂
  exact
  let ε := (Equiv.subtypeEquivRight h.1).trans e.toEquivRange.symm
  have h₁ k g := h.2 k (reindexGL ε (blockHom b 0 ⟨_, g⟩)) g rfl
  have hK k _ := .symm (by simpa [*] using h₁ 1)
  have H g x y := by simpa using hK (y⁻¹ * g * x)
  have d := nonzero.1.scaleRoots _
  ⟨d, (PerfectField.separable_iff_squarefree.2 d.2.1).mul (by simpa [Units.val_inj, Injective,
    separable_prod_X_sub_C_iff]) (.symm (.prod_left (by simpa [dvd_iff_isRoot,
    (prime_X_sub_C _).coprime_iff_not_dvd]))), by simp [sum_univ_succ, card_congr ε, ← card_congr
    (.sigmaFiberEquiv b)], hK, fun z ↦ nonzero.2 (hL (by
  ext; have := congrFun₂ ((sum_evalGL_prod_eq_zero_iff b (F :=
    cons _ (detChar ∘ χ)) (cases (lift_labelChar_self T d) fun _ ↦ lift_detChar T rfl) _ fun _ _ ↦
    H _ _ (surjInv reduceGL_surjective _) (by simp [surjInv_eq])).1
    (by simpa [prod_univ_succ, card_congr ε, rankPart_labelChar, d] using z) 1) ‹_› ‹_›
  simp only [ne_eq, IsRoot.def, GeneralLinearGroup.val_det_apply, val_reindexGL_apply,
    det_submatrix_equiv_self, Subtype.forall, mul_assoc, ↓finsum_eq_sum_of_fintype, RCLike.star_def,
    prod_univ_succ, cons_zero, ← labelChar_mul_det nonzero.1, cons_succ, Function.comp_apply,
    evalGL_detChar, star_mul', star_apply', inv_apply_eq_inv', star_prod, prod_inv_distrib,
    mul_one, surjInv_eq, SetLike.coe_mem, h₁, Subtype.coe_eta, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, prod_ne_zero_iff, Finset.mem_univ, apply_eq_zero_iff, ↓isUnits_det_units,
    not_true_eq_false, not_false_eq_true, imp_self, implies_true, inv_mul_cancel_left₀,
    Pi.zero_apply, map_sum, map_smul, ← mul_sum, map_zero, mul_eq_zero, div_eq_zero_iff,
    Nat.cast_eq_zero, Fintype.card_ne_zero, or_false] at *
  simp_rw [Hall.evalGL, ← simClassOf_submatrix ε.symm, ← finsum_eq_sum_of_fintype] at *
  exact .inr
    ((mul_eq_zero_iff_right (by simp)).1 ((finMean_comp_surjective ((reindexGL ε).toMonoidHom.comp
    (blockHom b 0)).toAdditive (⟨⟨extendGL e ·, fun _ ↦ by grind [one_apply_ne, extendGL_spec]⟩,
    Units.ext (extendGL_spec ..).1⟩) _).symm.trans (mul_eq_zero_of_left this _)))))⟩

end GRH

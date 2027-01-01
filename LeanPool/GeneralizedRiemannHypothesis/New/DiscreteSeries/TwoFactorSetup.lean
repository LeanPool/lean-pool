/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.DiscreteSeries.GaussianShape

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Discrete series coefficients near 1 and explicitly large Bessel functions (see
New.DiscreteSeries.RestrictionLemma).

This file: Steep parameters, phase cancellation; integrand is large only near diagonal U(X). -/

@[expose] public section

namespace GRH

noncomputable section

open Finset Matrix Norms.Frobenius Complex ComplexConjugate Set ComplexOrder Int HCParam Sgn


variable {n m X S : Type} [Fintype n] [Fintype m] [Fintype X] [Group S] {ε} (l : @HCParam n ε) {η}
  (k : @HCParam m η) (j : S →* USign ε × USign η) (τ : X → m) (B : ℝ) {M} (e : X ⊕ Fin M ≃ n) (φ :
  S → ℂ) {u : Matrix X X ℂ}

/-- For a pair of matrices x = (x₁, x₂), the number tr(Λx₁) − tr(Λ'x₂), with Λ, Λ' the diagonal
matrices of the weights `HCParam.lowestKType` of l and k. -/
def HCParam.phase (x : Matrix n n ℂ × Matrix m m ℂ) :=
  (intDiagonal l.lowestKType * x.1).trace - (intDiagonal k.lowestKType * x.2).trace

/-- With indices numbered by X and 0 ≤ i < M: sign + and Λ = 0 on X; on the rest, signs (−1)^i
and Λ strictly decreasing within [−3B, −B]. -/
structure IsSteep where
  sign_inl x : ε (e (.inl x)) = 1
  sign_inr i : ε (e (.inr i)) = (-1) ^ i.val
  weight_eq_zero x : l.lowestKType (e (.inl x)) = 0
  weight_strictAnti : StrictAnti fun i ↦ l.lowestKType (e (.inr i))
  weight_mem i : (l.lowestKType (e (.inr i)) : ℝ) ∈ Icc (-3 * B) (-B)

/-- For a homomorphism j : S → U(diag ε) × U(diag η) and s in S, the pair of matrices (g − 1, g'
− 1), where j(s) = (g, g'). -/
abbrev subOnePair s := ((j s).1.val.val - 1, (j s).2.val.val - 1)

/-- For parameters l = 2λ, k = 2λ', j(s) = (g, g') and any function φ on S, the function θ(s) =
ψ_λ(g) conj(ψ_λ'(g')) e^{−φ(s)}. -/
def HCParam.laplaceIntegrand s := l.dsCoeff (j s).1 * conj (k.dsCoeff (j s).2) * cexp (-φ s)

/-- Hypotheses for Laplace's method on S, j(s) = (g, g'): `IsSteep`; φ = tr Λ(g−1) − tr
Λ'(g'−1), additive, imaginary; tr(g−1) = tr(g'−1); j(S) contains U(X) diagonally; sign and
size conditions on Λ'. -/
structure IsTwoFactor extends IsSteep l B e where
  phase_eq s : l.phase k (subOnePair j s) = φ s
  trace_eq s : (subOnePair j s).1.trace = (subOnePair j s).2.trace
  phase_mul s t : φ (s * t) = φ s + φ t
  re_phase s : (φ s).re = 0
  sign_weight_right x : η (τ x) = 1 ∧ k.lowestKType (τ x) = 0
  weight_bounds_right i i' : 0 ≤ k.lowestKType i ∧ (η i ≠ η i' → k.lowestKType i ≤ 3 * B)
  exists_diagonal : ∀ u ∈ unitaryGroup X ℂ, ∃ s, subOnePair j s = (inclMatrix ℂ (e ∘ .inl) *
    (u - 1) * (inclMatrix ℂ (e ∘ .inl))ᴴ, inclMatrix ℂ τ * (u - 1) * (inclMatrix ℂ τ)ᴴ)

attribute [local simp] diagonal_apply phase Matrix.mul_apply

lemma exists_unitary_sub_one_eq_inclMatrix {Y : Type} [Finite Y] (e : X ⊕ Y ≃ n) (h : ∀ x,
  ε (e (.inl x)) = 1) (k : uᴴ * u = 1) : ∃ s : USign ε, s.val.val - 1 =
  inclMatrix ℂ (e ∘ .inl) * (u - 1) * (inclMatrix ℂ (e ∘ .inl))ᴴ := by
  let := Fintype.ofFinite Y
  exact ⟨U.of IsHermInvolution.isUnit _
    (by simp_all [← ext_iff, inclMatrix, signMatrix, reindex_equiv e]), add_sub_cancel_left ..⟩

private lemma two_mul_re_sub_one_apply (g : USign ε) (i : n) :
    2 * ((g.val.val - 1) i i).re =
      2 * ∑ j : n, ‖(g.val.val - blockDiagPart ε g) i j‖ ^ 2 - ∑ j : n,
          ‖(g.val.val - 1) i j‖ ^ 2 := by
  have h_form : g.val.val * (signMatrix ε * g.val.valᴴ * signMatrix ε) = 1 := by
    rw [← U.inv_mat, mul_nonsing_inv _ g.val.det_ne_zero.isUnit]
  generalize g.val.val = A at h_form ⊢
  have h_signed : ∑ j : n, (‖A i j‖ ^ 2 - 2 * ‖(A - blockDiagPart ε A) i j‖ ^ 2) = 1 := by
    have h_entry : (A * (signMatrix ε * Aᴴ * signMatrix ε)) i i = 1 := by
      rw [h_form, Matrix.one_apply_eq]
    rw [← ofReal_inj, ofReal_one, ← h_entry, Matrix.mul_apply, ofReal_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rcases units_eq_one_or (ε i) with hi | hi <;> rcases units_eq_one_or (ε j) with hj | hj <;>
      simp [signMatrix, blockDiagPart, hi, hj, mul_conj', two_mul]
  have h_shift (j : n) :
      ‖(A - 1) i j‖ ^ 2 = ‖A i j‖ ^ 2 + if i = j then 1 - 2 * (A i i).re else 0 := by
    rcases eq_or_ne i j with rfl | hij
    · simp [Complex.sq_norm, normSq_apply]
      ring
    · simp [hij]
  simp only [sum_sub_distrib, ← mul_sum] at h_signed
  rw [sum_congr rfl fun j _ ↦ h_shift j]
  simp only [sum_add_distrib, sum_ite_eq, Finset.mem_univ, ite_true, Matrix.sub_apply,
    Matrix.one_apply_eq, Complex.sub_re, Complex.one_re]
  simp only [Matrix.sub_apply] at h_signed
  linarith

lemma norm_sq_add_re_trace_le (g : USign ε) (a C : ℝ) (v w : n → ℤ) (h : ∀ i j, a * v i ^ 2 ≤ w i ∧
    (ε i ≠ ε j → w i ≤ C)) : a * ‖intDiagonal v * (g.val.val - 1)‖ ^ 2 + 2 *
  (intDiagonal w * (g.val.val - 1)).trace.re ≤ 2 * C * ‖g.val.val - blockDiagPart ε g‖ ^ 2 := by
  set x : Matrix n n ℂ := g.val.val - 1
  set y : Matrix n n ℂ := g.val.val - blockDiagPart ε g with hy
  have h_row (i : n) : 2 * (x i i).re = 2 * ∑ j : n, ‖y i j‖ ^ 2 - ∑ j : n, ‖x i j‖ ^ 2 :=
    two_mul_re_sub_one_apply g i
  have h_trace : 2 * (intDiagonal w * x).trace.re =
      ∑ i : n, w i * (2 * ∑ j : n, ‖y i j‖ ^ 2 - ∑ j : n, ‖x i j‖ ^ 2) := by
    simp only [← h_row]
    simp [trace, re_sum, mul_sum, mul_left_comm]
  have h_norm : ‖intDiagonal v * x‖ ^ 2 = ∑ i : n, v i ^ 2 * ∑ j : n, ‖x i j‖ ^ 2 := by
    simp [frobenius_norm_sq_eq_sum, mul_pow, sq_abs, mul_sum]
  have h_noncompact (i : n) : w i * ∑ j : n, ‖y i j‖ ^ 2 ≤ C * ∑ j : n, ‖y i j‖ ^ 2 := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun j _ ↦ ?_
    rcases eq_or_ne (ε i) (ε j) with hij | hij
    · simp [hy, blockDiagPart, hij]
    · exact mul_le_mul_of_nonneg_right ((h i j).2 hij) (sq_nonneg _)
  rw [h_trace, h_norm, frobenius_norm_sq_eq_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  have h_weight : a * v i ^ 2 * ∑ j : n, ‖x i j‖ ^ 2 ≤ w i * ∑ j : n, ‖x i j‖ ^ 2 :=
    mul_le_mul_of_nonneg_right ((h i i).1) (by positivity)
  linarith [h_noncompact i]

/-- Let `g` be in `U(ε) = USign ε`, the unitary group of the diagonal matrix of the signs
`ε : n → ℤˣ`. Then `‖g - 1‖² = 2 ‖y‖² - 2 re tr (g - 1)` in Frobenius norms, where
`y = g.1.1 - blockDiagPart ε g` keeps the entries `g i j` with `ε i ≠ ε j` and is zero elsewhere. -/
lemma norm_sub_one_sq (g : USign ε) :
    ‖g.val.val - 1‖ ^ 2 =
      2 * ‖g.val.val - blockDiagPart ε g‖ ^ 2 - 2 * (g.val.val - 1).trace.re := by
  set x : Matrix n n ℂ := g.val.val - 1
  set y : Matrix n n ℂ := g.val.val - blockDiagPart ε g
  have h_row (i : n) : ∑ j : n, ‖x i j‖ ^ 2 = 2 * ∑ j : n, ‖y i j‖ ^ 2 - 2 * (x i i).re := by
    linarith [two_mul_re_sub_one_apply g i]
  calc ‖x‖ ^ 2 = ∑ i : n, ∑ j : n, ‖x i j‖ ^ 2 := frobenius_norm_sq_eq_sum
    _ = ∑ i : n, (2 * ∑ j : n, ‖y i j‖ ^ 2 - 2 * (x i i).re) := sum_congr rfl fun i _ ↦ h_row i
    _ = 2 * ‖y‖ ^ 2 - 2 * x.trace.re := by
      simp [frobenius_norm_sq_eq_sum, trace, re_sum, mul_sum, sum_sub_distrib]

omit [Fintype n] in
lemma conjTranspose_signMatrix : (signMatrix ε)ᴴ = signMatrix ε := by simp [signMatrix]

lemma norm_signMatrix_mul (A : Matrix n n ℂ) : ‖signMatrix ε * A‖ = ‖A‖ :=
  frobenius_norm_mul_of_unitary (by rw [conjTranspose_signMatrix, signMatrix_mul_self]) A

lemma norm_signMatrix_mul_conjTranspose_mul_signMatrix (A : Matrix n n ℂ) :
    ‖signMatrix ε * Aᴴ * signMatrix ε‖ = ‖A‖ := by
  rw [mul_assoc, norm_signMatrix_mul, ← conjTranspose_signMatrix (ε := ε), ← conjTranspose_mul,
    frobenius_norm_conjTranspose, norm_signMatrix_mul]

variable {l k j τ B e φ}

lemma IsTwoFactor.phase_logOneAdd (H :
  IsTwoFactor l k j τ B e φ) s (a : ‖(subOnePair j s).1‖ ≤ 2⁻¹) (b : ‖(subOnePair j s).2‖ ≤ 2⁻¹) :
  l.phase k ((subOnePair j s).map logOneAdd logOneAdd) = φ s := by
  have p i t : l.phase k (subOnePair j s ^ i * subOnePair j s * (1 + subOnePair j t)) = 0 ^ i * φ
    s := by
      induction i generalizing t with
      | zero =>
        have := H.phase_mul s t
        simp_all [← H.phase_eq, sub_mul, mul_sub]
        grind
      | succ i ih =>
        have := ih (s * t)
        simp_all [← H.phase_eq, pow_succ, sub_mul, mul_sub]
        grind
  have := intervalIntegral.integral_congr_Ioo_of_le (μ := by volume_tac) zero_le_one fun r o ↦
    have G {n} [Fintype n] {X D : Matrix n n ℂ} (h : ‖X‖ ≤ 2⁻¹) :=
      ((hasSum_geom_series_inverse (-r • X) (by simp; grind [norm_smul_le_of_le_one r h])).mul_right
      X).mapL (traceLinearMap .. ∘ₗ .mulLeft ℂ D).toContinuousLinearMap
    ((G a).sub (G b)).unique (hasSum_single 0 fun i _ ↦ by
      simpa [↓smul_pow, *] using Or.inl (p i 1))
  simp_all [← H.phase_eq, trace_mul_logOneAdd, ← nonsing_inv_eq_ringInverse]

open MatMul

lemma dsCoeff_mul_eq_of_zero_weight_block {σ} (z : ∀ x : X, ε (σ x) = 1 ∧ l.lowestKType (σ x) = 0)
  {k g t : USign ε} (hk : k.val.val - 1 = inclMatrix ℂ σ * (u * (inclMatrix ℂ σ)ᴴ)) (e : t = k *
      g) :
  intDiagonal l.lowestKType * (k.val.val - 1) = 0 ∧ l.dsCoeff t =
  l.dsCoeff g ∧ ‖t.val.val - 1‖ ^ 2 + 2 * (t.val.val - 1).trace.re ≤ 2 *
      ‖g.val.val - blockDiagPart ε g‖ ^ 2 :=
  have F i j : i ∉ range σ ∨ j ∉ range σ → k.val i j = ite (i = j) 1 0 := by
    simp_all [or_imp, sub_eq_iff_eq_add, inclMatrix, eq_comm]
  have M x : weightMinors l.lowestKType (k * x) = weightMinors l.lowestKType x :=
    finprod_congr fun t ↦ by rw [principalMinor_mul (by grind), principalMinor_eq_det,
    (?_ : 1 - _ = ite (t ≤ 0) k.val.val 1)] <;> split <;> simp [field, ← ext_iff] <;> grind
  have c : ↑k ∈ blockDiagAlg ε := by grind [mem_blockDiagAlg]
  ⟨ext (by simp; grind), by
    simpa [*, ← frobenius_norm_mul_of_unitary (U_one_mem_unitaryGroup ⟨_, mem_maxCompactU.2 c⟩).1
      (g - _), dsCoeff, flenstedJensen] using norm_sq_add_re_trace_le t 1 1 1 1⟩

lemma norm_dsCoeff_pow_four_le {h} [hg : l.HasLargeGap h] (g : USign ε) : ‖l.dsCoeff g‖ ^ 4 ≤
  (1 + ‖g.val.val - blockDiagPart ε g‖ ^ 2)⁻¹ ^ h := by
  have b (X : Matrix n n ℂ) (H := X.posSemidef_conjTranspose_mul_self) (e := H.eigenvalues_nonneg) :
      1 + ‖X‖ ^ 2 ≤ ‖(Xᴴ * X).charpoly.eval (-1)‖ := by
    rw [← ofReal_re (_ ^ 2), ← trace_star_mul_self_eq_norm_sq]; simpa [H.1.charpoly_eq,
      Polynomial.eval_prod, ← neg_add',
      -neg_add_rev, *, H.1.trace_eq_sum_eigenvalues, add_nonneg, ← re_eq_norm.2] using
      univ.induction_on (by simp) (by
        simp_intro a s ..
        nlinarith [e a, s.sum_nonneg (fun i _ ↦ e i)])
  grw [b, eval_charpoly, (?_ : _ - _ = -((blockDiagPart ε g)ᴴ * blockDiagPart ε g)), pow_mul _ 2 2,
    det_neg, (le_div_iff₀ _).2 (norm_dsCoeff_sq_mul_det_pow_le_one hg (by bound) g)] <;> simp [sq,
    mul_pow, ↓map_neg]
  linear_combination (norm := (simp [blockDiagPart_eq, IsHermInvolution.mul_self,
    IsHermInvolution.isHermitian.eq]; module)) congr(blockDiagPart ε ($(g.property) * signMatrix ε))

/-- Assume `IsTwoFactor`, B ≥ 1, 0 < r ≤ 1/100. If j(s) = (g, g') has ‖g−a_g‖²+‖g'−a_{g'}‖² ≤ r²
(Frobenius, a the block diagonal part), some t has θ(t) = θ(s), θ = `HCParam.laplaceIntegrand`, with
both components of j(t)−1 of norm ≤ 10r. -/
lemma IsTwoFactor.exists_near_one (H : IsTwoFactor l k j τ B e φ) r (hB : 1 ≤ B) (e0 : 0 < r) (he :
  r ≤ 100⁻¹) s (h : ‖(j s).1.val.val - blockDiagPart ε (j s).1‖ ^ 2 +
  ‖(j s).2.val.val - blockDiagPart η
  (j s).2‖ ^ 2 ≤ r ^ 2) : ∃ t, l.laplaceIntegrand k j φ s =
  l.laplaceIntegrand k j φ t ∧ ‖(subOnePair j t).1‖ ≤ 10 * r ∧ ‖(subOnePair j t).2‖ ≤ 10 * r := by
  let χ i : ℤ := (e.symm i).elim 0 1
  let Q := inclMatrix ℂ (e ∘ Sum.inl)
  have Qeq : Qᴴ * Q = 1 ∧ intDiagonal χ = 1 - Q * Qᴴ ∧ signMatrix ε * Q = Q := by
    simp [← ext_iff, reindex_equiv e, Q, inclMatrix, signMatrix, χ, H.sign_inl]
  let c := (1 - Q * Qᴴ) * (subOnePair j s).1
  have lower (i : n) : B * (χ i : ℝ) ^ 2 ≤ (-l.lowestKType) i := by
    obtain ⟨x | a, rfl⟩ := e.surjective i
    · simp [χ, H.weight_eq_zero]
    · simpa [χ, le_neg] using (H.weight_mem a).2
  have upper (i : n) : ((-l.lowestKType) i : ℝ) ≤ 3 * B := by
    obtain ⟨x | a, rfl⟩ := e.surjective i
    · simp [H.weight_eq_zero, show 0 ≤ B by linarith]
    · simpa [neg_le] using (H.weight_mem a).1
  have diagonalNeg (w : n → ℤ) : intDiagonal (-w) = -intDiagonal w := by
    ext i j
    by_cases same : i = j <;> simp [intDiagonal, same]
  have firstTrace := norm_sq_add_re_trace_le (j s).1 B (3 * B) χ (-l.lowestKType)
    (fun i _ ↦ ⟨lower i, fun _ ↦ upper i⟩)
  have secondTrace := norm_sq_add_re_trace_le (j s).2 0 (3 * B) 0 k.lowestKType
    (mod_cast H.weight_bounds_right)
  have traceDifference := H.phase_eq s ▸ H.re_phase s
  have phaseReal : (intDiagonal l.lowestKType * (subOnePair j s).1).trace.re =
      (intDiagonal k.lowestKType * (subOnePair j s).2).trace.re := by
    exact sub_eq_zero.mp (by simpa [phase] using traceDifference)
  have cBound : ‖c‖ ^ 2 ≤ 6 * r ^ 2 := by
    have firstBound : B * ‖c‖ ^ 2 -
        2 * (intDiagonal l.lowestKType * (subOnePair j s).1).trace.re ≤
          2 * (3 * B) * ‖(j s).1.val.val - blockDiagPart ε (j s).1‖ ^ 2 := by
      rw [diagonalNeg, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re] at firstTrace
      simpa only [c, Qeq.2.1, sub_eq_add_neg, mul_neg] using firstTrace
    have secondBound : 2 * (intDiagonal k.lowestKType * (subOnePair j s).2).trace.re ≤
        2 * (3 * B) * ‖(j s).2.val.val - blockDiagPart η (j s).2‖ ^ 2 := by simpa using secondTrace
    have positiveB : 0 < B := zero_lt_one.trans_le hB
    have scaled := mul_le_mul_of_nonneg_left h (show 0 ≤ 6 * B by positivity)
    exact le_of_mul_le_mul_left (a := B)
      (by linarith only [firstBound, secondBound, phaseReal, scaled]) positiveB
  have traceControl : -‖c‖ ^ 2 - 2 * c.trace.re ≤ 0 := by
    have χBound (i : n) : (-1 : ℝ) * χ i ^ 2 ≤ (-χ) i := by
      obtain ⟨a | b, rfl⟩ := e.surjective i <;> simp [χ]
    have χUpper (i : n) : ((-χ) i : ℝ) ≤ 0 := by
      obtain ⟨a | b, rfl⟩ := e.surjective i <;> simp [χ]
    have bound := norm_sq_add_re_trace_le (j s).1 (-1) 0 χ (-χ)
      (fun i _ ↦ ⟨χBound i, fun _ ↦ χUpper i⟩)
    rw [diagonalNeg, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re] at bound
    simpa only [c, Qeq.2.1, sub_eq_add_neg, mul_neg, neg_one_mul, mul_zero, zero_mul] using bound
  have ⟨⟨_, f, _⟩, v⟩ := inv_one_add_bounds (norm_smul_of_nonneg one_half_pos.le c).le
  set W : Matrix n n ℂ := _⁻¹
  let N := (subOnePair j s).1 * W * Q
  have a := mem_unitaryGroup_iff (A := 1 + Nᴴ * Q).2 (by
    linear_combination (norm := (simp [star, N, c, *, IsHermInvolution.isHermitian.eq,
      ← (signMatrix ε).mul_assoc Q]; module)) congr(Qᴴ * Wᴴ *
      $((j s).1.property) * W * Q - (signMatrix ε * $f * Q)ᴴ * N - Nᴴ * signMatrix ε * $f * Q))
  obtain ⟨s₀, s₀Eq⟩ := H.exists_diagonal _ a
  have h₁ : (subOnePair j s₀).1 = Q * ((1 + Nᴴ * Q - 1) * Qᴴ) := by
    simpa only [Q, Matrix.mul_assoc] using congrArg Prod.fst s₀Eq
  have h₂ : (subOnePair j s₀).2 =
      inclMatrix ℂ τ * ((1 + Nᴴ * Q - 1) * (inclMatrix ℂ τ)ᴴ) := by
    simpa only [Matrix.mul_assoc] using congrArg Prod.snd s₀Eq
  let T := (subOnePair j (s₀ * s)).1
  obtain ⟨k₁, k₂⟩ := dsCoeff_mul_eq_of_zero_weight_block (⟨H.sign_inl ·, H.weight_eq_zero _⟩)
    h₁ congr($(j.map_mul _ s).1), H.trace_eq _ ▸ dsCoeff_mul_eq_of_zero_weight_block
    H.sign_weight_right h₂ congr($(j.map_mul _ s).2), ((re_le_norm _).trans (norm_trace_mul_le
    (norm_sub_le T c) v)).trans_eq' (by linear_combination (norm := (simp +zetaDelta
    [eq_add_of_sub_eq h₁, Q.trace_mul_comm, star, ← Qᴴ.mul_assoc Q, *]; ring)) congr(($(a.2) +
    Nᴴ * Q * Qᴴ * $f * Q).trace.re) : _ = c.trace.re - T.trace.re), sq_nonneg (‖T‖ - 2 * ‖c‖)
  use s₀ * s, by simp [laplaceIntegrand, H.phase_mul, ← H.phase_eq, ↓k₁, ↓k₂], ?_, ?_ <;> nlinarith

end

end GRH

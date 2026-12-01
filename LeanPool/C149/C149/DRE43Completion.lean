/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.DRE43GramCompression
public import LeanPool.C149.C149.TwoEigenvalueBonus
public import LeanPool.C149.C149.ThresholdMass
public import LeanPool.C149.DRE43TraceCompression

/-!
# Weighted frame completion

Relates the capped physical mass and scalar bonus to the trace of the
compressed helper. The completion bound controls the bonus lost under a
partial frame selection by the missing helper mass.
-/

@[expose] public section

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.DRE43Completion
open C003B.BlockGap
open C149.DRE43GramCompression

variable {k I J I₀ J₀ : Type*}
  [Fintype k] [Fintype I] [Fintype J] [Fintype I₀] [Fintype J₀]
  [DecidableEq k] [DecidableEq I] [DecidableEq J]
  [DecidableEq I₀] [DecidableEq J₀]

/-- The actual helper mass of one orthonormal frame's range. -/
def mass (tau : Matrix k k ℂ) (F : Matrix k I ℂ) : ℝ :=
  rTr (tau * (F*Fᴴ))

/-- Actual two-label compression of the fixed physical helper. -/
def weight (tau : Matrix k k ℂ) (F : Matrix k I ℂ) (W : Matrix k J ℂ) :
    Matrix (I ⊕ J) (I ⊕ J) ℂ :=
  fromBlocks (Fᴴ*tau*F) 0 0 (Wᴴ*tau*W)

/-- Capped output low mass, in inverse-dual coordinates. The theorem
physical_capped_mass below identifies it with the physical range mass. -/
def cappedMass (tau : Matrix k k ℂ) (c : ℝ)
    (F : Matrix k I ℂ) (W : Matrix k J ℂ) : ℝ :=
  rTr (weight tau F W * (gram c (Fᴴ*W))⁻¹)

/-- The source scalar bonus D(F,W); this is distinct from its bonus operator. -/
def bonus (tau : Matrix k k ℂ) (c : ℝ)
    (F : Matrix k I ℂ) (W : Matrix k J ℂ) : ℝ :=
  cappedMass tau c F W - (1-c^2)*(mass tau F + mass tau W)

/-- Exact physical capped low mass for any comparison saturating the two
compressed tau bounds. No commutation of comparison blocks is assumed. -/
theorem physical_capped_mass
    (tau C₀ C₁ : Matrix k k ℂ) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hcap₀ : Fᴴ * C₀ * F = Fᴴ * tau * F) (hcap₁ : Wᴴ * C₁ * W = Wᴴ * tau * W) :
    rTr ((C149.PhysicalHS.cqVectors c * C149.PhysicalHS.reference C₀ C₁ *
        (C149.PhysicalHS.cqVectors c)ᴴ) *
      C149.ThresholdMass.rangeProjection
        (C149.DualGram.dualColumns (C149.PhysicalHS.cqVectors c) F W)) =
      cappedMass tau c F W := by
  rw [C149.ThresholdMass.rangeProjection_trace,
    C149.DualGram.dualColumns_compression _ (C149.PhysicalHS.cqVectors_isUnit hc hc1),
    C149.DualGram.cq_dualColumns_gram c hc hc1 F W hF hW, hcap₀, hcap₁]
  rfl

omit [DecidableEq k] [DecidableEq I] in
lemma mass_eq_compressed_trace (tau : Matrix k k ℂ) (F : Matrix k I ℂ) :
    mass tau F = rTr (Fᴴ*tau*F) := by
  rw [mass, ← Matrix.mul_assoc, rTr_mul_comm]
  simp only [Matrix.mul_assoc]

omit [DecidableEq k] [DecidableEq I] [DecidableEq J] in
lemma weight_trace (tau : Matrix k k ℂ) (F : Matrix k I ℂ) (W : Matrix k J ℂ) :
    rTr (weight tau F W) = mass tau F + mass tau W := by
  simp only [weight, rTr_fromBlocks, mass_eq_compressed_trace]

omit [Fintype I₀] [Fintype J₀] [DecidableEq k] [DecidableEq I] [DecidableEq J]
  [DecidableEq I₀] [DecidableEq J₀] in
lemma selected_weight (tau : Matrix k k ℂ) (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (E₀ : Matrix I I₀ ℂ) (E₁ : Matrix J J₀ ℂ) :
    weight tau (F*E₀) (W*E₁) =
      (selector E₀ E₁)ᴴ * weight tau F W * selector E₀ E₁ := by
  simp [weight, selector, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.conjTranspose_mul, Matrix.mul_assoc]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [DecidableEq I₀] [DecidableEq J₀] in
lemma projection_hermitian (E₀ : Matrix I I₀ ℂ) (E₁ : Matrix J J₀ ℂ) :
    ((selector E₀ E₁)*(selector E₀ E₁)ᴴ).IsHermitian :=
  Matrix.isHermitian_mul_conjTranspose_self _

omit [DecidableEq I] [DecidableEq J] in
lemma projection_idempotent (E₀ : Matrix I I₀ ℂ) (E₁ : Matrix J J₀ ℂ)
    (hE₀ : E₀ᴴ * E₀ = 1) (hE₁ : E₁ᴴ * E₁ = 1) :
    ((selector E₀ E₁)*(selector E₀ E₁)ᴴ)*
      ((selector E₀ E₁)*(selector E₀ E₁)ᴴ) =
      (selector E₀ E₁)*(selector E₀ E₁)ᴴ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (selector E₀ E₁)ᴴ, selector_isometry E₀ E₁ hE₀ hE₁]
  simp

omit [DecidableEq I] [DecidableEq J] in
/-- A block-diagonal weight sees exactly the label pinching. -/
lemma trace_labelPinch (H : Matrix I I ℂ) (L : Matrix J J ℂ)
    (A : Matrix (I ⊕ J) (I ⊕ J) ℂ) :
    rTr (fromBlocks H 0 0 L * C149.TwoEigenvalueBonus.labelPinch A) =
      rTr (fromBlocks H 0 0 L * A) := by
  conv_rhs => rw [← Matrix.fromBlocks_toBlocks A]
  simp [C149.TwoEigenvalueBonus.labelPinch, Matrix.fromBlocks_multiply]

omit [DecidableEq I] [DecidableEq J] in
lemma trace_double_labelPinch (H P₀ : Matrix I I ℂ) (L P₁ : Matrix J J ℂ)
    (A : Matrix (I ⊕ J) (I ⊕ J) ℂ) :
    rTr (fromBlocks H 0 0 L * fromBlocks P₀ 0 0 P₁ *
      C149.TwoEigenvalueBonus.labelPinch A * fromBlocks P₀ 0 0 P₁) =
    rTr (fromBlocks H 0 0 L * fromBlocks P₀ 0 0 P₁ * A * fromBlocks P₀ 0 0 P₁) := by
  conv_rhs => rw [← Matrix.fromBlocks_toBlocks A]
  simp [C149.TwoEigenvalueBonus.labelPinch, Matrix.fromBlocks_multiply]

omit [DecidableEq k] in
lemma bonus_trace (tau : Matrix k k ℂ) (c : ℝ)
    (F : Matrix k I ℂ) (W : Matrix k J ℂ) :
    bonus tau c F W = rTr (weight tau F W *
      C149.TwoEigenvalueBonus.bonusOperator c (Fᴴ*W)) := by
  simp only [C149.TwoEigenvalueBonus.bonusOperator, Matrix.mul_sub,
    rTr_sub, Matrix.mul_smul, Matrix.mul_one, rTr_smul, weight,
    trace_labelPinch]
  rw [← weight, weight_trace]
  rfl

omit [DecidableEq I] [DecidableEq J] [DecidableEq I₀] [DecidableEq J₀] in
lemma selected_trace_cycle (T A : Matrix (I ⊕ J) (I ⊕ J) ℂ)
    (E₀ : Matrix I I₀ ℂ) (E₁ : Matrix J J₀ ℂ) :
    rTr (((selector E₀ E₁)ᴴ*T*selector E₀ E₁) *
      ((selector E₀ E₁)ᴴ*A*selector E₀ E₁)) =
    rTr (T*((selector E₀ E₁)*(selector E₀ E₁)ᴴ)*A*
      ((selector E₀ E₁)*(selector E₀ E₁)ᴴ)) := by
  calc
    _ = rTr ((selector E₀ E₁)ᴴ *
        (T*selector E₀ E₁*(selector E₀ E₁)ᴴ*A*selector E₀ E₁)) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [rTr_mul_comm]
      simp only [Matrix.mul_assoc]

omit [DecidableEq I] [DecidableEq J] [DecidableEq I₀] [DecidableEq J₀] in
lemma selected_trace (T : Matrix (I ⊕ J) (I ⊕ J) ℂ)
    (E₀ : Matrix I I₀ ℂ) (E₁ : Matrix J J₀ ℂ) :
    rTr ((selector E₀ E₁)ᴴ*T*selector E₀ E₁) =
      rTr (T*((selector E₀ E₁)*(selector E₀ E₁)ᴴ)) := by
  rw [Matrix.mul_assoc, rTr_mul_comm]
  simp only [Matrix.mul_assoc]

omit [DecidableEq k] in
/-- Inverse compression gives the actual selected scalar bonus bound.
It does not assume that selection commutes with the full Gram or helper. -/
theorem selected_bonus_le
    (tau : Matrix k k ℂ) (hTau : tau.PosSemidef) (c : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1)
    (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (E₀ : Matrix I I₀ ℂ) (E₁ : Matrix J J₀ ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hE₀ : E₀ᴴ * E₀ = 1) (hE₁ : E₁ᴴ * E₁ = 1) :
    bonus tau c (F*E₀) (W*E₁) ≤
      rTr (weight tau F W *
        ((selector E₀ E₁)*(selector E₀ E₁)ᴴ) *
        C149.TwoEigenvalueBonus.bonusOperator c (Fᴴ*W) *
        ((selector E₀ E₁)*(selector E₀ E₁)ᴴ)) := by
  let Jsel := selector E₀ E₁
  let T := weight tau F W
  let P := Jsel*Jselᴴ
  have hp : (weight tau (F*E₀) (W*E₁)).PosSemidef :=
    C149.TwoEigenvalueBonus.block_diagonal_posSemidef _ _
      (hTau.conjTranspose_mul_mul_same (F*E₀))
      (hTau.conjTranspose_mul_mul_same (W*E₁))
  have hi := actual_frame_inverse_compression c hc hc1 F W E₀ E₁ hF hW hE₀ hE₁
  have ht := rTr_mul_nonneg hp (Matrix.le_iff.mp hi)
  rw [Matrix.mul_sub, rTr_sub] at ht
  have hupper : cappedMass tau c (F*E₀) (W*E₁) ≤
      rTr (T*P*(gram c (Fᴴ*W))⁻¹*P) := by
    have hh : rTr (weight tau (F*E₀) (W*E₁) *
        (Jselᴴ*(gram c (Fᴴ*W))⁻¹*Jsel)) =
        rTr (T*P*(gram c (Fᴴ*W))⁻¹*P) := by
      rw [selected_weight]
      exact selected_trace_cycle _ _ E₀ E₁
    change _ - cappedMass tau c (F*E₀) (W*E₁) ≥ 0 at ht
    rw [hh] at ht
    linarith
  have htrace : mass tau (F*E₀) + mass tau (W*E₁) = rTr (T*P) := by
    rw [← weight_trace, selected_weight]
    exact selected_trace _ E₀ E₁
  have hPP : P*P=P := projection_idempotent E₀ E₁ hE₀ hE₁
  have hpinch : rTr (T*P*C149.TwoEigenvalueBonus.labelPinch ((gram c (Fᴴ*W))⁻¹)*P) =
      rTr (T*P*(gram c (Fᴴ*W))⁻¹*P) := by
    have hPblock : P = fromBlocks (E₀*E₀ᴴ) 0 0 (E₁*E₁ᴴ) := by
      simp [P, Jsel, selector, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    change rTr (fromBlocks (Fᴴ*tau*F) 0 0 (Wᴴ*tau*W)*P*
      C149.TwoEigenvalueBonus.labelPinch ((gram c (Fᴴ*W))⁻¹)*P) =
      rTr (fromBlocks (Fᴴ*tau*F) 0 0 (Wᴴ*tau*W)*P*(gram c (Fᴴ*W))⁻¹*P)
    rw [hPblock]
    exact trace_double_labelPinch (Fᴴ*tau*F) (E₀*E₀ᴴ) (Wᴴ*tau*W) (E₁*E₁ᴴ) _
  change bonus tau c (F*E₀) (W*E₁) ≤
    rTr (T*P*C149.TwoEigenvalueBonus.bonusOperator c (Fᴴ*W)*P)
  simp only [C149.TwoEigenvalueBonus.bonusOperator, Matrix.mul_sub,
    Matrix.sub_mul, rTr_sub, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, rTr_smul]
  change bonus tau c (F*E₀) (W*E₁) ≤
    rTr (T*P*C149.TwoEigenvalueBonus.labelPinch ((gram c (Fᴴ*W))⁻¹)*P) -
      (1-c^2)*rTr (T*P*P)
  rw [Matrix.mul_assoc T P P, hPP, hpinch]
  unfold bonus
  rw [htrace]
  exact sub_le_sub_right hupper _

omit [DecidableEq k] [DecidableEq I₀] [DecidableEq J₀] in
/-- Missing weighted coordinate mass is exactly the missing physical tau mass. -/
theorem missing_mass_identity (tau : Matrix k k ℂ)
    (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (E₀ : Matrix I I₀ ℂ) (E₁ : Matrix J J₀ ℂ) :
    rTr (weight tau F W * (1-(selector E₀ E₁)*(selector E₀ E₁)ᴴ)) =
      mass tau F - mass tau (F*E₀) + mass tau W - mass tau (W*E₁) := by
  rw [Matrix.mul_sub, Matrix.mul_one, rTr_sub, weight_trace,
    ← selected_trace, ← selected_weight, weight_trace]
  ring

/-- Exact native Lemma 43.3 (43.7), retaining arbitrary finite complex frames
and arbitrary partial selections in both labels. Full-bonus commutation is
derived from actual weighted complementarity and the two-eigenvalue helper. -/
theorem lemma43_3_completion
    (tau : Matrix k k ℂ) (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (E₀ : Matrix I I₀ ℂ) (E₁ : Matrix J J₀ ℂ)
    (m M c : ℝ) (hm : 0 < m) (hmM : m < M) (hc : 0 ≤ c) (hc1 : c < 1)
    (hTau : tau.PosDef) (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hE₀ : E₀ᴴ * E₀ = 1) (hE₁ : E₁ᴴ * E₁ = 1)
    (hComp : C149.TwoEigenvalueGeometricWrapper.FullWeightedComplement tau F W)
    (hpoly : tau * tau = (M + m) • tau - (M * m) • (1 : Matrix k k ℂ))
    (hlo : m • (1 : Matrix k k ℂ) ≤ tau) (hhi : tau ≤ M • (1 : Matrix k k ℂ)) :
    -(C149.DRE43TraceScalar.chi (M/m) *
      ((1-c^2)/(1-c^2*((M-m)/(M+m))^2)-(1-c^2)) *
      (mass tau F - mass tau (F*E₀) + mass tau W - mass tau (W*E₁))) ≤
      bonus tau c F W - bonus tau c (F*E₀) (W*E₁) := by
  obtain ⟨hD,hDhi,hTD⟩ := C149.TwoEigenvalueBonus.bonus_of_actual_two_eigenvalue_complement
    tau F W m M c hm hmM hc hc1 hTau hF hW hComp hpoly
  obtain ⟨hTlo,hThi⟩ := C149.TwoEigenvalueBonus.weighted_label_bounds tau F W m M hF hW hlo hhi
  have hTherm : (weight tau F W).IsHermitian := by
    simp only [weight, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hTau.isHermitian.eq,
      Matrix.conjTranspose_zero, Matrix.mul_assoc]
  have h := C149.DRE43TraceCompression.lemma43_2_commuting_trace_compression
    (weight tau F W) (C149.TwoEigenvalueBonus.bonusOperator c (Fᴴ*W))
    ((selector E₀ E₁)*(selector E₀ E₁)ᴴ) m M
    ((1-c^2)/(1-c^2*((M-m)/(M+m))^2)-(1-c^2))
    hTherm hD.isHermitian hTD (projection_hermitian E₀ E₁)
    (projection_idempotent E₀ E₁ hE₀ hE₁) hm hTlo hThi hD.nonneg hDhi
  change -(C149.DRE43TraceScalar.chi (M/m) *
    ((1-c^2)/(1-c^2*((M-m)/(M+m))^2)-(1-c^2)) *
    rTr (weight tau F W * (1-(selector E₀ E₁)*(selector E₀ E₁)ᴴ))) ≤
      rTr _ - rTr _ at h
  rw [missing_mass_identity, ← bonus_trace] at h
  have hsel := selected_bonus_le tau hTau.posSemidef c hc hc1 F W E₀ E₁ hF hW hE₀ hE₁
  linarith

/-- Exact source multiplier objective. The scalar bonus is shared by both labels. -/
def objective (tau : Matrix k k ℂ) (c alpha beta lambda : ℝ)
    (F : Matrix k I ℂ) (W : Matrix k J ℂ) : ℝ :=
  beta*(1-c^2-lambda)*mass tau F + alpha*(1-c^2-lambda)*mass tau W +
    alpha*bonus tau c F W

omit [DecidableEq k] in
/-- The elementary join from (43.7) to (43.8). It holds for every real lambda;
the source subsequently restricts to 0≤lambda<a. -/
theorem multiplier_of_completion (tau : Matrix k k ℂ) (c alpha beta lambda delta : ℝ)
    (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (E₀ : Matrix I I₀ ℂ) (E₁ : Matrix J J₀ ℂ) (halpha : 0 ≤ alpha)
    (hcompletion :
      -delta * (mass tau F - mass tau (F * E₀) + mass tau W - mass tau (W * E₁)) ≤
        bonus tau c F W - bonus tau c (F * E₀) (W * E₁)) :
    (beta*(1-c^2-lambda)-alpha*delta)*(mass tau F-mass tau (F*E₀)) +
      alpha*(1-c^2-lambda-delta)*(mass tau W-mass tau (W*E₁)) ≤
      objective tau c alpha beta lambda F W -
        objective tau c alpha beta lambda (F*E₀) (W*E₁) := by
  have h := mul_le_mul_of_nonneg_left hcompletion halpha
  dsimp [objective]
  nlinarith


end C149.DRE43Completion

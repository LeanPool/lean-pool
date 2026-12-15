/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic

/-!
# DRE41 finite-time physical witnesses

Finite-time proof. Compiler attempts and receipts are retained in the
case checks directory. Source: DRE41 THEOREMS §2.4, equation (41.10), and comparison
regularization in the final paragraph of §2.4.

All matrices are complex. Frames have arbitrary finite dimensions, including
zero. They need only be tau-weighted compatible. Unused helper directions
remain in the explicit remainder projection. No matrix-log, output-limit,
compact-optimizer, exact-input-calibration, or DRE36 premise is imported.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder MatrixOrder


noncomputable section

namespace C149.DRE41.PhysicalWitness

variable {H J J₀ J₁ : Type*}
variable [Fintype H] [DecidableEq H]
variable [Fintype J] [DecidableEq J]
variable [Fintype J₀] [DecidableEq J₀]
variable [Fintype J₁] [DecidableEq J₁]

/-- Binary classical-label density, on the two copies of the helper space. -/
def blockState (A₀ A₁ : Matrix H H ℂ) : Matrix (H ⊕ H) (H ⊕ H) ℂ :=
  Matrix.fromBlocks A₀ 0 0 A₁

/-- Partial trace over the binary label. -/
def helperMarginal (S : Matrix (H ⊕ H) (H ⊕ H) ℂ) : Matrix H H ℂ :=
  fun i j => S (Sum.inl i) (Sum.inl j) + S (Sum.inr i) (Sum.inr j)

/-- Ordinary faithful density-matrix conclusions, with an exact helper marginal. -/
def FaithfulWithMarginal (S : Matrix (H ⊕ H) (H ⊕ H) ℂ)
    (τ : Matrix H H ℂ) : Prop :=
  S.PosDef ∧ S.trace = 1 ∧ helperMarginal S = τ

omit [DecidableEq H] [Fintype H] in
@[simp] theorem helperMarginal_blockState (A₀ A₁ : Matrix H H ℂ) :
    helperMarginal (blockState A₀ A₁) = A₀ + A₁ := by
  ext i j
  simp [helperMarginal, blockState, Matrix.fromBlocks]

omit [DecidableEq H] in
@[simp] theorem trace_blockState (A₀ A₁ : Matrix H H ℂ) :
    (blockState A₀ A₁).trace = A₀.trace + A₁.trace := by
  simp [blockState, Matrix.trace, Fintype.sum_sum_type]

omit [DecidableEq H] [Fintype H] in
private theorem blockState_posDef [Finite H] {A₀ A₁ : Matrix H H ℂ}
    (h₀ : A₀.PosDef) (h₁ : A₁.PosDef) : (blockState A₀ A₁).PosDef := by
  let _ := Fintype.ofFinite H
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (h₀.isHermitian.fromBlocks (by simp) h₁.isHermitian) ?_
  intro x hx
  have hquad : star x ⬝ᵥ (blockState A₀ A₁ *ᵥ x) =
      star (x ∘ Sum.inl) ⬝ᵥ (A₀ *ᵥ (x ∘ Sum.inl)) +
      star (x ∘ Sum.inr) ⬝ᵥ (A₁ *ᵥ (x ∘ Sum.inr)) := by
    simp [blockState, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hquad]
  by_cases hx₀ : x ∘ Sum.inl = 0
  · have hx₁ : x ∘ Sum.inr ≠ 0 := by
      intro hx₁
      apply hx
      funext i
      cases i with
      | inl i => exact congrFun hx₀ i
      | inr i => exact congrFun hx₁ i
    simpa [hx₀] using h₁.dotProduct_mulVec_pos hx₁
  · exact add_pos_of_pos_of_nonneg (h₀.dotProduct_mulVec_pos hx₀)
      (h₁.posSemidef.dotProduct_mulVec_nonneg _)

omit [DecidableEq H] in
private theorem blockState_faithful {A₀ A₁ τ : Matrix H H ℂ}
    (h₀ : A₀.PosDef) (h₁ : A₁.PosDef) (hsum : A₀ + A₁ = τ)
    (htrace : τ.trace = 1) : FaithfulWithMarginal (blockState A₀ A₁) τ := by
  classical
  refine ⟨blockState_posDef h₀ h₁, ?_, ?_⟩
  · rw [trace_blockState, ← Matrix.trace_add, hsum, htrace]
  · simpa only [helperMarginal_blockState] using hsum

/-- Positive diagonal helper in its fixed eigenbasis. -/
def helper (t : H → ℝ) : Matrix H H ℂ := Matrix.diagonal fun i => (t i : ℂ)

/-- The explicit positive square root, avoiding any square-root API premise. -/
def helperRoot (t : H → ℝ) : Matrix H H ℂ :=
  Matrix.diagonal fun i => (Real.sqrt (t i) : ℂ)

omit [Fintype H] in
private theorem helper_posDef {t : H → ℝ} (ht : ∀ i, 0 < t i) :
    (helper t).PosDef :=
  Matrix.PosDef.diagonal fun i => (Complex.zero_lt_real).2 (ht i)

omit [Fintype H] in
private theorem helperRoot_posDef {t : H → ℝ} (ht : ∀ i, 0 < t i) :
    (helperRoot t).PosDef :=
  Matrix.PosDef.diagonal fun i => (Complex.zero_lt_real).2 (Real.sqrt_pos.2 (ht i))

private theorem helperRoot_sq {t : H → ℝ} (ht : ∀ i, 0 ≤ t i) :
    helperRoot t * helperRoot t = helper t := by
  simp only [helperRoot, helper, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  change (Real.sqrt (t i) : ℂ) * (Real.sqrt (t i) : ℂ) = (t i : ℂ)
  exact_mod_cast (Real.mul_self_sqrt (ht i))

private theorem helper_trace {t : H → ℝ} (hsum : ∑ i, t i = 1) :
    (helper t).trace = 1 := by
  simpa [helper, Matrix.trace_diagonal] using congrArg Complex.ofReal hsum

omit [DecidableEq H] in
private theorem frame_injective {U : Matrix H J ℂ} (hU : Uᴴ * U = 1) :
    Function.Injective U.mulVec := by
  intro x y hxy
  have h := congrArg (fun z => Uᴴ *ᵥ z) hxy
  simpa only [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec] using h

/-- The whitened frame, not required to be an ordinary orthonormal frame. -/
def weightedFrame (t : H → ℝ) (U : Matrix H J ℂ) : Matrix H J ℂ :=
  helperRoot t * U

/-- Source Gamma, expressed as the ordinary Gram of the whitened frame. -/
def gram (W : Matrix H J ℂ) : Matrix J J ℂ := Wᴴ * W

/-- Source Q, written without inverse square roots of the Gram. -/
def projection (W : Matrix H J ℂ) : Matrix H H ℂ := W * (gram W)⁻¹ * Wᴴ

/-- Strictly positive low perturbation on its frame range. -/
def low (W : Matrix H J ℂ) (d : J → ℝ) : Matrix H H ℂ :=
  W * ((gram W)⁻¹ * (Matrix.diagonal fun j => (d j : ℂ)) * (gram W)⁻¹) * Wᴴ

/-- Its complementary positive perturbation inside the same range. -/
def high (W : Matrix H J ℂ) (d : J → ℝ) : Matrix H H ℂ :=
  W * ((gram W)⁻¹ * (gram W - Matrix.diagonal fun j => (d j : ℂ)) *
    (gram W)⁻¹) * Wᴴ

/-- All unused helper directions, including when neither frame is occupied. -/
def remainder (W₀ : Matrix H J₀ ℂ) (W₁ : Matrix H J₁ ℂ) : Matrix H H ℂ :=
  1 - (projection W₀ + projection W₁)

/-- Algebraically equal to Q₁ + Qᵣ/2 + D₀ - D₁ in (41.10). -/
def referenceEffect (W₀ : Matrix H J₀ ℂ) (W₁ : Matrix H J₁ ℂ)
    (d₀ : J₀ → ℝ) (d₁ : J₁ → ℝ) : Matrix H H ℂ :=
  low W₀ d₀ + high W₁ d₁ + (1 / 2 : ℝ) • remainder W₀ W₁

omit [DecidableEq J] [Fintype J] in
theorem weightedFrame_gram {t : H → ℝ} (ht : ∀ i, 0 ≤ t i)
    (U : Matrix H J ℂ) :
    gram (weightedFrame t U) = Uᴴ * helper t * U := by
  have hB : (helperRoot t).IsHermitian :=
    Matrix.isHermitian_diagonal_iff.2 fun i => by
      change star (Real.sqrt (t i) : ℂ) = (Real.sqrt (t i) : ℂ)
      simp
  calc
    gram (weightedFrame t U) = Uᴴ * (helperRoot t * helperRoot t) * U := by
      simp [gram, weightedFrame, Matrix.conjTranspose_mul, hB.eq, Matrix.mul_assoc]
    _ = Uᴴ * helper t * U := by rw [helperRoot_sq ht]

omit [Fintype J] in
private theorem weightedFrame_gram_posDef [Finite J] {t : H → ℝ} (ht : ∀ i, 0 < t i)
    {U : Matrix H J ℂ} (hU : Uᴴ * U = 1) :
    (gram (weightedFrame t U)).PosDef := by
  let _ := Fintype.ofFinite J
  have hB := helperRoot_posDef ht
  have hW : Function.Injective (weightedFrame t U).mulVec := by
    intro x y hxy
    apply frame_injective hU
    apply hB.mulVec_injective
    simpa only [weightedFrame, Matrix.mulVec_mulVec] using hxy
  exact Matrix.PosDef.conjTranspose_mul_self _ hW

omit [DecidableEq J₀] [DecidableEq J₁] [Fintype J₀] [Fintype J₁] in
private theorem weightedFrame_orthogonal {t : H → ℝ} (ht : ∀ i, 0 ≤ t i)
    {U₀ : Matrix H J₀ ℂ} {U₁ : Matrix H J₁ ℂ}
    (hcompat : U₀ᴴ * helper t * U₁ = 0) :
    (weightedFrame t U₀)ᴴ * weightedFrame t U₁ = 0 := by
  have hB : (helperRoot t).IsHermitian :=
    Matrix.isHermitian_diagonal_iff.2 fun i => by
      change star (Real.sqrt (t i) : ℂ) = (Real.sqrt (t i) : ℂ)
      simp
  calc
    (weightedFrame t U₀)ᴴ * weightedFrame t U₁ =
        U₀ᴴ * (helperRoot t * helperRoot t) * U₁ := by
      simp [weightedFrame, Matrix.conjTranspose_mul, hB.eq, Matrix.mul_assoc]
    _ = 0 := by rw [helperRoot_sq ht, hcompat]

omit [DecidableEq H] in
private theorem projection_isStarProjection {W : Matrix H J ℂ}
    (hG : (gram W).PosDef) : IsStarProjection (projection W) := by
  let : Invertible (gram W) :=
    Matrix.invertibleOfIsUnitDet (gram W) ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit)
  refine isStarProjection_iff'.2 ⟨?_, ?_⟩
  · calc
      projection W * projection W =
          W * ((gram W)⁻¹ * gram W * (gram W)⁻¹) * Wᴴ := by
        simp [projection, gram, Matrix.mul_assoc]
      _ = projection W := by
        simp [Matrix.inv_mul_of_invertible, projection]
  · change (projection W)ᴴ = projection W
    exact (Matrix.isHermitian_mul_mul_conjTranspose W hG.inv.isHermitian).eq

omit [DecidableEq H] in
private theorem projections_orthogonal {W₀ : Matrix H J₀ ℂ} {W₁ : Matrix H J₁ ℂ}
    (horth : W₀ᴴ * W₁ = 0) : projection W₀ * projection W₁ = 0 := by
  calc
    projection W₀ * projection W₁ =
        W₀ * (gram W₀)⁻¹ * (W₀ᴴ * W₁) * (gram W₁)⁻¹ * W₁ᴴ := by
      simp [projection, Matrix.mul_assoc]
    _ = 0 := by simp [horth]

omit [DecidableEq H] in
private theorem low_add_high {W : Matrix H J ℂ} (d : J → ℝ)
    (hG : (gram W).PosDef) : low W d + high W d = projection W := by
  let : Invertible (gram W) :=
    Matrix.invertibleOfIsUnitDet (gram W) ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit)
  have hmid :
      (gram W)⁻¹ * (Matrix.diagonal fun j => (d j : ℂ)) * (gram W)⁻¹ +
      (gram W)⁻¹ * (gram W - Matrix.diagonal fun j => (d j : ℂ)) * (gram W)⁻¹ =
      (gram W)⁻¹ := by
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    have hadd : (Matrix.diagonal fun j => (d j : ℂ)) +
        (gram W - Matrix.diagonal fun j => (d j : ℂ)) = gram W := by abel
    rw [hadd, Matrix.inv_mul_of_invertible, Matrix.one_mul]
  simpa only [low, high, projection, Matrix.add_mul, Matrix.mul_add] using
    congrArg (fun M => W * M * Wᴴ) hmid

/-- The constructed effect is exactly the native (41.10), not a replacement model. -/
theorem referenceEffect_nativeFormula
    (W₀ : Matrix H J₀ ℂ) (W₁ : Matrix H J₁ ℂ)
    (d₀ : J₀ → ℝ) (d₁ : J₁ → ℝ) (hG₁ : (gram W₁).PosDef) :
    referenceEffect W₀ W₁ d₀ d₁ =
      projection W₁ + (1 / 2 : ℝ) • remainder W₀ W₁ + low W₀ d₀ - low W₁ d₁ := by
  have hhigh : high W₁ d₁ = projection W₁ - low W₁ d₁ := by
    calc
      high W₁ d₁ = (low W₁ d₁ + high W₁ d₁) - low W₁ d₁ := by abel
      _ = projection W₁ - low W₁ d₁ := by rw [low_add_high d₁ hG₁]
  unfold referenceEffect
  rw [hhigh]
  abel

omit [DecidableEq H] in
private theorem low_coefficient_posDef {W : Matrix H J ℂ} {d : J → ℝ}
    (hG : (gram W).PosDef) (hd : ∀ j, 0 < d j) :
    ((gram W)⁻¹ * (Matrix.diagonal fun j => (d j : ℂ)) * (gram W)⁻¹).PosDef := by
  have hD : (Matrix.diagonal fun j => (d j : ℂ)).PosDef :=
    Matrix.PosDef.diagonal fun j => (Complex.zero_lt_real).2 (hd j)
  simpa only [hG.inv.isHermitian.eq] using
    hD.conjTranspose_mul_mul_same hG.inv.mulVec_injective

omit [DecidableEq H] in
private theorem high_coefficient_posDef {W : Matrix H J ℂ} {d : J → ℝ}
    (hG : (gram W).PosDef)
    (hd : (gram W - Matrix.diagonal fun j => (d j : ℂ)).PosDef) :
    ((gram W)⁻¹ * (gram W - Matrix.diagonal fun j => (d j : ℂ)) *
      (gram W)⁻¹).PosDef := by
  simpa only [hG.inv.isHermitian.eq] using
    hd.conjTranspose_mul_mul_same hG.inv.mulVec_injective

omit [DecidableEq H] [DecidableEq J₀] [DecidableEq J₁] in
/-- Positivity of a sum of rectangular congruences, with a joint trivial kernel. -/
private theorem posDef_three_congruences
    {A₀ : Matrix J₀ J₀ ℂ} {A₁ : Matrix J₁ J₁ ℂ} {Aᵣ : Matrix H H ℂ}
    (h₀ : A₀.PosDef) (h₁ : A₁.PosDef) (hᵣ : Aᵣ.PosDef)
    (M₀ : Matrix H J₀ ℂ) (M₁ : Matrix H J₁ ℂ) (Mᵣ : Matrix H H ℂ)
    (hker : ∀ x, M₀ᴴ *ᵥ x = 0 → M₁ᴴ *ᵥ x = 0 → Mᵣᴴ *ᵥ x = 0 → x = 0) :
    (M₀ * A₀ * M₀ᴴ + M₁ * A₁ * M₁ᴴ + Mᵣ * Aᵣ * Mᵣᴴ).PosDef := by
  have hs₀ := h₀.posSemidef.mul_mul_conjTranspose_same M₀
  have hs₁ := h₁.posSemidef.mul_mul_conjTranspose_same M₁
  have hsᵣ := hᵣ.posSemidef.mul_mul_conjTranspose_same Mᵣ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    ((hs₀.isHermitian.add hs₁.isHermitian).add hsᵣ.isHermitian) ?_
  intro x hx
  have hq₀ : star x ⬝ᵥ ((M₀ * A₀ * M₀ᴴ) *ᵥ x) =
      star (M₀ᴴ *ᵥ x) ⬝ᵥ (A₀ *ᵥ (M₀ᴴ *ᵥ x)) := by
    simp only [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  have hq₁ : star x ⬝ᵥ ((M₁ * A₁ * M₁ᴴ) *ᵥ x) =
      star (M₁ᴴ *ᵥ x) ⬝ᵥ (A₁ *ᵥ (M₁ᴴ *ᵥ x)) := by
    simp only [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  have hqᵣ : star x ⬝ᵥ ((Mᵣ * Aᵣ * Mᵣᴴ) *ᵥ x) =
      star (Mᵣᴴ *ᵥ x) ⬝ᵥ (Aᵣ *ᵥ (Mᵣᴴ *ᵥ x)) := by
    simp only [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  simp only [Matrix.add_mulVec, dotProduct_add, hq₀, hq₁, hqᵣ]
  by_cases hx₀ : M₀ᴴ *ᵥ x = 0
  · by_cases hx₁ : M₁ᴴ *ᵥ x = 0
    · have hxᵣ : Mᵣᴴ *ᵥ x ≠ 0 := fun h => hx (hker x hx₀ hx₁ h)
      simpa [hx₀, hx₁] using hᵣ.dotProduct_mulVec_pos hxᵣ
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos (h₀.posSemidef.dotProduct_mulVec_nonneg _)
          (h₁.dotProduct_mulVec_pos hx₁))
        (hᵣ.posSemidef.dotProduct_mulVec_nonneg _)
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (h₀.dotProduct_mulVec_pos hx₀)
        (h₁.posSemidef.dotProduct_mulVec_nonneg _))
      (hᵣ.posSemidef.dotProduct_mulVec_nonneg _)

/-- Strict effect positivity with arbitrary unused directions and empty frames. -/
private theorem referenceEffect_posDef
    {W₀ : Matrix H J₀ ℂ} {W₁ : Matrix H J₁ ℂ}
    {d₀ : J₀ → ℝ} {d₁ : J₁ → ℝ}
    (hG₀ : (gram W₀).PosDef) (hG₁ : (gram W₁).PosDef)
    (horth : W₀ᴴ * W₁ = 0)
    (hd₀ : ∀ j, 0 < d₀ j) (hd₁ : ∀ j, 0 < d₁ j)
    (hgap₀ : (gram W₀ - Matrix.diagonal fun j => (d₀ j : ℂ)).PosDef)
    (hgap₁ : (gram W₁ - Matrix.diagonal fun j => (d₁ j : ℂ)).PosDef) :
    (referenceEffect W₀ W₁ d₀ d₁).PosDef ∧
      (1 - referenceEffect W₀ W₁ d₀ d₁).PosDef := by
  have hQ₀ := projection_isStarProjection hG₀
  have hQ₁ := projection_isStarProjection hG₁
  have hQᵣ : IsStarProjection (remainder W₀ W₁) :=
    (hQ₀.add hQ₁ (projections_orthogonal horth)).one_sub
  have hRstar : (remainder W₀ W₁)ᴴ = remainder W₀ W₁ := hQᵣ.isSelfAdjoint.star_eq
  have hRid : remainder W₀ W₁ * remainder W₀ W₁ = remainder W₀ W₁ :=
    hQᵣ.isIdempotentElem
  have hRfactor : remainder W₀ W₁ * ((1 / 2 : ℝ) • (1 : Matrix H H ℂ)) *
      (remainder W₀ W₁)ᴴ = (1 / 2 : ℝ) • remainder W₀ W₁ := by
    simp [hRstar, hRid]
  have hker : ∀ x, W₀ᴴ *ᵥ x = 0 → W₁ᴴ *ᵥ x = 0 →
      (remainder W₀ W₁)ᴴ *ᵥ x = 0 → x = 0 := by
    intro x hx₀ hx₁ hxᵣ
    have hpx₀ : projection W₀ *ᵥ x = 0 := by
      simp only [projection, ← Matrix.mulVec_mulVec, hx₀, Matrix.mulVec_zero]
    have hpx₁ : projection W₁ *ᵥ x = 0 := by
      simp only [projection, ← Matrix.mulVec_mulVec, hx₁, Matrix.mulVec_zero]
    rw [hRstar] at hxᵣ
    have hsum : projection W₀ + projection W₁ + remainder W₀ W₁ = 1 := by
      unfold remainder
      abel
    have h := congrArg (fun M : Matrix H H ℂ => M *ᵥ x) hsum
    simpa only [Matrix.add_mulVec, hpx₀, hpx₁, hxᵣ, add_zero,
      Matrix.one_mulVec] using h.symm
  have hhalf : ((1 / 2 : ℝ) • (1 : Matrix H H ℂ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have hE := posDef_three_congruences
    (low_coefficient_posDef hG₀ hd₀) (high_coefficient_posDef hG₁ hgap₁)
    hhalf W₀ W₁ (remainder W₀ W₁) hker
  have hEc := posDef_three_congruences
    (high_coefficient_posDef hG₀ hgap₀) (low_coefficient_posDef hG₁ hd₁)
    hhalf W₀ W₁ (remainder W₀ W₁) hker
  constructor
  · simpa only [referenceEffect, low, high, hRfactor] using hE
  · have hcomplement : 1 - referenceEffect W₀ W₁ d₀ d₁ =
        high W₀ d₀ + low W₁ d₁ + (1 / 2 : ℝ) • remainder W₀ W₁ := by
      have h₀ := low_add_high d₀ hG₀
      have h₁ := low_add_high d₁ hG₁
      unfold referenceEffect remainder
      rw [← h₀, ← h₁]
      module
    rw [hcomplement]
    simpa only [low, high, hRfactor] using hEc

omit [Fintype J] in
private theorem gram_gap [Finite J] {t : H → ℝ} {m : ℝ}
    (ht : ∀ i, m ≤ t i) {U : Matrix H J ℂ} (hU : Uᴴ * U = 1)
    {d : J → ℝ} (hd : ∀ j, d j < m) (htnonneg : ∀ i, 0 ≤ t i) :
    (gram (weightedFrame t U) - Matrix.diagonal fun j => (d j : ℂ)).PosDef := by
  let _ := Fintype.ofFinite J
  have hfloor : (helper t - m • (1 : Matrix H H ℂ)).PosSemidef := by
    have hdiag : (Matrix.diagonal fun i => ((t i - m : ℝ) : ℂ)).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i => (Complex.zero_le_real).2 (sub_nonneg.2 (ht i))
    convert hdiag using 1
    ext i j
    by_cases hij : i = j <;> simp [helper, Matrix.diagonal, hij]
  have hcompressed := hfloor.conjTranspose_mul_mul_same U
  have hdiaggap : (Matrix.diagonal fun j => ((m - d j : ℝ) : ℂ)).PosDef :=
    Matrix.PosDef.diagonal fun j => (Complex.zero_lt_real).2 (sub_pos.2 (hd j))
  have hscalar : Uᴴ * (m • (1 : Matrix H H ℂ)) * U =
      m • (1 : Matrix J J ℂ) := by
    simp [Matrix.mul_smul, Matrix.smul_mul, hU]
  have heq : gram (weightedFrame t U) - Matrix.diagonal (fun j => (d j : ℂ)) =
      Uᴴ * (helper t - m • (1 : Matrix H H ℂ)) * U +
        Matrix.diagonal (fun j => ((m - d j : ℝ) : ℂ)) := by
    rw [weightedFrame_gram htnonneg, Matrix.mul_sub, Matrix.sub_mul, hscalar]
    have hdsub : Matrix.diagonal (fun j => ((m - d j : ℝ) : ℂ)) =
        m • (1 : Matrix J J ℂ) - Matrix.diagonal (fun j => (d j : ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    rw [hdsub]
    abel
  rw [heq]
  exact Matrix.PosDef.posSemidef_add hcompressed hdiaggap

/-- Physical source blocks, with exactly the prescribed helper sum. -/
def referenceBlock₀ (t : H → ℝ) (U₀ : Matrix H J₀ ℂ) (U₁ : Matrix H J₁ ℂ)
    (d₀ : J₀ → ℝ) (d₁ : J₁ → ℝ) : Matrix H H ℂ :=
  helperRoot t * referenceEffect (weightedFrame t U₀) (weightedFrame t U₁) d₀ d₁ * helperRoot t

/-- Physical source block from the complement of the reference effect. -/
def referenceBlock₁ (t : H → ℝ) (U₀ : Matrix H J₀ ℂ) (U₁ : Matrix H J₁ ℂ)
    (d₀ : J₀ → ℝ) (d₁ : J₁ → ℝ) : Matrix H H ℂ :=
  helperRoot t * (1 - referenceEffect (weightedFrame t U₀) (weightedFrame t U₁) d₀ d₁) *
    helperRoot t

/-- Generic diagonal-helper form. It discharges the inverse-Gram and gap premises. -/
theorem diagonalHelper_physicalWitness {t : H → ℝ} {m : ℝ}
    (hm : 0 < m) (ht : ∀ i, m ≤ t i) (htrace : ∑ i, t i = 1)
    {U₀ : Matrix H J₀ ℂ} {U₁ : Matrix H J₁ ℂ}
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (hcompat : U₀ᴴ * helper t * U₁ = 0)
    {d₀ : J₀ → ℝ} {d₁ : J₁ → ℝ}
    (hd₀ : ∀ j, 0 < d₀ j ∧ d₀ j < m)
    (hd₁ : ∀ j, 0 < d₁ j ∧ d₁ j < m) :
    (referenceEffect (weightedFrame t U₀) (weightedFrame t U₁) d₀ d₁).PosDef ∧
    (1 - referenceEffect (weightedFrame t U₀) (weightedFrame t U₁) d₀ d₁).PosDef ∧
    (referenceBlock₀ t U₀ U₁ d₀ d₁).PosDef ∧
    (referenceBlock₁ t U₀ U₁ d₀ d₁).PosDef ∧
    referenceBlock₀ t U₀ U₁ d₀ d₁ + referenceBlock₁ t U₀ U₁ d₀ d₁ = helper t ∧
    FaithfulWithMarginal
      (blockState (referenceBlock₀ t U₀ U₁ d₀ d₁) (referenceBlock₁ t U₀ U₁ d₀ d₁))
      (helper t) := by
  have htpos : ∀ i, 0 < t i := fun i => lt_of_lt_of_le hm (ht i)
  have htnonneg : ∀ i, 0 ≤ t i := fun i => (htpos i).le
  have hG₀ := weightedFrame_gram_posDef htpos hU₀
  have hG₁ := weightedFrame_gram_posDef htpos hU₁
  have horth := weightedFrame_orthogonal htnonneg hcompat
  have hE := referenceEffect_posDef hG₀ hG₁ horth
    (fun j => (hd₀ j).1) (fun j => (hd₁ j).1)
    (gram_gap ht hU₀ (fun j => (hd₀ j).2) htnonneg)
    (gram_gap ht hU₁ (fun j => (hd₁ j).2) htnonneg)
  have hB := helperRoot_posDef htpos
  have hA₀ : (referenceBlock₀ t U₀ U₁ d₀ d₁).PosDef := by
    simpa only [referenceBlock₀, hB.isHermitian.eq] using
      hE.1.conjTranspose_mul_mul_same hB.mulVec_injective
  have hA₁ : (referenceBlock₁ t U₀ U₁ d₀ d₁).PosDef := by
    simpa only [referenceBlock₁, hB.isHermitian.eq] using
      hE.2.conjTranspose_mul_mul_same hB.mulVec_injective
  have hsum : referenceBlock₀ t U₀ U₁ d₀ d₁ + referenceBlock₁ t U₀ U₁ d₀ d₁ =
      helper t := by
    unfold referenceBlock₀ referenceBlock₁
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    simpa using helperRoot_sq htnonneg
  exact ⟨hE.1, hE.2, hA₀, hA₁, hsum,
    blockState_faithful hA₀ hA₁ hsum (helper_trace htrace)⟩

/-- The fixed repeated two-eigenvalue helper from DRE39–41. -/
def twoEigenvalueWeights (N : ℕ) (p q : ℝ) (i : Fin 2 × Fin N) : ℝ :=
  if i.1 = 0 then p / (N : ℝ) else q / (N : ℝ)

private theorem twoEigenvalueWeights_sum {N : ℕ} (hN : 0 < N) {p q : ℝ}
    (hpq : p + q = 1) : ∑ i, twoEigenvalueWeights N p q i = 1 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  calc
    (∑ i, twoEigenvalueWeights N p q i) =
        (N : ℝ) * (p / (N : ℝ)) + (N : ℝ) * (q / (N : ℝ)) := by
      simp [twoEigenvalueWeights, Fintype.sum_prod_type, Fin.sum_univ_two, nsmul_eq_mul]
    _ = p + q := by field_simp [hN']
    _ = 1 := hpq

/-- Native finite-time physical witness at fixed tau_N.
The perturbations may later be arbitrary separated positive exponentials.
No total-rank occupancy, ordinary cross-orthogonality, commutation or output
asymptotic is assumed. -/
theorem physicalWitness_of_compatibleFrames {N : ℕ} (hN : 0 < N)
    {p q : ℝ} (hq : 0 < q) (hqp : q < p) (hpq : p + q = 1)
    {U₀ : Matrix (Fin 2 × Fin N) J₀ ℂ} {U₁ : Matrix (Fin 2 × Fin N) J₁ ℂ}
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (hcompat : U₀ᴴ * helper (twoEigenvalueWeights N p q) * U₁ = 0)
    {d₀ : J₀ → ℝ} {d₁ : J₁ → ℝ}
    (hd₀ : ∀ j, 0 < d₀ j ∧ d₀ j < (q / (N : ℝ)) / 2)
    (hd₁ : ∀ j, 0 < d₁ j ∧ d₁ j < (q / (N : ℝ)) / 2) :
    let t := twoEigenvalueWeights N p q
    (referenceEffect (weightedFrame t U₀) (weightedFrame t U₁) d₀ d₁).PosDef ∧
    (1 - referenceEffect (weightedFrame t U₀) (weightedFrame t U₁) d₀ d₁).PosDef ∧
    (referenceBlock₀ t U₀ U₁ d₀ d₁).PosDef ∧
    (referenceBlock₁ t U₀ U₁ d₀ d₁).PosDef ∧
    referenceBlock₀ t U₀ U₁ d₀ d₁ + referenceBlock₁ t U₀ U₁ d₀ d₁ = helper t ∧
    FaithfulWithMarginal
      (blockState (referenceBlock₀ t U₀ U₁ d₀ d₁) (referenceBlock₁ t U₀ U₁ d₀ d₁))
      (helper t) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : 0 < q / (N : ℝ) := div_pos hq hN'
  refine diagonalHelper_physicalWitness hm ?_ (twoEigenvalueWeights_sum hN hpq)
    hU₀ hU₁ hcompat ?_ ?_
  · intro i
    unfold twoEigenvalueWeights
    split_ifs
    · exact div_le_div_of_nonneg_right hqp.le hN'.le
    · exact le_rfl
  · intro j
    exact ⟨(hd₀ j).1, by linarith [(hd₀ j).2]⟩
  · intro j
    exact ⟨(hd₁ j).1, by linarith [(hd₁ j).2]⟩

/-- Source faithful comparison regularization, stated directly on physical blocks. -/
def regularizedBlock (τ C : Matrix H H ℂ) (η : ℝ) : Matrix H H ℂ :=
  (1 - η) • C + (η / 2) • τ

omit [DecidableEq H] in
/-- Faithful regularization preserves the exact marginal and total trace. -/
theorem faithfulComparisonRegularization {τ C₀ : Matrix H H ℂ}
    (hτ : τ.PosDef) (htrace : τ.trace = 1)
    (hC₀ : 0 ≤ C₀) (hC₀τ : C₀ ≤ τ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    (regularizedBlock τ C₀ η).PosDef ∧
    (regularizedBlock τ (τ - C₀) η).PosDef ∧
    regularizedBlock τ C₀ η + regularizedBlock τ (τ - C₀) η = τ ∧
    FaithfulWithMarginal
      (blockState (regularizedBlock τ C₀ η) (regularizedBlock τ (τ - C₀) η)) τ := by
  classical
  have hC₁ : (τ - C₀).PosSemidef := hC₀τ
  have hpositive (C : Matrix H H ℂ) (hC : C.PosSemidef) :
      (regularizedBlock τ C η).PosDef := by
    exact Matrix.PosDef.posSemidef_add (hC.smul (sub_nonneg.2 hη₁.le))
      (hτ.smul (div_pos hη₀ (by norm_num)))
  have h₀ := hpositive C₀ hC₀.posSemidef
  have h₁ := hpositive (τ - C₀) hC₁
  have hsum : regularizedBlock τ C₀ η + regularizedBlock τ (τ - C₀) η = τ := by
    unfold regularizedBlock
    module
  exact ⟨h₀, h₁, hsum, blockState_faithful h₀ h₁ hsum htrace⟩


end C149.DRE41.PhysicalWitness

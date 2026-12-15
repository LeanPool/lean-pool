/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.DRE43InverseCompression
public import LeanPool.C149.C149.DualGram

/-! Block compression and inverse bounds for the dual Gram of orthonormal frames. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.DRE43GramCompression

variable {k I J I₀ J₀ : Type*}
  [Fintype k] [Fintype I] [Fintype J] [Fintype I₀] [Fintype J₀]
  [DecidableEq k] [DecidableEq I] [DecidableEq J]
  [DecidableEq I₀] [DecidableEq J₀]

/-- The actual block-diagonal selector, with either selected label allowed
empty. It acts on the two labels independently. -/
def selector (E₀ : Matrix I I₀ ℂ) (E₁ : Matrix J J₀ ℂ) :
    Matrix (I ⊕ J) (I₀ ⊕ J₀) ℂ := fromBlocks E₀ 0 0 E₁

/-- The source's dual Gram, using exactly the accepted core and normalization. -/
def gram (c : ℝ) (S : Matrix I J ℂ) : Matrix (I ⊕ J) (I ⊕ J) ℂ :=
  (1-c^2)⁻¹ • C149.DualGram.core c S

omit [Fintype I₀] [Fintype J₀] [DecidableEq I] [DecidableEq J] in
/-- Orthogonal selectors give a joint isometry without nonempty premises. -/
theorem selector_isometry (E₀ : Matrix I I₀ ℂ) (E₁ : Matrix J J₀ ℂ)
    (hE₀ : E₀ᴴ * E₀ = 1) (hE₁ : E₁ᴴ * E₁ = 1) :
    (selector E₀ E₁)ᴴ * selector E₀ E₁ = 1 := by
  simp [selector, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    hE₀, hE₁, Matrix.fromBlocks_one]

omit [Fintype I₀] [Fintype J₀] in
/-- Selecting the two overlap frames is exactly block compression of the
unscaled native core. Only orthonormality of the selectors is used. -/
theorem core_compression (c : ℝ) (S : Matrix I J ℂ)
    (E₀ : Matrix I I₀ ℂ) (E₁ : Matrix J J₀ ℂ)
    (hE₀ : E₀ᴴ * E₀ = 1) (hE₁ : E₁ᴴ * E₁ = 1) :
    C149.DualGram.core c (E₀ᴴ * S * E₁) =
      (selector E₀ E₁)ᴴ * C149.DualGram.core c S * selector E₀ E₁ := by
  simp [C149.DualGram.core, selector, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.mul_assoc, Matrix.smul_mul,
    Matrix.mul_smul, hE₀, hE₁]

omit [Fintype I₀] [Fintype J₀] in
/-- The actual partial dual Gram is the compression of the full dual Gram.
The identity is algebraic for every real c; positivity is a separate premise
when applying the inverse-compression theorem. -/
theorem gram_compression (c : ℝ) (S : Matrix I J ℂ)
    (E₀ : Matrix I I₀ ℂ) (E₁ : Matrix J J₀ ℂ)
    (hE₀ : E₀ᴴ * E₀ = 1) (hE₁ : E₁ᴴ * E₁ = 1) :
    gram c (E₀ᴴ * S * E₁) =
      (selector E₀ E₁)ᴴ * gram c S * selector E₀ E₁ := by
  simp only [gram, Matrix.mul_smul, Matrix.smul_mul]
  rw [core_compression c S E₀ E₁ hE₀ hE₁]

omit [Fintype I₀] [Fintype J₀] [DecidableEq k] [DecidableEq I] [DecidableEq J]
  [DecidableEq I₀] [DecidableEq J₀] in
/-- The overlap of the actual partial frames is the selected full overlap. -/
theorem selected_overlap (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (E₀ : Matrix I I₀ ℂ) (E₁ : Matrix J J₀ ℂ) :
    (F * E₀)ᴴ * (W * E₁) = E₀ᴴ * (Fᴴ * W) * E₁ := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

omit [Fintype I₀] [Fintype J₀] [DecidableEq k] in
/-- Q(U,Z)=Jselᴴ Q(F,W) Jsel for the actual partial frames U=F E₀,
Z=W E₁. This is the native Gram join, before the separate physical mass trace. -/
theorem actual_frame_gram_compression (c : ℝ)
    (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (E₀ : Matrix I I₀ ℂ) (E₁ : Matrix J J₀ ℂ)
    (hE₀ : E₀ᴴ * E₀ = 1) (hE₁ : E₁ᴴ * E₁ = 1) :
    gram c ((F * E₀)ᴴ * (W * E₁)) =
      (selector E₀ E₁)ᴴ * gram c (Fᴴ * W) * selector E₀ E₁ := by
  rw [selected_overlap]
  exact gram_compression c (Fᴴ * W) E₀ E₁ hE₀ hE₁

omit [Fintype I] [Fintype J] [DecidableEq k] in
/-- The native dual Gram is positive definite for arbitrary orthonormal
complex frames, including empty labels. The accepted physical dual-column
identity supplies the exact normalization, and positivity follows by
congruence of the inverse physical output Gram. -/
theorem actual_frame_gram_posDef [Finite I] [Finite J] (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1) :
    (gram c (Fᴴ * W)).PosDef := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let := Classical.decEq k
  let Z := C149.PhysicalHS.cqVectors (k := k) c
  let H := C149.DualGram.helperColumns F W
  have hZ : IsUnit Z := C149.PhysicalHS.cqVectors_isUnit hc hc1
  have hp : (Zᴴ * Z).PosDef := Matrix.PosDef.conjTranspose_mul_self Z
    (Matrix.mulVec_injective_iff_isUnit.mpr hZ)
  have hH : Hᴴ * H = 1 := by
    simpa only [H, C149.DualGram.helperColumns, selector] using
      selector_isometry F W hF hW
  have hh := hp.inv.conjTranspose_mul_mul_same
    (C149.DRE43InverseCompression.isometry_mulVec_injective H hH)
  have heq := C149.DualGram.cq_dualColumns_gram c hc hc1 F W hF hW
  rw [C149.DualGram.dualColumns_gram] at heq
  change (Hᴴ * (Zᴴ * Z)⁻¹ * H).PosDef at hh
  change Hᴴ * (Zᴴ * Z)⁻¹ * H = gram c (Fᴴ * W) at heq
  exact heq ▸ hh

/-- Generic inverse compression applied to the native dual Gram. Positivity
of the full Gram is explicit here and must be discharged by the physical
frame wrapper; no selector/Gram commutation premise is introduced. -/
theorem selected_gram_inverse_le (c : ℝ) (S : Matrix I J ℂ)
    (E₀ : Matrix I I₀ ℂ) (E₁ : Matrix J J₀ ℂ)
    (hE₀ : E₀ᴴ * E₀ = 1) (hE₁ : E₁ᴴ * E₁ = 1)
    (hQ : (gram c S).PosDef) :
    (gram c (E₀ᴴ * S * E₁))⁻¹ ≤
      (selector E₀ E₁)ᴴ * (gram c S)⁻¹ * selector E₀ E₁ := by
  rw [gram_compression c S E₀ E₁ hE₀ hE₁]
  exact C149.DRE43InverseCompression.inverse_compression (gram c S)
    (selector E₀ E₁) hQ (selector_isometry E₀ E₁ hE₀ hE₁)

omit [DecidableEq k] in
/-- The inverse-compression inequality for actual full and selected
orthonormal frames, with full Gram positivity discharged and no weighted
orthogonality or commutation assumption. -/
theorem actual_frame_inverse_compression (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (E₀ : Matrix I I₀ ℂ) (E₁ : Matrix J J₀ ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hE₀ : E₀ᴴ * E₀ = 1) (hE₁ : E₁ᴴ * E₁ = 1) :
    (gram c ((F * E₀)ᴴ * (W * E₁)))⁻¹ ≤
      (selector E₀ E₁)ᴴ * (gram c (Fᴴ * W))⁻¹ * selector E₀ E₁ := by
  rw [selected_overlap]
  exact selected_gram_inverse_le c (Fᴴ * W) E₀ E₁ hE₀ hE₁
    (actual_frame_gram_posDef c hc hc1 F W hF hW)


end C149.DRE43GramCompression

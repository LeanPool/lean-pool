/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.HelperFilterComparison

/-!
# Fixed-helper whitening

Inverse square-root whitening normalizes a faithful helper and recovers the original
blocks by congruence. The resulting bounds transfer a tracial entropy comparison to
fixed-helper endpoints.
-/

@[expose] public section

noncomputable section
open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker Interval Matrix.Norms.L2Operator
namespace C149.PhysicalHS
open C003B C003B.ArithmeticResolvent C003B.UmegakiHessian
variable {k : Type*} [Fintype k] [DecidableEq k]

omit [Fintype k] [DecidableEq k] in
lemma reference_posSemidef [Finite k] {A B : Matrix k k ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (reference A B).PosSemidef := by
  classical
  let := Fintype.ofFinite k
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨reference_isHermitian A B hA.isHermitian hB.isHermitian, ?_⟩
  intro x
  have hs : star x = Sum.elim (star (x ∘ Sum.inl)) (star (x ∘ Sum.inr)) := by
    funext i
    cases i <;> rfl
  rw [reference, Matrix.fromBlocks_mulVec, hs]
  simp only [zero_mulVec, add_zero, zero_add, sumElim_dotProduct_sumElim]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hB.dotProduct_mulVec_nonneg _)

omit [Fintype k] [DecidableEq k] in
lemma reference_order [Finite k] {A B C D : Matrix k k ℂ} (hAC : A ≤ C) (hBD : B ≤ D) :
    reference A B ≤ reference C D := by
  classical
  apply Matrix.le_iff.mpr
  rw [← reference_sub]
  exact reference_posSemidef (Matrix.le_iff.mp hAC) (Matrix.le_iff.mp hBD)

omit [DecidableEq k] in
lemma helperFilter_gram (S : Matrix k k ℂ) :
    (helperFilter S)ᴴ * helperFilter S = reference (Sᴴ * S) (Sᴴ * S) := by
  classical
  simp [helperFilter, reference, fromBlocks_conjTranspose, fromBlocks_multiply]

lemma helperFilter_gram_bounds {S : Matrix k k ℂ} {m M : ℝ}
    (hlo : m • (1 : Matrix k k ℂ) ≤ Sᴴ * S)
    (hhi : Sᴴ * S ≤ M • (1 : Matrix k k ℂ)) :
    m • (1 : Matrix (Q k) (Q k) ℂ) ≤ (helperFilter S)ᴴ * helperFilter S ∧
    (helperFilter S)ᴴ * helperFilter S ≤ M • (1 : Matrix (Q k) (Q k) ℂ) := by
  have he (r : ℝ) : reference (r • (1 : Matrix k k ℂ)) (r • 1) =
      r • (1 : Matrix (Q k) (Q k) ℂ) := by
    ext i j
    cases i <;> cases j <;> simp [reference, Matrix.one_apply]
  rw [helperFilter_gram]
  constructor
  · simpa only [he] using reference_order hlo hlo
  · simpa only [he] using reference_order hhi hhi

/-- The positive square root used to recover the original helper by congruence. -/
def fixedHelperRoot (τ : Matrix k k ℂ) : Matrix k k ℂ := CFC.sqrt τ

lemma fixedHelperRoot_posDef {τ : Matrix k k ℂ} (hτ : τ.PosDef) :
    (fixedHelperRoot τ).PosDef := by
  have hs := (CFC.sqrt_nonneg τ).posSemidef
  apply hs.posDef_iff_isUnit.mpr
  exact (CFC.isUnit_sqrt_iff τ hτ.posSemidef.nonneg).mpr hτ.isUnit

lemma fixedHelperRoot_gram {τ : Matrix k k ℂ} (hτ : τ.PosDef) :
    (fixedHelperRoot τ)ᴴ*fixedHelperRoot τ = τ := by
  rw [(fixedHelperRoot_posDef hτ).isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self τ hτ.posSemidef.nonneg

/-- Genuine fixed-helper inverse square-root whitening. -/
def whitenHelper (τ A : Matrix k k ℂ) : Matrix k k ℂ :=
  (fixedHelperRoot τ)⁻¹*A*((fixedHelperRoot τ)⁻¹)ᴴ

lemma whitenHelper_posDef {τ A : Matrix k k ℂ} (hτ : τ.PosDef) (hA : A.PosDef) :
    (whitenHelper τ A).PosDef :=
  (fixedHelperRoot_posDef hτ).inv.isUnit.posDef_star_right_conjugate_iff.mpr hA

lemma whitenHelper_sum {τ A B : Matrix k k ℂ} (hτ : τ.PosDef) (hsum : A + B = τ) :
    whitenHelper τ A + whitenHelper τ B = 1 := by
  rw [whitenHelper, whitenHelper, ← add_mul, ← mul_add, hsum]
  exact OverlapLoss.whitener_normalizes hτ

lemma whitenHelper_recover {τ : Matrix k k ℂ} (hτ : τ.PosDef) (A : Matrix k k ℂ) :
    fixedHelperRoot τ * whitenHelper τ A * (fixedHelperRoot τ)ᴴ = A := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (fixedHelperRoot_posDef hτ).isUnit
  have hleft : fixedHelperRoot τ * (fixedHelperRoot τ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hu
  have hright : ((fixedHelperRoot τ)⁻¹)ᴴ*(fixedHelperRoot τ)ᴴ = 1 := by
    rw [← conjTranspose_mul, hleft, conjTranspose_one]
  calc
    _ = (fixedHelperRoot τ*(fixedHelperRoot τ)⁻¹)*A*
      (((fixedHelperRoot τ)⁻¹)ᴴ*(fixedHelperRoot τ)ᴴ) := by
      simp only [whitenHelper, mul_assoc]
    _ = A := by rw [hleft,hright,one_mul,mul_one]

/-- The actual nonuniform fixed-helper coefficient bound obtained from a
faithful tracial pinched coefficient. The remaining scalar-to-tracial theorem
can be supplied independently; whitening is proved rather than assumed. -/
theorem fixedHelper_coefficient_of_tracial {τ A₀ B₀ A₁ B₁ : Matrix k k ℂ}
    (hτ : τ.PosDef) (hA₀ : A₀.PosDef) (hB₀ : B₀.PosDef)
    (hA₁ : A₁.PosDef) (hB₁ : B₁.PosDef)
    (hsum₀ : A₀ + B₀ = τ) (hsum₁ : A₁ + B₁ = τ)
    {m M η v : ℝ} (hm : 0 < m) (hM : 0 < M) (hη : 0 ≤ η)
    (hv : 0 ≤ v) (hv1 : v < 1)
    (hlo : m • (1 : Matrix k k ℂ) ≤ τ) (hhi : τ ≤ M • (1 : Matrix k k ℂ))
    (htracial : ∀ E F : Matrix k k ℂ, E.PosDef → (1-E).PosDef →
      F.PosDef → (1-F).PosDef →
      QuantumEntropy.quantumRelEntropy
        (cqVectors v*reference F (1-F)*(cqVectors v)ᴴ)
        (cqVectors v*reference E (1-E)*(cqVectors v)ᴴ) ≤
      η * QuantumEntropy.quantumRelEntropy (reference F (1-F)) (reference E (1-E))) :
    QuantumEntropy.quantumRelEntropy
      (cqVectors v*reference A₁ B₁*(cqVectors v)ᴴ)
      (cqVectors v*reference A₀ B₀*(cqVectors v)ᴴ) ≤
      (M/m*η) * QuantumEntropy.quantumRelEntropy (reference A₁ B₁) (reference A₀ B₀) := by
  have hw₀ := whitenHelper_sum hτ hsum₀
  have hw₁ := whitenHelper_sum hτ hsum₁
  have hb₀ : whitenHelper τ B₀ = 1-whitenHelper τ A₀ :=
    eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using hw₀)
  have hb₁ : whitenHelper τ B₁ = 1-whitenHelper τ A₁ :=
    eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using hw₁)
  have hbase := htracial (whitenHelper τ A₀) (whitenHelper τ A₁)
    (whitenHelper_posDef hτ hA₀) (hb₀ ▸ whitenHelper_posDef hτ hB₀)
    (whitenHelper_posDef hτ hA₁) (hb₁ ▸ whitenHelper_posDef hτ hB₁)
  rw [← hb₀, ← hb₁] at hbase
  have hg := helperFilter_gram_bounds
    ((fixedHelperRoot_gram hτ).symm ▸ hlo) ((fixedHelperRoot_gram hτ).symm ▸ hhi)
  have h := helperFilter_coefficient_transfer
    (whitenHelper_posDef hτ hA₀) (whitenHelper_posDef hτ hB₀)
    (whitenHelper_posDef hτ hA₁) (whitenHelper_posDef hτ hB₁)
    (fixedHelperRoot_posDef hτ).isUnit (hw₁.trans hw₀.symm)
    hm hM hη hv hv1 hg.1 hg.2 hbase
  simpa only [whitenHelper_recover hτ] using h

/-- Fixed faithful helper strictness, once a tracial coefficient η(v) satisfies
(M/m)η(v)<1. The overlap comparison supplies the positive gap at every c≤v. -/
theorem fixedHelper_strict_of_tracial {τ A₀ B₀ A₁ B₁ : Matrix k k ℂ}
    (hτ : τ.PosDef) (hA₀ : A₀.PosDef) (hB₀ : B₀.PosDef)
    (hA₁ : A₁.PosDef) (hB₁ : B₁.PosDef)
    (hsum₀ : A₀ + B₀ = τ) (hsum₁ : A₁ + B₁ = τ)
    {m M η c v : ℝ} (hm : 0 < m) (hM : 0 < M) (hη : 0 ≤ η)
    (hc : 0 < c) (hcv : c ≤ v) (hv : v < 1)
    (hlo : m • (1 : Matrix k k ℂ) ≤ τ) (hhi : τ ≤ M • (1 : Matrix k k ℂ))
    (hstrict : M / m * η < 1)
    (htracial : ∀ E F : Matrix k k ℂ, E.PosDef → (1-E).PosDef →
      F.PosDef → (1-F).PosDef →
      QuantumEntropy.quantumRelEntropy
        (cqVectors v*reference F (1-F)*(cqVectors v)ᴴ)
        (cqVectors v*reference E (1-E)*(cqVectors v)ᴴ) ≤
      η * QuantumEntropy.quantumRelEntropy (reference F (1-F)) (reference E (1-E))) :
    QuantumEntropy.quantumRelEntropy
      (cqVectors c*reference A₁ B₁*(cqVectors c)ᴴ)
      (cqVectors c*reference A₀ B₀*(cqVectors c)ᴴ) ≤
      (1-(c^2*(1-v^2)/(v^2*(1-c^2)))*(1-M/m*η)) *
        QuantumEntropy.quantumRelEntropy (reference A₁ B₁) (reference A₀ B₀) ∧
      1-(c^2*(1-v^2)/(v^2*(1-c^2)))*(1-M/m*η) < 1 := by
  exact cq_strict_from_comparison hA₀ hB₀ hA₁ hB₁ hc hcv hv hstrict
    (fixedHelper_coefficient_of_tracial hτ hA₀ hB₀ hA₁ hB₁ hsum₀ hsum₁
      hm hM hη (le_trans hc.le hcv) hv hlo hhi htracial)

end C149.PhysicalHS

/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.FixedHelperWhitening
public import LeanPool.C149.C003B.TracialBinaryCQ

/-! # Tracial block coordinates

Transport the binary helper models to product coordinates for entropy and overlap bounds.
-/

@[expose] public section


noncomputable section
open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker Interval Matrix.Norms.L2Operator
namespace C149.PhysicalHS
open C003B C003B.ArithmeticResolvent C003B.UmegakiHessian
variable {k : Type*} [Fintype k] [DecidableEq k]

/-- Exact transport between the two binary helper coordinate conventions. -/
def labelCoordinates : Q k ≃ Fin 2 × k where
  toFun | .inl i => (0,i) | .inr i => (1,i)
  invFun x := if x.1=0 then .inl x.2 else .inr x.2
  left_inv := by intro x; cases x <;> simp
  right_inv := by rintro ⟨b,i⟩; fin_cases b <;> simp

/-- Matrix star-algebra equivalence induced by the binary label coordinates. -/
def labelReindex : Matrix (Q k) (Q k) ℂ ≃⋆ₐ[ℂ] Matrix (Fin 2 × k) (Fin 2 × k) ℂ :=
  { Matrix.reindexAlgEquiv ℂ ℂ labelCoordinates with
    map_smul' := by intros; rfl
    map_star' := by intro A; rfl }

omit [DecidableEq k] in
lemma labelReindex_trace (A : Matrix (Q k) (Q k) ℂ) :
    Matrix.trace (labelReindex A) = Matrix.trace A := by
  change (∑ i, A (labelCoordinates.symm i) (labelCoordinates.symm i)) = ∑ i, A i i
  exact Equiv.sum_comp labelCoordinates.symm (fun i => A i i)

lemma labelReindex_matrixLog {A : Matrix (Q k) (Q k) ℂ} (hA : A.IsHermitian) :
    QuantumEntropy.matrixLog (labelReindex A) = labelReindex (QuantumEntropy.matrixLog A) := by
  have hc : Continuous (labelReindex (k:=k)) := by
    change Continuous (fun A : Matrix (Q k) (Q k) ℂ =>
      fun i j => A (labelCoordinates.symm i) (labelCoordinates.symm j))
    fun_prop
  have hs : IsSelfAdjoint (labelReindex A) := by
    change star (labelReindex A) = labelReindex A
    rw [← map_star, hA.isSelfAdjoint.star_eq]
  exact (StarAlgHomClass.map_cfc labelReindex Real.log A
    (A.finite_real_spectrum.continuousOn Real.log) hc hA.isSelfAdjoint hs).symm

lemma labelReindex_quantumRelEntropy {A B : Matrix (Q k) (Q k) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    QuantumEntropy.quantumRelEntropy (labelReindex A) (labelReindex B) =
      QuantumEntropy.quantumRelEntropy A B := by
  unfold QuantumEntropy.quantumRelEntropy
  rw [labelReindex_matrixLog hA,labelReindex_matrixLog hB,← map_sub,← map_mul]
  exact congrArg Complex.re (labelReindex_trace _)

/-- Endpoint matrices matching the literal pure-CQ vectors used in the overlap
proof. These displayed formulas also match the scalar-author endpoint objects. -/
def physicalPureZero : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,0]
/-- The second pure-CQ endpoint with overlap parameter `v`. -/
def physicalPureOne (v : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(v^2 : ℝ), (v*Real.sqrt (1-v^2) : ℝ);
     (v*Real.sqrt (1-v^2) : ℝ), (1-v^2 : ℝ)]

lemma normalized_reference_coordinates (A : Matrix k k ℂ) :
    (Fintype.card k : ℝ)⁻¹ • labelReindex (reference A (1-A)) =
      TracialBinaryCQ.pinchedState A := by
  ext ⟨b,i⟩ ⟨c,j⟩
  fin_cases b <;> fin_cases c <;>
    simp [labelReindex, labelCoordinates, Matrix.reindexAlgEquiv, Matrix.reindex,
      reference, TracialBinaryCQ.pinchedState, TracialBinaryCQ.zeroProjector,
      TracialBinaryCQ.oneProjector, QuantumEntropy.realDiagonal, Matrix.kroneckerMap_apply]

lemma normalized_output_coordinates (A : Matrix k k ℂ)
    {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) :
    (Fintype.card k : ℝ)⁻¹ • labelReindex
      (cqVectors v*reference A (1-A)*(cqVectors v)ᴴ) =
      TracialBinaryCQ.cqOutput physicalPureZero (physicalPureOne v) A := by
  have hv2 : v^2 ≤ 1 := by nlinarith
  rw [cq_congruence_reference _ _ v hv2]
  ext ⟨b,i⟩ ⟨c,j⟩
  fin_cases b <;> fin_cases c <;>
    simp [labelReindex, labelCoordinates, Matrix.reindexAlgEquiv, Matrix.reindex,
      TracialBinaryCQ.cqOutput, physicalPureZero, physicalPureOne,
      Matrix.kroneckerMap_apply, Complex.real_smul]

/-- The actual inherited scalar-to-tracial theorem in the block coordinates of
DRE23. Both uniform normalization factors and both coordinate changes are
proved; the only coefficient premise is the genuine two-state scalar bound. -/
theorem scalar_bound_transfer_block [Nonempty k] {v η : ℝ}
    (hv : 0 ≤ v) (hv1 : v < 1)
    (hτ : TracialBinaryCQ.OnCommonSupport physicalPureZero (physicalPureOne v))
    (hscalar : ∀ p q : ℝ, 0 < p → p < 1 → 0 < q → q < 1 →
      QuantumEntropy.quantumRelEntropy
        (TracialBinaryCQ.omega physicalPureZero (physicalPureOne v) p)
        (TracialBinaryCQ.omega physicalPureZero (physicalPureOne v) q) ≤
      η * TracialBinaryCQ.binaryDivergence p q)
    {E F : Matrix k k ℂ} (hE : E.PosDef) (hEc : (1-E).PosDef)
    (hF : F.PosDef) (hFc : (1-F).PosDef) :
    QuantumEntropy.quantumRelEntropy
      (cqVectors v*reference F (1-F)*(cqVectors v)ᴴ)
      (cqVectors v*reference E (1-E)*(cqVectors v)ᴴ) ≤
    η * QuantumEntropy.quantumRelEntropy (reference F (1-F)) (reference E (1-E)) := by
  have h := TracialBinaryCQ.scalar_bound_transfer physicalPureZero (physicalPureOne v)
    hτ η hscalar (show TracialBinaryCQ.FaithfulEffect F from ⟨hF,hFc⟩)
    (show TracialBinaryCQ.FaithfulEffect E from ⟨hE,hEc⟩)
  rw [← normalized_output_coordinates F hv hv1, ← normalized_output_coordinates E hv hv1,
    ← normalized_reference_coordinates F, ← normalized_reference_coordinates E] at h
  have hc : 0 < (Fintype.card k : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hpos (A : Matrix (Q k) (Q k) ℂ) (hA : A.PosDef) :
      (labelReindex A).PosDef := hA.submatrix labelCoordinates.symm.injective
  rw [SpectralBlockTrace.quantumRelEntropy_real_smul
      (hpos _ (cqOutput_posDef (reference_posDef hF hFc) hv hv1))
      (hpos _ (cqOutput_posDef (reference_posDef hE hEc) hv hv1)) _ hc,
    SpectralBlockTrace.quantumRelEntropy_real_smul
      (hpos _ (reference_posDef hF hFc)) (hpos _ (reference_posDef hE hEc)) _ hc,
    labelReindex_quantumRelEntropy
      (cqOutput_posDef (reference_posDef hF hFc) hv hv1).isHermitian
      (cqOutput_posDef (reference_posDef hE hEc) hv hv1).isHermitian,
    labelReindex_quantumRelEntropy (reference_posDef hF hFc).isHermitian
      (reference_posDef hE hEc).isHermitian] at h
  apply (mul_le_mul_iff_right₀ hc).mp
  simpa only [mul_assoc, mul_left_comm η] using h

/-- Complete faithful pinched fixed-helper change of measure and strict overlap
join, conditional only on the actual scalar coefficient at v and its standard
physical common-support premise. No generic assumed DPI is present. -/
theorem fixedHelper_strict_of_scalar [Nonempty k] {τ A₀ B₀ A₁ B₁ : Matrix k k ℂ}
    (hτ : τ.PosDef) (hA₀ : A₀.PosDef) (hB₀ : B₀.PosDef)
    (hA₁ : A₁.PosDef) (hB₁ : B₁.PosDef)
    (hsum₀ : A₀ + B₀ = τ) (hsum₁ : A₁ + B₁ = τ)
    {m M η c v : ℝ} (hm : 0 < m) (hM : 0 < M) (hη : 0 ≤ η)
    (hc : 0 < c) (hcv : c ≤ v) (hv : v < 1)
    (hlo : m • (1 : Matrix k k ℂ) ≤ τ) (hhi : τ ≤ M • (1 : Matrix k k ℂ))
    (hstrict : M / m * η < 1)
    (hpure : TracialBinaryCQ.OnCommonSupport physicalPureZero (physicalPureOne v))
    (hscalar : ∀ p q : ℝ, 0 < p → p < 1 → 0 < q → q < 1 →
      QuantumEntropy.quantumRelEntropy
        (TracialBinaryCQ.omega physicalPureZero (physicalPureOne v) p)
        (TracialBinaryCQ.omega physicalPureZero (physicalPureOne v) q) ≤
      η * TracialBinaryCQ.binaryDivergence p q) :
    QuantumEntropy.quantumRelEntropy
      (cqVectors c*reference A₁ B₁*(cqVectors c)ᴴ)
      (cqVectors c*reference A₀ B₀*(cqVectors c)ᴴ) ≤
      (1-(c^2*(1-v^2)/(v^2*(1-c^2)))*(1-M / m * η)) *
        QuantumEntropy.quantumRelEntropy (reference A₁ B₁) (reference A₀ B₀) ∧
      1-(c^2*(1-v^2)/(v^2*(1-c^2)))*(1-M / m * η) < 1 := by
  apply fixedHelper_strict_of_tracial hτ hA₀ hB₀ hA₁ hB₁ hsum₀ hsum₁
    hm hM hη hc hcv hv hlo hhi hstrict
  intro E F hE hEc hF hFc
  exact scalar_bound_transfer_block (le_trans hc.le hcv) hv hpure hscalar hE hEc hF hFc

end C149.PhysicalHS

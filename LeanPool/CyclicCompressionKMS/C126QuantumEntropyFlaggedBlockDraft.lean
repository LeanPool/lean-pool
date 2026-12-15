/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126QuantumEntropyProductDraft
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Diagonal

/-!
# Entropy of the binary flagged block

The proofs use the entropy definition and spectral and diagonal formulas.
The direct-sum model retains zero-weight blocks. The flagged identity
is derived independently of product entropy and mixing inequalities.
-/

@[expose] public section

noncomputable section
namespace C126QuantumEntropy.FlaggedBlockDraft
open Matrix C126TypedCyclicDraft
open scoped BigOperators ComplexOrder MatrixOrder
attribute [local instance] Classical.propDecidable

variable {E F A B : Type} [Fintype E] [Fintype F] [Fintype A] [Fintype B]

/-- A positive semidefinite matrix of trace one. -/
def Density (X : Matrix E E ℂ) : Prop := X.PosSemidef ∧ Matrix.trace X = 1

/-- The actual two-flag direct sum, retaining both zero-weight blocks. -/
def block (p : ℝ) (X Y : Matrix E E ℂ) : Matrix (E ⊕ E) (E ⊕ E) ℂ :=
  Matrix.fromBlocks (p • X) 0 0 ((1-p) • Y)

lemma trace_fromBlocks_zero (X : Matrix E E ℂ) (Y : Matrix F F ℂ) :
    Matrix.trace (Matrix.fromBlocks X 0 0 Y) = Matrix.trace X + Matrix.trace Y := by
  classical
  simp [Matrix.trace, Fintype.sum_sum_type]

omit [Fintype E] [Fintype F] in
lemma posSemidef_fromBlocks_zero [Finite E] [Finite F] (X : Matrix E E ℂ) (Y : Matrix F F ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    (Matrix.fromBlocks X 0 0 Y).PosSemidef := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype F := Fintype.ofFinite F
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hX.isHermitian.fromBlocks (by simp) hY.isHermitian)
  intro z
  have h := add_nonneg (hX.dotProduct_mulVec_nonneg (z ∘ Sum.inl))
    (hY.dotProduct_mulVec_nonneg (z ∘ Sum.inr))
  simpa [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block, Function.comp_def, Pi.star_def] using h

omit [Fintype E] in
lemma block_posSemidef [Finite E] (p : ℝ) (X Y : Matrix E E ℂ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    (block p X Y).PosSemidef :=
  posSemidef_fromBlocks_zero _ _ (hX.smul hp) (hY.smul (sub_nonneg.mpr hp1))

omit [Fintype E] in
lemma block_isHermitian (p : ℝ) (X Y : Matrix E E ℂ)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) : (block p X Y).IsHermitian :=
  (hX.smul (IsSelfAdjoint.all p)).fromBlocks (by simp)
    (hY.smul (IsSelfAdjoint.all (1-p)))

lemma trace_block (p : ℝ) (X Y : Matrix E E ℂ) :
    Matrix.trace (block p X Y) = p • Matrix.trace X + (1-p) • Matrix.trace Y := by
  rw [block, trace_fromBlocks_zero, Matrix.trace_smul, Matrix.trace_smul]

lemma block_density (p : ℝ) (X Y : Matrix E E ℂ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hX : Density X) (hY : Density Y) :
    Density (block p X Y) := by
  refine ⟨block_posSemidef p X Y hp hp1 hX.1 hY.1, ?_⟩
  rw [trace_block, hX.2, hY.2]
  have he : p+(1-p) = 1 := by ring
  rw [← add_smul, he, one_smul]

/-- Construct the actual block unitary; its spectrum is not a premise. -/
def blockUnitary [DecidableEq E] [DecidableEq F]
    (U : Matrix.unitaryGroup E ℂ) (V : Matrix.unitaryGroup F ℂ) :
    Matrix.unitaryGroup (E ⊕ F) ℂ := by
  let W := Matrix.fromBlocks (U : Matrix E E ℂ) 0 0 (V : Matrix F F ℂ)
  have hu₁ : (U : Matrix E E ℂ)ᴴ * U = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  have hu₂ : (U : Matrix E E ℂ) * (U : Matrix E E ℂ)ᴴ = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U
  have hv₁ : (V : Matrix F F ℂ)ᴴ * V = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self V
  have hv₂ : (V : Matrix F F ℂ) * (V : Matrix F F ℂ)ᴴ = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self V
  refine ⟨W, ?_⟩
  rw [Unitary.mem_iff]
  constructor <;>
    simp [W, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, hu₁, hu₂, hv₁, hv₂]

omit [Fintype E] in
lemma realDiagonal_smul [DecidableEq E] (p : ℝ) (v : E → ℝ) :
    realDiagonal (fun i => p*v i) = p • realDiagonal v := by
  ext i j
  by_cases hij : i = j
  · subst j; simp [realDiagonal, Algebra.smul_def, Complex.ofReal_mul]
  · simp [realDiagonal, hij]

lemma conjugate_realDiagonal_smul [DecidableEq E]
    (U : Matrix.unitaryGroup E ℂ) (p : ℝ) (v : E → ℝ) :
    Unitary.conjStarAlgAut ℂ _ U (realDiagonal (fun i => p*v i)) =
      p • Unitary.conjStarAlgAut ℂ _ U (realDiagonal v) := by
  rw [realDiagonal_smul]
  simp only [Unitary.conjStarAlgAut_apply, mul_smul_comm, smul_mul_assoc]

lemma block_unitary_diagonalization [DecidableEq E] [DecidableEq F]
    (U : Matrix.unitaryGroup E ℂ) (V : Matrix.unitaryGroup F ℂ)
    (v : E → ℝ) (w : F → ℝ) :
    Matrix.fromBlocks
        (Unitary.conjStarAlgAut ℂ _ U (realDiagonal v)) 0 0
        (Unitary.conjStarAlgAut ℂ _ V (realDiagonal w)) =
      Unitary.conjStarAlgAut ℂ _ (blockUnitary U V)
        (realDiagonal (Sum.elim v w)) := by
  have hd : realDiagonal (Sum.elim v w) =
      Matrix.fromBlocks (realDiagonal v) 0 0 (realDiagonal w) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [realDiagonal, Matrix.diagonal]
  rw [hd]
  simp [Unitary.conjStarAlgAut_apply, blockUnitary,
    Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply]

/-- Derived spectral basis for the actual block matrix, for arbitrary Hermitian
inputs. No product identity or desired block spectrum is supplied as a premise. -/
lemma block_spectral_diagonalization (p : ℝ) (X Y : Matrix E E ℂ)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    block p X Y = Unitary.conjStarAlgAut ℂ _
      (blockUnitary hX.eigenvectorUnitary hY.eigenvectorUnitary)
      (realDiagonal (Sum.elim (fun i => p*hX.eigenvalues i)
        (fun i => (1-p)*hY.eigenvalues i))) := by
  classical
  rw [← block_unitary_diagonalization, conjugate_realDiagonal_smul,
    conjugate_realDiagonal_smul]
  exact congrArg₂ (fun P Q : Matrix E E ℂ => Matrix.fromBlocks (p • P) 0 0 ((1-p) • Q))
    hX.spectral_theorem hY.spectral_theorem

lemma sum_negMulLog_scale (p : ℝ) (v : E → ℝ) :
    (∑ i, Real.negMulLog (p*v i)) =
      (∑ i, v i)*Real.negMulLog p + p*(∑ i, Real.negMulLog (v i)) := by
  simp_rw [Real.negMulLog_mul]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

/-- All trace normalization factors remain visible before specializing density. -/
theorem entropy_block_hermitian [dE : DecidableEq E] (p : ℝ) (X Y : Matrix E E ℂ)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    entropy (block p X Y) = p*entropy X+(1-p)*entropy Y +
      (Matrix.trace X).re*Real.negMulLog p +
      (Matrix.trace Y).re*Real.negMulLog (1-p) := by
  cases Subsingleton.elim dE (fun a b => Classical.propDecidable (a = b))
  rw [block_spectral_diagonalization p X Y hX hY, entropy_unitary_realDiagonal,
    Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [sum_negMulLog_scale, sum_negMulLog_scale,
    sum_eigenvalues_eq_real_trace X hX, sum_eigenvalues_eq_real_trace Y hY,
    ← entropy_eq_spectral_sum X hX, ← entropy_eq_spectral_sum Y hY]
  ring

/-- Actual two-flag quantum entropy formula, endpoints and singular inputs included. -/
theorem entropy_block_density [DecidableEq E] (p : ℝ) (X Y : Matrix E E ℂ)
    (_hp : 0 ≤ p) (_hp1 : p ≤ 1) (hX : Density X) (hY : Density Y) :
    entropy (block p X Y) = p*entropy X+(1-p)*entropy Y+Real.binEntropy p := by
  rw [entropy_block_hermitian p X Y hX.1.isHermitian hY.1.isHermitian, hX.2, hY.2,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Complex.one_re, one_mul]
  ring

/-- Actual coordinate permutation of a unitary. -/
def submatrixUnitary [DecidableEq E] [DecidableEq F]
    (e : F ≃ E) (U : Matrix.unitaryGroup E ℂ) : Matrix.unitaryGroup F ℂ :=
  ⟨(U : Matrix E E ℂ).submatrix e e, Matrix.submatrix_equiv_mem_unitary.mpr U.property⟩

lemma conjugate_submatrix_equiv [DecidableEq E] [DecidableEq F]
    (e : F ≃ E) (U : Matrix.unitaryGroup E ℂ) (Z : Matrix E E ℂ) :
    (Unitary.conjStarAlgAut ℂ _ U Z).submatrix e e =
      Unitary.conjStarAlgAut ℂ _ (submatrixUnitary e U) (Z.submatrix e e) := by
  change ((U : Matrix E E ℂ)*Z*(U : Matrix E E ℂ)ᴴ).submatrix e e =
    (U : Matrix E E ℂ).submatrix e e * Z.submatrix e e *
      ((U : Matrix E E ℂ).submatrix e e)ᴴ
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]

/-- Entropy coordinate invariance is DERIVED from actual spectral/CFC evaluation. -/
theorem entropy_submatrix_equiv [dE : DecidableEq E] [dF : DecidableEq F]
    (e : F ≃ E) (X : Matrix E E ℂ) (hX : X.IsHermitian) :
    entropy (X.submatrix e e) = entropy X := by
  cases Subsingleton.elim dE (fun a b => Classical.propDecidable (a = b))
  cases Subsingleton.elim dF (fun a b => Classical.propDecidable (a = b))
  classical
  have hx : X = Unitary.conjStarAlgAut ℂ _ hX.eigenvectorUnitary
      (realDiagonal hX.eigenvalues) := hX.spectral_theorem
  have hd : (realDiagonal hX.eigenvalues).submatrix e e =
      realDiagonal (fun i => hX.eigenvalues (e i)) := by
    simp [realDiagonal, Function.comp_def]
  have hdiag : X.submatrix e e = Unitary.conjStarAlgAut ℂ _
      (submatrixUnitary e hX.eigenvectorUnitary)
      (realDiagonal (fun i => hX.eigenvalues (e i))) := by
    calc
      X.submatrix e e = (Unitary.conjStarAlgAut ℂ _ hX.eigenvectorUnitary
          (realDiagonal hX.eigenvalues)).submatrix e e :=
        congrArg (fun Z : Matrix E E ℂ => Z.submatrix e e) hx
      _ = _ := by rw [conjugate_submatrix_equiv, hd]
  rw [hdiag, entropy_unitary_realDiagonal, entropy_eq_spectral_sum X hX]
  exact e.sum_comp (fun i => Real.negMulLog (hX.eigenvalues i))

lemma trace_submatrix_equiv (e : F ≃ E) (X : Matrix E E ℂ) :
    Matrix.trace (X.submatrix e e) = Matrix.trace X := by
  exact e.sum_comp (fun i => X i i)

/-- A stays first; the second factor B+B is B together with the two flags. -/
def flagEquiv : A × (B ⊕ B) ≃ (A × B) ⊕ (A × B) where
  toFun := fun i => match i.2 with
    | Sum.inl b => Sum.inl (i.1,b)
    | Sum.inr b => Sum.inr (i.1,b)
  invFun := fun i => match i with
    | Sum.inl ab => (ab.1, Sum.inl ab.2)
    | Sum.inr ab => (ab.1, Sum.inr ab.2)
  left_inv := by rintro ⟨a, b | b⟩ <;> rfl
  right_inv := by rintro (⟨a,b⟩ | ⟨a,b⟩) <;> rfl

/-- The weighted block mixture with the branch label attached to the second subsystem. -/
def flaggedJoint (p : ℝ) (X Y : Matrix (A × B) (A × B) ℂ) :
    Matrix (A × (B ⊕ B)) (A × (B ⊕ B)) ℂ :=
  (block p X Y).submatrix flagEquiv flagEquiv

lemma flaggedJoint_density (p : ℝ) (X Y : Matrix (A × B) (A × B) ℂ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hX : Density X) (hY : Density Y) :
    Density (flaggedJoint p X Y) := by
  have hb := block_density p X Y hp hp1 hX hY
  exact ⟨hb.1.submatrix _, (trace_submatrix_equiv flagEquiv _).trans hb.2⟩

omit [Fintype B] in
/-- Actual A partial trace, deriving the conditioned B+flag matrix. -/
lemma leftTrace_flaggedJoint (p : ℝ) (X Y : Matrix (A × B) (A × B) ℂ) :
    Matrix.of (leftTrace (flaggedJoint p X Y)) =
      block p (Matrix.of (leftTrace X)) (Matrix.of (leftTrace Y)) := by
  ext i j
  rcases i with b | b <;> rcases j with c | c <;>
    simp [leftTrace, flaggedJoint, block, flagEquiv, Finset.smul_sum]

omit [Fintype A] in
lemma rightTrace_flaggedJoint (p : ℝ) (X Y : Matrix (A × B) (A × B) ℂ) :
    Matrix.of (rightTrace (flaggedJoint p X Y)) =
      p • Matrix.of (rightTrace X)+(1-p) • Matrix.of (rightTrace Y) := by
  ext a a'
  simp [rightTrace, flaggedJoint, block, flagEquiv, Fintype.sum_sum_type,
    Finset.smul_sum]

/-- The literal trace over only the two flag basis elements. -/
def discardFlag (Z : Matrix (A × (B ⊕ B)) (A × (B ⊕ B)) ℂ) :
    Matrix (A × B) (A × B) ℂ := fun ab ab' =>
  Z (ab.1, Sum.inl ab.2) (ab'.1, Sum.inl ab'.2) +
    Z (ab.1, Sum.inr ab.2) (ab'.1, Sum.inr ab'.2)

omit [Fintype A] [Fintype B] in
lemma discardFlag_flaggedJoint (p : ℝ) (X Y : Matrix (A × B) (A × B) ℂ) :
    discardFlag (flaggedJoint p X Y) = p • X+(1-p) • Y := by
  ext i j
  rfl

/-- The basis embedding of the second subsystem into the copy indicated by a Boolean flag. -/
def flagEmbed (k : Bool) (b : B) : B ⊕ B := if k then Sum.inr b else Sum.inl b

/-- The matrix of the flag alone, formed by tracing out both unflagged subsystems. -/
def flagMarginal (Z : Matrix (A × (B ⊕ B)) (A × (B ⊕ B)) ℂ) :
    Matrix Bool Bool ℂ := fun k l => ∑ a, ∑ b,
      Z (a,flagEmbed k b) (a,flagEmbed l b)

/-- Actual B marginal after A and the flag have both been traced out. -/
def discardConditioningFlag (Z : Matrix (B ⊕ B) (B ⊕ B) ℂ) : Matrix B B ℂ :=
  fun b b' => Z (Sum.inl b) (Sum.inl b')+Z (Sum.inr b) (Sum.inr b')

omit [Fintype B] in
lemma discardConditioningFlag_leftTrace_flaggedJoint (p : ℝ)
    (X Y : Matrix (A × B) (A × B) ℂ) :
    discardConditioningFlag (Matrix.of (leftTrace (flaggedJoint p X Y))) =
      p • Matrix.of (leftTrace X)+(1-p) • Matrix.of (leftTrace Y) := by
  rw [leftTrace_flaggedJoint]
  ext b b'
  rfl

lemma flagMarginal_flaggedJoint (p : ℝ) (X Y : Matrix (A × B) (A × B) ℂ)
    (htX : Matrix.trace X = 1) (htY : Matrix.trace Y = 1) :
    flagMarginal (flaggedJoint p X Y) =
      realDiagonal (fun k : Bool => if k then 1-p else p) := by
  have hx : (∑ a, ∑ b, X (a,b) (a,b)) = 1 := by
    simpa [Matrix.trace, Fintype.sum_prod_type] using htX
  have hy : (∑ a, ∑ b, Y (a,b) (a,b)) = 1 := by
    simpa [Matrix.trace, Fintype.sum_prod_type] using htY
  ext k l
  cases k <;> cases l <;>
    simp [flagMarginal, flagEmbed, flaggedJoint, flagEquiv, block,
      realDiagonal, ← Finset.mul_sum, hx, hy]

omit [Fintype B] in
/-- PSD partial trace is derived as a sum of actual principal submatrices. -/
lemma leftTrace_posSemidef (X : Matrix (A × B) (A × B) ℂ) (hX : X.PosSemidef) :
    (Matrix.of (leftTrace X)).PosSemidef := by
  classical
  have he : Matrix.of (leftTrace X) =
      ∑ a, X.submatrix (fun b => (a,b)) (fun b => (a,b)) := by
    ext b b'
    simp [leftTrace, Matrix.sum_apply]
  rw [he]
  exact Matrix.posSemidef_sum _ fun a _ => hX.submatrix (fun b => (a,b))

lemma trace_leftTrace (X : Matrix (A × B) (A × B) ℂ) :
    Matrix.trace (Matrix.of (leftTrace X)) = Matrix.trace X := by
  simp only [Matrix.trace, Fintype.sum_prod_type]
  exact Finset.sum_comm

lemma leftTrace_density (X : Matrix (A × B) (A × B) ℂ) (hX : Density X) :
    Density (Matrix.of (leftTrace X)) :=
  ⟨leftTrace_posSemidef X hX.1, (trace_leftTrace X).trans hX.2⟩

/-- The entropy formula after the actual target/conditioning reordering. -/
theorem entropy_flaggedJoint_density (p : ℝ)
    (X Y : Matrix (A × B) (A × B) ℂ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hX : Density X) (hY : Density Y) :
    entropy (flaggedJoint p X Y) =
      p*entropy X+(1-p)*entropy Y+Real.binEntropy p := by
  calc
    entropy (flaggedJoint p X Y) = entropy (block p X Y) := by
      exact entropy_submatrix_equiv flagEquiv _
        (block_isHermitian p X Y hX.1.isHermitian hY.1.isHermitian)
    _ = _ := entropy_block_density p X Y hp hp1 hX hY

/-- Flag affinity for actual quantum conditional entropy, retaining target A.
No SSA, entropy concavity or information inequality is a premise or conclusion. -/
theorem conditionalEntropy_flaggedJoint_density (p : ℝ)
    (X Y : Matrix (A × B) (A × B) ℂ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hX : Density X) (hY : Density Y) :
    conditionalEntropy (flaggedJoint p X Y) =
      p*conditionalEntropy X+(1-p)*conditionalEntropy Y := by
  have hj := entropy_flaggedJoint_density p X Y hp hp1 hX hY
  have hb := entropy_block_density p (Matrix.of (leftTrace X))
    (Matrix.of (leftTrace Y)) hp hp1 (leftTrace_density X hX) (leftTrace_density Y hY)
  unfold conditionalEntropy
  rw [leftTrace_flaggedJoint]
  convert (show entropy (flaggedJoint p X Y) -
      entropy (block p (Matrix.of (leftTrace X)) (Matrix.of (leftTrace Y))) =
      p * (entropy X - entropy (Matrix.of (leftTrace X))) +
      (1-p) * (entropy Y - entropy (Matrix.of (leftTrace Y))) from by
        rw [hj, hb]
        ring) using 1
  congr 1 <;> exact entropy.congr_simp _ _ rfl

/-- Explicit endpoint statements; zero blocks are still present in the matrix. -/
theorem entropy_block_zero (X Y : Matrix E E ℂ) (hX : Density X) (hY : Density Y) :
    entropy (block 0 X Y) = entropy Y := by
  simpa using entropy_block_density 0 X Y (by norm_num) (by norm_num) hX hY

theorem entropy_block_one (X Y : Matrix E E ℂ) (hX : Density X) (hY : Density Y) :
    entropy (block 1 X Y) = entropy X := by
  simpa using entropy_block_density 1 X Y (by norm_num) (by norm_num) hX hY

theorem conditionalEntropy_flaggedJoint_zero (X Y : Matrix (A × B) (A × B) ℂ)
    (hX : Density X) (hY : Density Y) :
    conditionalEntropy (flaggedJoint 0 X Y) = conditionalEntropy Y := by
  simpa using conditionalEntropy_flaggedJoint_density 0 X Y (by norm_num) (by norm_num) hX hY

theorem conditionalEntropy_flaggedJoint_one (X Y : Matrix (A × B) (A × B) ℂ)
    (hX : Density X) (hY : Density Y) :
    conditionalEntropy (flaggedJoint 1 X Y) = conditionalEntropy X := by
  simpa using conditionalEntropy_flaggedJoint_density 1 X Y (by norm_num) (by norm_num) hX hY

end C126QuantumEntropy.FlaggedBlockDraft

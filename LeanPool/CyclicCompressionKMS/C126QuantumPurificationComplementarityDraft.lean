/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126QuantumEntropyProductDraft
public import LeanPool.CyclicCompressionKMS.C126PsdPurification

/-!
# Purification and complementary entropy

The Gram results cover finite complex coefficient arrays, including
singular arrays and empty coordinate types. A trace-one premise excludes
empty systems in the physical statements. The entropy is the trace
functional-calculus entropy C126QuantumEntropy.entropy. The Gram identity
follows from characteristic polynomials with multiplicity. The scope is
purification and complementary entropy, with subadditivity and conditional
range bounds left to separate arguments.
-/

@[expose] public section

noncomputable section
namespace C126QuantumPurification

open Matrix C126TypedCyclicDraft C126QuantumEntropy C126PsdPurification
open scoped BigOperators ComplexOrder MatrixOrder
attribute [local instance] Classical.propDecidable

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]

/-- The entropy definition is insensitive to the choice of decision procedure
for index equality. -/
private lemma entropy_decidableEq_irrel {I : Type} [Fintype I]
    (d₁ d₂ : DecidableEq I) (X : Matrix I I ℂ) :
    @entropy I _ d₁ X = @entropy I _ d₂ X := by
  have hd : d₁ = d₂ := by
    funext i j
    exact Subsingleton.elim _ _
  cases hd
  rfl

/-- Polynomial-root evaluation counts every algebraic multiplicity. -/
def rootSum (f : ℝ → ℝ) (p : Polynomial ℂ) : ℝ :=
  (p.roots.map (fun z : ℂ => f z.re)).sum

/-- The SAME actual trace-CFC entropy, expressed using genuine spectral roots. -/
lemma entropy_eq_rootSum (X : Matrix A A ℂ) (hX : X.IsHermitian) :
    entropy X = rootSum Real.negMulLog X.charpoly := by
  classical
  simpa [rootSum, hX.roots_charpoly_eq_eigenvalues,
    Multiset.map_map, Function.comp_def]
    using entropy_eq_spectral_sum X hX

/-- Zero padding changes multiplicity only at zero, whose summand vanishes. -/
lemma rootSum_X_pow_mul (f : ℝ → ℝ) (hf : f 0 = 0)
    (p : Polynomial ℂ) (hp : p ≠ 0) (n : ℕ) :
    rootSum f ((Polynomial.X : Polynomial ℂ) ^ n * p) = rootSum f p := by
  have hz (k : ℕ) :
      (((k • ({0} : Multiset ℂ)).map (fun z : ℂ => f z.re))).sum = 0 := by
    induction k with
    | zero => simp
    | succ k ih => simp [succ_nsmul, Multiset.map_add, ih, hf]
  unfold rootSum
  rw [Polynomial.roots_mul
    (mul_ne_zero (pow_ne_zero n Polynomial.X_ne_zero) hp),
    Polynomial.roots_X_pow, Multiset.map_add, Multiset.sum_add, hz, zero_add]

/-- Actual rectangular complex Gram entropy equality. The polynomial identity
includes both dimensions, and the root sums include all zero eigenvalues. -/
theorem entropy_gram (K : Matrix A B ℂ) :
    entropy (K * Kᴴ) = entropy (Kᴴ * K) := by
  classical
  have hA := Matrix.posSemidef_self_mul_conjTranspose K
  have hB := Matrix.posSemidef_conjTranspose_mul_self K
  have hpoly := Matrix.charpoly_mul_comm' K Kᴴ
  have hs := congrArg (rootSum Real.negMulLog) hpoly
  rw [rootSum_X_pow_mul Real.negMulLog Real.negMulLog_zero _
      (Matrix.charpoly_monic _).ne_zero,
    rootSum_X_pow_mul Real.negMulLog Real.negMulLog_zero _
      (Matrix.charpoly_monic _).ne_zero] at hs
  rw [entropy_eq_rootSum _ hA.isHermitian, entropy_eq_rootSum _ hB.isHermitian]
  exact hs

/-- Transpose preserves the full characteristic polynomial, hence entropy.
This is the needed complex-phase correction for the literal second marginal. -/
theorem entropy_transpose (X : Matrix A A ℂ) (hX : X.IsHermitian) :
    entropy Xᵀ = entropy X := by
  classical
  rw [entropy_eq_rootSum _ hX.transpose, entropy_eq_rootSum _ hX,
    Matrix.charpoly_transpose]

/-- Coefficients retain their complex phases verbatim. -/
def coefficientVector (K : Matrix A B ℂ) : A × B → ℂ :=
  fun ab => K ab.1 ab.2

/-- Actual rank-one operator |psi><psi|. -/
def pureDensity {I : Type} (ψ : I → ℂ) : Matrix I I ℂ :=
  Matrix.vecMulVec ψ (star ψ)

/-- The squared norm of the coefficient vector, expressed as a complex scalar. -/
def coefficientNorm {I : Type} [Fintype I] (ψ : I → ℂ) : ℂ :=
  ∑ i, star (ψ i) * ψ i

lemma pureDensity_posSemidef {I : Type} (ψ : I → ℂ) :
    (pureDensity ψ).PosSemidef := Matrix.posSemidef_vecMulVec_self_star ψ

lemma trace_pureDensity {I : Type} [Fintype I] (ψ : I → ℂ) :
    Matrix.trace (pureDensity ψ) = coefficientNorm ψ := by
  classical
  unfold Matrix.trace coefficientNorm pureDensity
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

/-- The normalized outer product is genuinely idempotent, not a mixed-state
factorization labelled pure. Positivity and trace one are proved separately. -/
lemma pureDensity_mul_self {I : Type} [Fintype I] (ψ : I → ℂ) :
    pureDensity ψ * pureDensity ψ = coefficientNorm ψ • pureDensity ψ := by
  classical
  ext i j
  change (∑ k, (ψ i * star (ψ k)) * (ψ k * star (ψ j))) =
    (∑ k, star (ψ k) * ψ k) * (ψ i * star (ψ j))
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma pureDensity_idempotent {I : Type} [Fintype I] (ψ : I → ℂ)
    (hψ : coefficientNorm ψ = 1) : pureDensity ψ * pureDensity ψ = pureDensity ψ := by
  rw [pureDensity_mul_self, hψ, one_smul]

lemma coefficientNorm_matrix (K : Matrix A B ℂ) :
    coefficientNorm (coefficientVector K) = Matrix.trace (K * Kᴴ) := by
  classical
  simp only [coefficientNorm, coefficientVector, Fintype.sum_prod_type,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  exact mul_comm _ _

omit [Fintype A] in
/-- Literal first marginal, keeping the target-first convention. -/
theorem rightTrace_pureDensity_matrix (K : Matrix A B ℂ) :
    Matrix.of (rightTrace (pureDensity (coefficientVector K))) = K * Kᴴ := by
  classical
  ext a a'
  rfl

omit [Fintype B] in
/-- Literal second marginal is TRANSPOSE Gram. Complex phases are preserved. -/
theorem leftTrace_pureDensity_matrix (K : Matrix A B ℂ) :
    Matrix.of (leftTrace (pureDensity (coefficientVector K))) = (Kᴴ * K)ᵀ := by
  classical
  ext b b'
  change (∑ a, K a b * star (K a b')) = ∑ a, star (K a b') * K a b
  apply Finset.sum_congr rfl
  intro a _
  exact mul_comm _ _

theorem entropy_pure_cuts_matrix (K : Matrix A B ℂ) :
    entropy (Matrix.of (rightTrace (pureDensity (coefficientVector K)))) =
      entropy (Matrix.of (leftTrace (pureDensity (coefficientVector K)))) := by
  rw [rightTrace_pureDensity_matrix, leftTrace_pureDensity_matrix,
    entropy_transpose _ (Matrix.posSemidef_conjTranspose_mul_self K).isHermitian,
    entropy_gram]

/-- Every actual pure vector has complementary marginal entropies, regardless
of normalization. This includes every normalized physical pure vector. -/
theorem entropy_pure_cuts (ψ : A × B → ℂ) :
    entropy (Matrix.of (rightTrace (pureDensity ψ))) =
      entropy (Matrix.of (leftTrace (pureDensity ψ))) := by
  let K : Matrix A B ℂ := fun a b => ψ (a,b)
  have hvec : coefficientVector K = ψ := by
    funext ⟨a, b⟩
    rfl
  simpa only [hvec] using entropy_pure_cuts_matrix K

/-- Actual positive-CFC-square-root coefficients on source times source. -/
def purificationVector (X : Matrix A A ℂ) : A × A → ℂ :=
  coefficientVector (purificationFactor X)

/-- The pure density matrix formed from the canonical purification vector. -/
def purificationState (X : Matrix A A ℂ) : Matrix (A × A) (A × A) ℂ :=
  pureDensity (purificationVector X)

theorem purification_marginal (X : Matrix A A ℂ) (hX : X.PosSemidef) :
    Matrix.of (rightTrace (purificationState X)) = X := by
  rw [purificationState, purificationVector, rightTrace_pureDensity_matrix,
    purificationFactor_factorization X hX]

theorem purification_normalized (X : Matrix A A ℂ) (hX : X.PosSemidef)
    (htX : Matrix.trace X = 1) : coefficientNorm (purificationVector X) = 1 := by
  rw [purificationVector, coefficientNorm_matrix,
    purificationFactor_factorization X hX, htX]

theorem purification_density (X : Matrix A A ℂ) (hX : X.PosSemidef)
    (htX : Matrix.trace X = 1) :
    (purificationState X).PosSemidef ∧ Matrix.trace (purificationState X) = 1 := by
  exact ⟨pureDensity_posSemidef _,
    (trace_pureDensity _).trans (purification_normalized X hX htX)⟩

theorem purification_idempotent (X : Matrix A A ℂ) (hX : X.PosSemidef)
    (htX : Matrix.trace X = 1) : purificationState X * purificationState X = purificationState X :=
  pureDensity_idempotent _ (purification_normalized X hX htX)

/-- The actual purifying environment has the same entropy as the input. -/
theorem entropy_purification_environment (X : Matrix A A ℂ) (hX : X.PosSemidef) :
    entropy (Matrix.of (leftTrace (purificationState X))) = entropy X := by
  have hc := entropy_pure_cuts (purificationVector X)
  change entropy (Matrix.of (rightTrace (purificationState X))) = _ at hc
  rw [purification_marginal X hX] at hc
  exact hc.symm

/-- Reorder the same literal vector from (A B) E to (A E) B. -/
def aeCutEquiv : ((A × E) × B) ≃ ((A × B) × E) where
  toFun := fun i => ((i.1.1,i.2),i.1.2)
  invFun := fun i => ((i.1.1,i.2),i.1.2)
  left_inv := by rintro ⟨⟨a,e⟩,b⟩; rfl
  right_inv := by rintro ⟨⟨a,b⟩,e⟩; rfl

/-- The vector of purification amplitudes with the indices regrouped across the `AE | B` cut. -/
def aeCutVector (ψ : (A × B) × E → ℂ) : (A × E) × B → ℂ := ψ ∘ aeCutEquiv

omit [Fintype A] [Fintype B] [Fintype E] in
lemma pureDensity_aeCutVector (ψ : (A × B) × E → ℂ) :
    pureDensity (aeCutVector ψ) = (pureDensity ψ).submatrix aeCutEquiv aeCutEquiv := rfl

lemma coefficientNorm_aeCutVector (ψ : (A × B) × E → ℂ) :
    coefficientNorm (aeCutVector ψ) = coefficientNorm ψ := by
  exact aeCutEquiv.sum_comp (fun i => star (ψ i) * ψ i)

/-- Positivity and trace normalization survive the actual tensor permutation. -/
lemma aeCut_density (ψ : (A × B) × E → ℂ) (hψ : coefficientNorm ψ = 1) :
    (pureDensity (aeCutVector ψ)).PosSemidef ∧
      Matrix.trace (pureDensity (aeCutVector ψ)) = 1 := by
  exact ⟨pureDensity_posSemidef _,
    (trace_pureDensity _).trans ((coefficientNorm_aeCutVector ψ).trans hψ)⟩

omit [Fintype A] in
lemma rightTrace_posSemidef (X : Matrix (A × B) (A × B) ℂ) (hX : X.PosSemidef) :
    (Matrix.of (rightTrace X)).PosSemidef := by
  classical
  have he : Matrix.of (rightTrace X) =
      ∑ b, X.submatrix (fun a => (a,b)) (fun a => (a,b)) := by
    ext a a'
    simp [rightTrace, Matrix.sum_apply]
  rw [he]
  exact Matrix.posSemidef_sum _ fun b _ => hX.submatrix (fun a => (a,b))

lemma trace_rightTrace (X : Matrix (A × B) (A × B) ℂ) :
    Matrix.trace (Matrix.of (rightTrace X)) = Matrix.trace X := by
  change (∑ a, ∑ b, X (a,b) (a,b)) = ∑ ab : A × B, X ab ab
  rw [Fintype.sum_prod_type]

/-- rho_AE obtained by tracing B from the same sqrt purification of rho_AB.
Here the environment is E=A×B, and the ordering is A first, E second. -/
def purificationAE (X : Matrix (A × B) (A × B) ℂ) :
    Matrix (A × (A × B)) (A × (A × B)) ℂ :=
  Matrix.of (rightTrace (pureDensity (aeCutVector (purificationVector X))))

theorem purificationAE_density (X : Matrix (A × B) (A × B) ℂ)
    (hX : X.PosSemidef) (htX : Matrix.trace X = 1) :
    (purificationAE X).PosSemidef ∧ Matrix.trace (purificationAE X) = 1 := by
  have hc := aeCut_density (purificationVector X) (purification_normalized X hX htX)
  exact ⟨rightTrace_posSemidef _ hc.1, (trace_rightTrace _).trans hc.2⟩

/-- The B marginal after reordering is the literal original rho_B. -/
theorem aeCut_B_marginal (X : Matrix (A × B) (A × B) ℂ) (hX : X.PosSemidef) :
    Matrix.of (leftTrace (pureDensity (aeCutVector (purificationVector X)))) =
      Matrix.of (leftTrace X) := by
  classical
  ext b b'
  change (∑ ae : A × (A × B), purificationVector X ((ae.1,b),ae.2) *
      star (purificationVector X ((ae.1,b'),ae.2))) = ∑ a, X (a,b) (a,b')
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  exact congrArg (fun Z : Matrix (A × B) (A × B) ℂ => Z (a,b) (a,b'))
    (purification_marginal X hX)

theorem entropy_purificationAE (X : Matrix (A × B) (A × B) ℂ) (hX : X.PosSemidef) :
    entropy (purificationAE X) = entropy (Matrix.of (leftTrace X)) := by
  have hc := entropy_pure_cuts (aeCutVector (purificationVector X))
  rw [aeCut_B_marginal X hX] at hc
  convert hc using 1
  apply entropy_decidableEq_irrel

/-- Its target marginal is rho_A, with both sums and tensor orders explicit. -/
theorem purificationAE_A_marginal (X : Matrix (A × B) (A × B) ℂ)
    (hX : X.PosSemidef) :
    Matrix.of (rightTrace (purificationAE X)) = Matrix.of (rightTrace X) := by
  classical
  ext a a'
  change (∑ e, ∑ b, purificationVector X ((a,b),e) *
      star (purificationVector X ((a',b),e))) = ∑ b, X (a,b) (a',b)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  exact congrArg (fun Z : Matrix (A × B) (A × B) ℂ => Z (a,b) (a',b))
    (purification_marginal X hX)

/-- Its environmental marginal is exactly the original environment marginal. -/
theorem purificationAE_E_marginal (X : Matrix (A × B) (A × B) ℂ) :
    Matrix.of (leftTrace (purificationAE X)) =
      Matrix.of (leftTrace (purificationState X)) := by
  classical
  ext e e'
  change (∑ a, ∑ b, purificationVector X ((a,b),e) *
      star (purificationVector X ((a,b),e'))) =
    ∑ ab : A × B, purificationVector X (ab,e) * star (purificationVector X (ab,e'))
  rw [Fintype.sum_prod_type]

theorem entropy_purificationAE_E (X : Matrix (A × B) (A × B) ℂ) (hX : X.PosSemidef) :
    entropy (Matrix.of (leftTrace (purificationAE X))) = entropy X := by
  have h := congrArg entropy (purificationAE_E_marginal X)
  have hEnv : entropy (Matrix.of (leftTrace (purificationState X))) = entropy X := by
    convert entropy_purification_environment X hX using 1
    · apply entropy_decidableEq_irrel
    · apply entropy_decidableEq_irrel
  exact h.trans hEnv

end C126QuantumPurification

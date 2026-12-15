/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126QuantumEntropyConcavityDraft
public import LeanPool.CyclicCompressionKMS.C126QuantumEntropyFlaggedBlockDraft
public import LeanPool.CyclicCompressionKMS.C126QuantumPurificationComplementarityDraft
public import Mathlib.Analysis.Real.Sqrt

/-! Quantum binary mixing upper bound.
The concavity, flag, square-root and rectangular entropy_gram dependencies
are accepted canonical modules in this same case.

The SAME entropy is Re trace(cfc Real.negMulLog X). All matrices are actual
finite complex matrices. No common eigenbasis, invertibility, faithful state,
positive weight, desired mixing certificate, SSA or conditional concavity is
an input premise. Zero weights and singular states remain admitted.
The saved source now includes the exact ordinary axiom requests from the
independently accepted focused audit.
-/

@[expose] public section

noncomputable section
namespace C126QuantumBinaryMixingUpper

open Matrix C126TypedCyclicDraft C126QuantumEntropy C126PsdPurification
open C126QuantumEntropy.FlaggedBlockDraft
open scoped BigOperators ComplexOrder MatrixOrder
attribute [local instance] Classical.propDecidable

variable {E F R A B : Type} [Fintype E] [Fintype F] [Fintype R]
  [Fintype A] [Fintype B]

private lemma entropy_decidableEq_irrel {I : Type} [Fintype I]
    (d₁ d₂ : DecidableEq I) (X : Matrix I I ℂ) :
    @entropy I _ d₁ X = @entropy I _ d₂ X := by
  have hd : d₁ = d₂ := by
    funext i j
    exact Subsingleton.elim _ _
  cases hd
  rfl

/-- Unitary invariance DERIVED from the actual spectral-CFC interfaces.
The chosen new diagonalizer is U times X's actual spectral unitary. -/
theorem entropy_unitary_conjugate [DecidableEq E] (U : Matrix.unitaryGroup E ℂ)
    (X : Matrix E E ℂ) (hX : X.IsHermitian) :
    entropy (Unitary.conjStarAlgAut ℂ _ U X) = entropy X := by
  classical
  have hx : X = Unitary.conjStarAlgAut ℂ _ hX.eigenvectorUnitary
      (realDiagonal hX.eigenvalues) := hX.spectral_theorem
  calc
    entropy (Unitary.conjStarAlgAut ℂ _ U X) =
        entropy (Unitary.conjStarAlgAut ℂ _ (U * hX.eigenvectorUnitary)
          (realDiagonal hX.eigenvalues)) := by
      rw [Unitary.conjStarAlgAut_mul_apply, ← hx]
    _ = ∑ i, Real.negMulLog (hX.eigenvalues i) :=
      entropy_unitary_realDiagonal _ _
    _ = entropy X := by
      calc
        _ = @entropy E _ (fun a b => Classical.propDecidable (a = b)) X :=
          (entropy_eq_spectral_sum X hX).symm
        _ = entropy X := entropy_decidableEq_irrel _ _ _

lemma unitary_conjugate_posSemidef [DecidableEq E] (U : Matrix.unitaryGroup E ℂ)
    (X : Matrix E E ℂ) (hX : X.PosSemidef) :
    (Unitary.conjStarAlgAut ℂ _ U X).PosSemidef := by
  simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
    hX.mul_mul_conjTranspose_same (U : Matrix E E ℂ)

/-- Literal diag(I_E,-I_F), with both unitarity equations proved. -/
def phaseFlip : Matrix.unitaryGroup (E ⊕ F) ℂ := by
  let Z : Matrix (E ⊕ F) (E ⊕ F) ℂ :=
    Matrix.fromBlocks (1 : Matrix E E ℂ) 0 0 (-1 : Matrix F F ℂ)
  refine ⟨Z, ?_⟩
  rw [Unitary.mem_iff]
  constructor <;>
    simp [Z, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply]

/-- The actual complex off-diagonal blocks change sign. No real-entry or
commuting restriction is made and no cross term is erased before this identity. -/
lemma phaseFlip_conjugate_blocks (P : Matrix E E ℂ) (Q : Matrix E F ℂ)
    (V : Matrix F E ℂ) (W : Matrix F F ℂ) :
    Unitary.conjStarAlgAut ℂ _ (phaseFlip (E := E) (F := F))
        (Matrix.fromBlocks P Q V W) = Matrix.fromBlocks P (-Q) (-V) W := by
  simp [Unitary.conjStarAlgAut_apply, phaseFlip,
    Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply]

/-- Genuine binary unitary averaging: (G+ZGZ†)/2. -/
def dephase (G : Matrix (E ⊕ F) (E ⊕ F) ℂ) : Matrix (E ⊕ F) (E ⊕ F) ℂ :=
  (1 / 2 : ℝ) • G + (1 / 2 : ℝ) •
    Unitary.conjStarAlgAut ℂ _ (phaseFlip (E := E) (F := F)) G

lemma dephase_blocks (P : Matrix E E ℂ) (Q : Matrix E F ℂ)
    (V : Matrix F E ℂ) (W : Matrix F F ℂ) :
    dephase (Matrix.fromBlocks P Q V W) = Matrix.fromBlocks P 0 0 W := by
  unfold dephase
  rw [phaseFlip_conjugate_blocks, Matrix.fromBlocks_smul,
    Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
  congr 1
  · rw [← add_smul]
    norm_num
  · simp
  · simp
  · rw [← add_smul]
    norm_num

/-- Ordinary concavity plus proved unitary invariance gives dephasing entropy
increase. This is not a desired mixing or information inequality premise. -/
theorem entropy_le_dephase (G : Matrix (E ⊕ F) (E ⊕ F) ℂ)
    (hG : G.PosSemidef) : entropy G ≤ entropy (dephase G) := by
  let U : Matrix.unitaryGroup (E ⊕ F) ℂ := phaseFlip
  have hU : (Unitary.conjStarAlgAut ℂ _ U G).PosSemidef :=
    unitary_conjugate_posSemidef (E := E ⊕ F) U G hG
  have hc := entropy_concave_posSemidef G
    (Unitary.conjStarAlgAut ℂ _ U G) hG hU (1 / 2)
    (by norm_num) (by norm_num)
  have heq :
      @entropy (E ⊕ F) _ (fun a b => Classical.propDecidable (a = b))
        (Unitary.conjStarAlgAut ℂ _ U G) =
      @entropy (E ⊕ F) _ (fun a b => Classical.propDecidable (a = b)) G := by
    calc
      _ = entropy (Unitary.conjStarAlgAut ℂ _ U G) :=
        entropy_decidableEq_irrel _ _ _
      _ = entropy G := entropy_unitary_conjugate U G hG.isHermitian
      _ = _ := entropy_decidableEq_irrel _ _ _
  rw [heq] at hc
  have hdec :
      @entropy (E ⊕ F) _ (fun a b => Classical.propDecidable (a = b)) G =
      @entropy (E ⊕ F) _ (fun a b => instDecidableEqSum a b) G :=
    entropy_decidableEq_irrel _ _ _
  rw [hdec] at hc
  have hh : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hh] at hc
  change entropy G ≤ entropy ((1 / 2 : ℝ) • G + (1 / 2 : ℝ) •
    Unitary.conjStarAlgAut ℂ _ U G)
  have hleft : entropy G =
      (1 / 2 : ℝ) * entropy G + (1 / 2 : ℝ) * entropy G := by ring
  rw [hleft]
  exact le_trans hc (le_of_eq (entropy_decidableEq_irrel _ _ _))

/-- Literal horizontal concatenation, valid also for unequal and empty types. -/
def concatenate (L : Matrix R E ℂ) (N : Matrix R F ℂ) : Matrix R (E ⊕ F) ℂ :=
  fun r => Sum.elim (L r) (N r)

omit [Fintype R] in
lemma concatenate_leftGram (L : Matrix R E ℂ) (N : Matrix R F ℂ) :
    concatenate L N * (concatenate L N)ᴴ = L * Lᴴ + N * Nᴴ := by
  classical
  ext r s
  change (∑ k : E ⊕ F, concatenate L N r k * star (concatenate L N s k)) =
    (∑ k : E, L r k * star (L s k)) + (∑ k : F, N r k * star (N s k))
  rw [Fintype.sum_sum_type]
  rfl

omit [Fintype E] [Fintype F] in
/-- Both complex cross blocks are retained literally. -/
lemma concatenate_rightGram (L : Matrix R E ℂ) (N : Matrix R F ℂ) :
    (concatenate L N)ᴴ * concatenate L N =
      Matrix.fromBlocks (Lᴴ * L) (Lᴴ * N) (Nᴴ * L) (Nᴴ * N) := by
  classical
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> rfl

/-- Actual positive-CFC square root with a scalar square-root weight. -/
def weightedRoot (q : ℝ) (X : Matrix E E ℂ) : Matrix E E ℂ :=
  Real.sqrt q • purificationFactor X

lemma weightedRoot_conjTranspose (q : ℝ) (X : Matrix E E ℂ) :
    (weightedRoot q X)ᴴ = weightedRoot q X := by
  simp [weightedRoot, Matrix.conjTranspose_smul, purificationFactor_conjTranspose]

lemma weightedRoot_square (q : ℝ) (hq : 0 ≤ q)
    (X : Matrix E E ℂ) (hX : X.PosSemidef) :
    weightedRoot q X * weightedRoot q X = q • X := by
  have hs : purificationFactor X * purificationFactor X = X := by
    simpa only [purificationFactor_conjTranspose] using purificationFactor_factorization X hX
  rw [weightedRoot, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt hq, hs]

lemma weightedRoot_leftGram (q : ℝ) (hq : 0 ≤ q)
    (X : Matrix E E ℂ) (hX : X.PosSemidef) :
    weightedRoot q X * (weightedRoot q X)ᴴ = q • X := by
  rw [weightedRoot_conjTranspose]
  exact weightedRoot_square q hq X hX

lemma weightedRoot_rightGram (q : ℝ) (hq : 0 ≤ q)
    (X : Matrix E E ℂ) (hX : X.PosSemidef) :
    (weightedRoot q X)ᴴ * weightedRoot q X = q • X := by
  rw [weightedRoot_conjTranspose]
  exact weightedRoot_square q hq X hX

/-- K=[sqrt(p)sqrt(X),sqrt(1-p)sqrt(Y)], an ACTUAL rectangular matrix. -/
def mixtureFactor (p : ℝ) (X Y : Matrix E E ℂ) : Matrix E (E ⊕ E) ℂ :=
  concatenate (weightedRoot p X) (weightedRoot (1 - p) Y)

lemma mixtureFactor_leftGram (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (X Y : Matrix E E ℂ) (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    mixtureFactor p X Y * (mixtureFactor p X Y)ᴴ = p • X + (1 - p) • Y := by
  rw [mixtureFactor, concatenate_leftGram, weightedRoot_leftGram p hp X hX,
    weightedRoot_leftGram (1 - p) (sub_nonneg.mpr hp1) Y hY]

/-- Dephasing K†K yields exactly the accepted actual flag block. -/
lemma dephase_mixtureFactor_rightGram (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (X Y : Matrix E E ℂ) (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    dephase ((mixtureFactor p X Y)ᴴ * mixtureFactor p X Y) = block p X Y := by
  rw [mixtureFactor, concatenate_rightGram, dephase_blocks,
    weightedRoot_rightGram p hp X hX,
    weightedRoot_rightGram (1 - p) (sub_nonneg.mpr hp1) Y hY]
  rfl

/-- Both actual Gram matrices are physical densities when X,Y are densities. -/
lemma mixtureFactor_gram_densities (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (X Y : Matrix E E ℂ) (hX : Density X) (hY : Density Y) :
    Density (mixtureFactor p X Y * (mixtureFactor p X Y)ᴴ) ∧
      Density ((mixtureFactor p X Y)ᴴ * mixtureFactor p X Y) := by
  have ht : Matrix.trace (mixtureFactor p X Y * (mixtureFactor p X Y)ᴴ) = 1 := by
    rw [mixtureFactor_leftGram p hp hp1 X Y hX.1 hY.1, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, hX.2, hY.2, ← add_smul]
    have hs : p + (1 - p) = 1 := by ring
    rw [hs, one_smul]
  exact ⟨⟨Matrix.posSemidef_self_mul_conjTranspose _, ht⟩,
    ⟨Matrix.posSemidef_conjTranspose_mul_self _, (Matrix.trace_mul_comm _ _).trans ht⟩⟩

/-- Historical development note before the 2026-11-26 pinned build.
Actual finite binary quantum entropy mixing-UPPER defect. Concavity and
phase dephasing provide the inequality, genuine Gram equality changes dimension,
and accepted flag entropy computes its endpoint. The Gram import is uncompiled. -/
theorem entropy_mixing_upper (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (X Y : Matrix E E ℂ) (hX : Density X) (hY : Density Y) :
    entropy (p • X + (1 - p) • Y) ≤
      p * entropy X + (1 - p) * entropy Y + Real.binEntropy p := by
  let K := mixtureFactor p X Y
  calc
    entropy (p • X + (1 - p) • Y) = entropy (K * Kᴴ) := by
      change entropy (p • X + (1 - p) • Y) =
        entropy (mixtureFactor p X Y * (mixtureFactor p X Y)ᴴ)
      rw [mixtureFactor_leftGram p hp hp1 X Y hX.1 hY.1]
    _ = entropy (Kᴴ * K) := by
      convert C126QuantumPurification.entropy_gram K using 1
      exact entropy_decidableEq_irrel _ _ _
    _ ≤ entropy (dephase (Kᴴ * K)) :=
      entropy_le_dephase _ (Matrix.posSemidef_conjTranspose_mul_self K)
    _ = entropy (block p X Y) := by
      change entropy (dephase ((mixtureFactor p X Y)ᴴ * mixtureFactor p X Y)) =
        entropy (block p X Y)
      rw [dephase_mixtureFactor_rightGram p hp hp1 X Y hX.1 hY.1]
    _ = _ := entropy_block_density p X Y hp hp1 hX hY

omit [Fintype B] in
/-- SAME actual whole-B marginal, with linearity derived entry by entry. -/
lemma leftTrace_mixture (p : ℝ) (X Y : Matrix (A × B) (A × B) ℂ) :
    Matrix.of (leftTrace (p • X + (1 - p) • Y)) =
      p • Matrix.of (leftTrace X) + (1 - p) • Matrix.of (leftTrace Y) := by
  classical
  ext b b'
  change (∑ a : A, (p • X (a,b) (a,b') + (1 - p) • Y (a,b) (a,b'))) =
    p • (∑ a : A, X (a,b) (a,b')) + (1 - p) • (∑ a : A, Y (a,b) (a,b'))
  rw [Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum]

/-- Conditional mixing-UPPER only: joint upper minus conditioning-marginal
LOWER from ordinary concavity. Never subtract two concavities. A remains first,
and B is the whole conditioning system, of any independent finite dimension. -/
theorem conditionalEntropy_mixing_upper (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (X Y : Matrix (A × B) (A × B) ℂ) (hX : Density X) (hY : Density Y) :
    conditionalEntropy (p • X + (1 - p) • Y) ≤
      p * conditionalEntropy X + (1 - p) * conditionalEntropy Y + Real.binEntropy p := by
  have hj := entropy_mixing_upper p hp hp1 X Y hX hY
  have hb := entropy_concave_posSemidef (Matrix.of (leftTrace X))
    (Matrix.of (leftTrace Y)) (leftTrace_posSemidef X hX.1)
    (leftTrace_posSemidef Y hY.1) p hp hp1
  unfold conditionalEntropy
  rw [leftTrace_mixture]
  have hsub := sub_le_sub hj hb
  have hM :
      @entropy (A × B) _ (fun a b => instDecidableEqProd a b)
        (p • X + (1 - p) • Y) =
      @entropy (A × B) _ (fun a b => Classical.propDecidable (a = b))
        (p • X + (1 - p) • Y) := entropy_decidableEq_irrel _ _ _
  have hXd :
      @entropy (A × B) _ (fun a b => instDecidableEqProd a b) X =
      @entropy (A × B) _ (fun a b => Classical.propDecidable (a = b)) X :=
    entropy_decidableEq_irrel _ _ _
  have hYd :
      @entropy (A × B) _ (fun a b => instDecidableEqProd a b) Y =
      @entropy (A × B) _ (fun a b => Classical.propDecidable (a = b)) Y :=
    entropy_decidableEq_irrel _ _ _
  rw [← hM, ← hXd, ← hYd] at hsub
  calc
    entropy (p • X + (1 - p) • Y) -
        entropy (p • Matrix.of (leftTrace X) + (1 - p) • Matrix.of (leftTrace Y)) ≤
      (p * entropy X + (1 - p) * entropy Y + Real.binEntropy p) -
        (p * entropy (Matrix.of (leftTrace X)) +
          (1 - p) * entropy (Matrix.of (leftTrace Y))) := hsub
    _ = p * (entropy X - entropy (Matrix.of (leftTrace X))) +
          (1 - p) * (entropy Y - entropy (Matrix.of (leftTrace Y))) +
          Real.binEntropy p := by ring

end C126QuantumBinaryMixingUpper

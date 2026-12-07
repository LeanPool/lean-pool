/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126FaithfulConditionalConcavityDraft

/-!
# Conditional entropy concavity at the singular boundary

In a fixed eigenbasis of a Hermitian matrix X, scalar continuity of
negMulLog yields continuity of its entropy along X + tI at t = 0.
The same epsilon is added to both joint states, and both whole-B
marginals acquire card(A) * epsilon I. Strict positivity follows, so
the homogeneous faithful theorem applies without trace normalization.
The limit is for entropy via negMulLog. Relative entropy and matrix
logarithm continuity at singular matrices are outside its scope.
-/

@[expose] public section

noncomputable section
open Matrix C126TypedCyclicDraft C126QuantumEntropy
open C126ModularHSCertificatesDraft C126FaithfulConditionalConcavityDraft
open scoped BigOperators ComplexOrder MatrixOrder Kronecker
open Filter Set
open scoped Topology
attribute [local instance] Classical.propDecidable

namespace C126SingularConditionalConcavityDraft

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]

omit [Fintype I] in
/-- A real scalar shift is literal addition to each real diagonal entry. -/
theorem realDiagonal_add_smul_one [DecidableEq I] (v : I → ℝ) (t : ℝ) :
    realDiagonal (fun i => v i + t) = realDiagonal v + t • (1 : Matrix I I ℂ) := by
  ext i j
  change (realDiagonal (fun k => v k + t)) i j =
    (realDiagonal v) i j + t • ((1 : Matrix I I ℂ) i j)
  by_cases hij : i = j
  · subst j
    simp [realDiagonal]
  · simp [realDiagonal, hij]

/-- A single fixed eigenbasis diagonalizes all scalar shifts of X.
No simultaneous diagonalization of different states is used. -/
theorem shifted_fixed_diagonalization [DecidableEq I]
    (X : Matrix I I ℂ) (hX : X.IsHermitian) (t : ℝ) :
    X + t • (1 : Matrix I I ℂ) =
      Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) hX.eigenvectorUnitary
        (realDiagonal (fun i => hX.eigenvalues i + t)) := by
  let φ := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) hX.eigenvectorUnitary
  have hspec : X = φ (realDiagonal hX.eigenvalues) := hX.spectral_theorem
  have hs : φ (t • (1 : Matrix I I ℂ)) = t • (1 : Matrix I I ℂ) := by
    change (hX.eigenvectorUnitary : Matrix I I ℂ) * (t • 1) *
      star (hX.eigenvectorUnitary : Matrix I I ℂ) = t • 1
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      ← Unitary.coe_star, Unitary.coe_mul_star_self]
  change X + t • (1 : Matrix I I ℂ) = φ _
  rw [realDiagonal_add_smul_one, map_add, hs, ← hspec]

/-- Exact finite formula for actual entropy of every scalar shift, including
the singular boundary t=0. The scalar function has 0 log 0=0. -/
theorem entropy_add_smul_one_eq [DecidableEq I]
    (X : Matrix I I ℂ) (hX : X.IsHermitian) (t : ℝ) :
    entropy (X + t • (1 : Matrix I I ℂ)) =
      ∑ i, Real.negMulLog (hX.eigenvalues i + t) := by
  rw [shifted_fixed_diagonalization X hX t, entropy_unitary_realDiagonal]

/-- Entropy is continuous along scalar shifts, by a fixed finite spectral
sum. This statement does not concern totalized relative entropy. -/
theorem continuous_entropy_add_smul_one [DecidableEq I]
    (X : Matrix I I ℂ) (hX : X.IsHermitian) :
    Continuous (fun t : ℝ => entropy (X + t • (1 : Matrix I I ℂ))) := by
  have he : (fun t : ℝ => entropy (X + t • (1 : Matrix I I ℂ))) =
      (fun t : ℝ => ∑ i, Real.negMulLog (hX.eigenvalues i + t)) := by
    funext t
    exact entropy_add_smul_one_eq X hX t
  rw [he]
  exact continuous_finsetSum Finset.univ fun i _ =>
    Real.continuous_negMulLog.comp (continuous_const.add continuous_id)

omit [Fintype B] in
/-- The actual whole-B marginal of a joint scalar shift acquires card(A)tI. -/
theorem leftTrace_add_smul_one [DecidableEq A] [DecidableEq B]
    (X : Matrix (A × B) (A × B) ℂ) (t : ℝ) :
    Matrix.of (leftTrace (X + t • (1 : Matrix (A × B) (A × B) ℂ))) =
      Matrix.of (leftTrace X) + ((Fintype.card A : ℝ) * t) • (1 : Matrix B B ℂ) := by
  ext b c
  change (∑ a : A, (X (a,b) (a,c) +
      t • (1 : Matrix (A × B) (A × B) ℂ) (a,b) (a,c))) =
    (∑ a : A, X (a,b) (a,c)) +
      ((Fintype.card A : ℝ) * t) • (1 : Matrix B B ℂ) b c
  by_cases hbc : b = c
  · subst c
    simp [Finset.sum_add_distrib, Algebra.smul_def]
  · simp [hbc, Prod.mk.injEq]

-- Equality-instance transport follows the already accepted conditional-range
-- join. It changes only an implementation argument of the same entropy.
private lemma entropy_decidableEq_irrel {J : Type} [Fintype J]
    (d₁ d₂ : DecidableEq J) (Z : Matrix J J ℂ) :
    @entropy J _ d₁ Z = @entropy J _ d₂ Z := by
  have hd : d₁ = d₂ := by
    funext i j
    exact Subsingleton.elim _ _
  cases hd
  rfl

/-- Continuity of the same conditional entropy uses the same literal marginal
and the exact card(A)t shift. No entropy identity is an input premise. -/
theorem continuous_conditionalEntropy_add_smul_one [DecidableEq A] [DecidableEq B]
    (X : Matrix (A × B) (A × B) ℂ) (hX : X.PosSemidef) :
    Continuous (fun t : ℝ =>
      conditionalEntropy (X + t • (1 : Matrix (A × B) (A × B) ℂ))) := by
  have hB := FlaggedBlockDraft.leftTrace_posSemidef X hX
  have hfirst := continuous_entropy_add_smul_one X hX.isHermitian
  have hsecond : Continuous (fun t : ℝ =>
      entropy (Matrix.of (leftTrace X) +
        ((Fintype.card A : ℝ) * t) • (1 : Matrix B B ℂ))) :=
    (continuous_entropy_add_smul_one (Matrix.of (leftTrace X)) hB.isHermitian).comp
      (continuous_const.mul continuous_id)
  have htotal : Continuous (fun t : ℝ =>
      entropy (X + t • (1 : Matrix (A × B) (A × B) ℂ)) -
      entropy (Matrix.of (leftTrace X) +
        ((Fintype.card A : ℝ) * t) • (1 : Matrix B B ℂ))) := hfirst.sub hsecond
  convert htotal using 1
  funext t
  simp only [conditionalEntropy, leftTrace_add_smul_one]
  congr 1 <;> apply entropy_decidableEq_irrel

omit [Fintype I] in
/-- Strict positivity of the regularization is derived from PSD X and t>0. -/
theorem add_smul_one_posDef [DecidableEq I]
    (X : Matrix I I ℂ) (hX : X.PosSemidef) (t : ℝ) (ht : 0 < t) :
    (X + t • (1 : Matrix I I ℂ)).PosDef := by
  exact Matrix.PosDef.posSemidef_add hX (Matrix.PosDef.one.smul ht)

omit [Fintype I] in
/-- Equal scalar regularizers commute with the binary probability mixture. -/
theorem binary_regularization_mix [DecidableEq I]
    (X Y : Matrix I I ℂ) (p t : ℝ) :
    p • (X + t • (1 : Matrix I I ℂ)) +
        (1-p) • (Y + t • (1 : Matrix I I ℂ)) =
      (p • X + (1-p) • Y) + t • (1 : Matrix I I ℂ) := by
  have hc : p*t + (1-p)*t = t := by ring
  calc
    _ = (p • X + (1-p) • Y) +
        (p*t + (1-p)*t) • (1 : Matrix I I ℂ) := by
      simp only [smul_add, smul_smul, add_smul]
      abel
    _ = _ := by rw [hc]

/-- Actual binary conditional entropy concavity on the whole PSD cone,
including singular, noncommuting inputs and both endpoint weights.
Strict positivity and all limit data are derived; no desired inequality,
data-processing statement, SSA, AFW, or continuity premise is assumed. -/
theorem conditional_concave_posSemidef [Nonempty A]
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (X Y : Matrix (A × B) (A × B) ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    p * conditionalEntropy X + (1-p) * conditionalEntropy Y ≤
      conditionalEntropy (p • X + (1-p) • Y) := by
  classical
  by_cases hp0 : p = 0
  · subst p
    simp
  by_cases hpone : p = 1
  · subst p
    simp
  have hpl : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
  have hpu : p < 1 := lt_of_le_of_ne hp1 hpone
  let M := p • X + (1-p) • Y
  have hM : M.PosSemidef := (hX.smul hp).add (hY.smul (sub_nonneg.mpr hp1))
  have hXlim : Tendsto
      (fun t : ℝ => conditionalEntropy (X + t • (1 : Matrix (A × B) (A × B) ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (conditionalEntropy X)) := by
    simpa using ((continuous_conditionalEntropy_add_smul_one X hX).continuousAt
      (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hYlim : Tendsto
      (fun t : ℝ => conditionalEntropy (Y + t • (1 : Matrix (A × B) (A × B) ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (conditionalEntropy Y)) := by
    simpa using ((continuous_conditionalEntropy_add_smul_one Y hY).continuousAt
      (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hMlim : Tendsto
      (fun t : ℝ => conditionalEntropy (M + t • (1 : Matrix (A × B) (A × B) ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (conditionalEntropy M)) := by
    simpa using ((continuous_conditionalEntropy_add_smul_one M hM).continuousAt
      (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto
    ((tendsto_const_nhds.mul hXlim).add (tendsto_const_nhds.mul hYlim)) hMlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  let q : Fin 2 → ℝ := ![p, 1-p]
  let Ri : Fin 2 → Matrix (A × B) (A × B) ℂ :=
    ![X + t • 1, Y + t • 1]
  have hq : ∀ i, 0 < q i := by
    intro i
    fin_cases i <;> simp [q, hpl, sub_pos.mpr hpu]
  have hRi : ∀ i, (Ri i).PosDef := by
    intro i
    fin_cases i
    · simpa [Ri] using add_smul_one_posDef X hX t ht0
    · simpa [Ri] using add_smul_one_posDef Y hY t ht0
  have hi : p * conditionalEntropy (X + t • 1) +
      (1-p) * conditionalEntropy (Y + t • 1) ≤
      conditionalEntropy (p • (X + t • 1) + (1-p) • (Y + t • 1)) := by
    simpa [weighted, Fin.sum_univ_two, q, Ri] using
      faithful_conditional_weighted q Ri hq hRi
  simpa only [binary_regularization_mix, M] using hi

/-- Density specialization with exactly arbitrary finite PSD trace-one joint
states. Trace one derives the needed nonempty target factor. -/
theorem conditional_concave_density
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (X Y : Matrix (A × B) (A × B) ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (htX : Matrix.trace X = 1) (_htY : Matrix.trace Y = 1) :
    p * conditionalEntropy X + (1-p) * conditionalEntropy Y ≤
      conditionalEntropy (p • X + (1-p) • Y) := by
  classical
  let : Nonempty A := Fintype.card_pos_iff.mp
    (C126QuantumEntropy.SubadditivityDraft.density_marginal_dimensions_pos X htX).1
  exact conditional_concave_posSemidef p hp hp1 X Y hX hY


end C126SingularConditionalConcavityDraft

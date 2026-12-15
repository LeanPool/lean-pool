/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.SparseDeterminants
public import LeanPool.WeightedClockIdentifiability.TripleDeterminants
public import LeanPool.WeightedClockIdentifiability.SupportSeparation
public import LeanPool.WeightedClockIdentifiability.TwoPortForests

/-!
Exact DRE11 prescribed-support join. Observations are actual diagonal-update
determinants on the five controls. The polynomial representation on all 14
nonempty supports is proved here, and is not an assumption of uniqueness.
The input matrices remain arbitrary real transfer matrices. The further
identification of these matrices with full finite-state Markov observations,
and physical positivity of Green principal minors, remains an external bridge.
-/

@[expose] public section

namespace CXS6106n.ForestObservations29
open Matrix
open CXS6106n.SupportSeparation
open CXS6106n.TwoPortForests

noncomputable section

/-- The diagonal increment associated with the selected observation support. -/
def increment (F : Finset (Fin 5)) (d : ℝ) : Fin 5 → ℝ :=
  fun i => if i ∈ F then d else 0

/-- The determinant of the model matrix after inserting the observation increment. -/
def actualDet (X : Matrix (Fin 5) (Fin 5) ℝ) (F : Finset (Fin 5)) (d : ℝ) : ℝ :=
  (1 + diagonal (increment F d) * X).det

/-- On supports of size at most three this is their principal determinant.
The values on larger supports are unused in the exact29 experiment. The
ordered sums select each pair/triple once, without assuming symmetry. -/
def coefficient (X : Matrix (Fin 5) (Fin 5) ℝ) (F : Finset (Fin 5)) : ℝ :=
  if F = ∅ then 1
  else if F.card = 1 then ∑ e ∈ F, X e e
  else if F.card = 2 then ∑ e ∈ F, ∑ f ∈ F,
    if e < f then TripleDeterminants.principal2 X e f else 0
  else if F.card = 3 then ∑ e ∈ F, ∑ f ∈ F, ∑ g ∈ F,
    if e < f ∧ f < g then TripleDeterminants.principal3 X e f g else 0
  else 0

theorem actualDet_empty (X : Matrix (Fin 5) (Fin 5) ℝ) (d : ℝ) :
    actualDet X ∅ d = 1 := by
  have hi : increment ∅ d = 0 := by ext i; simp [increment]
  simp [actualDet, hi]

theorem powerset_single (e : Fin 5) : ({e} : Finset (Fin 5)).powerset = {∅,{e}} := by
  ext S
  simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
  exact Finset.subset_singleton_iff

theorem actualDet_single (X : Matrix (Fin 5) (Fin 5) ℝ) (e : Fin 5) (d : ℝ) :
    actualDet X {e} d = 1 + d * X e e := by
  have hi : increment {e} d = SparseDeterminants.singletonIncrement e d := by
    ext i
    simp [increment, SparseDeterminants.singletonIncrement]
  simpa only [actualDet, hi] using SparseDeterminants.singleton_det X e d

theorem actualDet_pair (X : Matrix (Fin 5) (Fin 5) ℝ) (e f : Fin 5)
    (hef : e ≠ f) (d : ℝ) :
    actualDet X {e,f} d = 1 + d * (X e e + X f f) +
      d ^ 2 * TripleDeterminants.principal2 X e f := by
  have hi : increment {e,f} d = SparseDeterminants.pairIncrement e f d := by
    ext i
    simp [increment, SparseDeterminants.pairIncrement]
  simpa only [actualDet, hi, TripleDeterminants.principal2] using
    SparseDeterminants.pair_det X e f hef d

theorem actualDet_triple (X : Matrix (Fin 5) (Fin 5) ℝ) (e f g : Fin 5)
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) (d : ℝ) :
    actualDet X {e,f,g} d = 1 + d * (X e e + X f f + X g g) +
      d ^ 2 * (TripleDeterminants.principal2 X e f + TripleDeterminants.principal2 X e g +
        TripleDeterminants.principal2 X f g) +
      d ^ 3 * TripleDeterminants.principal3 X e f g := by
  have hi : increment {e,f,g} d = TripleDeterminants.tripleIncrement e f g d := by
    ext i
    simp [increment, TripleDeterminants.tripleIncrement]
  simpa only [actualDet, hi] using TripleDeterminants.triple_det X e f g hef heg hfg d

private theorem actualDet_polynomial_pair_02 (X : Matrix (Fin 5) (Fin 5) ℝ) (d : ℝ) :
    actualDet X {0, 2} d = supportPolynomial (coefficient X) {0, 2} d := by
  rw [actualDet_pair X 0 2 (by decide)]
  simp (disch := decide) [supportPolynomial, coefficient, Finset.powerset_insert,
    powerset_single, Finset.sum_insert]
  ring

private theorem actualDet_polynomial_pair_03 (X : Matrix (Fin 5) (Fin 5) ℝ) (d : ℝ) :
    actualDet X {0, 3} d = supportPolynomial (coefficient X) {0, 3} d := by
  rw [actualDet_pair X 0 3 (by decide)]
  simp (disch := decide) [supportPolynomial, coefficient, Finset.powerset_insert,
    powerset_single, Finset.sum_insert]
  ring

private theorem actualDet_polynomial_pair_04 (X : Matrix (Fin 5) (Fin 5) ℝ) (d : ℝ) :
    actualDet X {0, 4} d = supportPolynomial (coefficient X) {0, 4} d := by
  rw [actualDet_pair X 0 4 (by decide)]
  simp (disch := decide) [supportPolynomial, coefficient, Finset.powerset_insert,
    powerset_single, Finset.sum_insert]
  ring

private theorem actualDet_polynomial_pair_12 (X : Matrix (Fin 5) (Fin 5) ℝ) (d : ℝ) :
    actualDet X {1, 2} d = supportPolynomial (coefficient X) {1, 2} d := by
  rw [actualDet_pair X 1 2 (by decide)]
  simp (disch := decide) [supportPolynomial, coefficient, Finset.powerset_insert,
    powerset_single, Finset.sum_insert]
  ring

private theorem actualDet_polynomial_pair_13 (X : Matrix (Fin 5) (Fin 5) ℝ) (d : ℝ) :
    actualDet X {1, 3} d = supportPolynomial (coefficient X) {1, 3} d := by
  rw [actualDet_pair X 1 3 (by decide)]
  simp (disch := decide) [supportPolynomial, coefficient, Finset.powerset_insert,
    powerset_single, Finset.sum_insert]
  ring

private theorem actualDet_polynomial_pair_14 (X : Matrix (Fin 5) (Fin 5) ℝ) (d : ℝ) :
    actualDet X {1, 4} d = supportPolynomial (coefficient X) {1, 4} d := by
  rw [actualDet_pair X 1 4 (by decide)]
  simp (disch := decide) [supportPolynomial, coefficient, Finset.powerset_insert,
    powerset_single, Finset.sum_insert]
  ring

private theorem actualDet_polynomial_pair_34 (X : Matrix (Fin 5) (Fin 5) ℝ) (d : ℝ) :
    actualDet X {3, 4} d = supportPolynomial (coefficient X) {3, 4} d := by
  rw [actualDet_pair X 3 4 (by decide)]
  simp (disch := decide) [supportPolynomial, coefficient, Finset.powerset_insert,
    powerset_single, Finset.sum_insert]
  ring

private theorem actualDet_polynomial_triple_034 (X : Matrix (Fin 5) (Fin 5) ℝ) (d : ℝ) :
    actualDet X {0, 3, 4} d = supportPolynomial (coefficient X) {0, 3, 4} d := by
  rw [actualDet_triple X 0 3 4 (by decide) (by decide) (by decide)]
  simp (disch := decide) [supportPolynomial, coefficient, Finset.powerset_insert,
    powerset_single, Finset.sum_insert]
  ring

private theorem actualDet_polynomial_triple_134 (X : Matrix (Fin 5) (Fin 5) ℝ) (d : ℝ) :
    actualDet X {1, 3, 4} d = supportPolynomial (coefficient X) {1, 3, 4} d := by
  rw [actualDet_triple X 1 3 4 (by decide) (by decide) (by decide)]
  simp (disch := decide) [supportPolynomial, coefficient, Finset.powerset_insert,
    powerset_single, Finset.sum_insert]
  ring

theorem actualDet_polynomial (X : Matrix (Fin 5) (Fin 5) ℝ)
    (F : Finset (Fin 5)) (hF : F ∈ family29) (d : ℝ) :
    actualDet X F d = supportPolynomial (coefficient X) F d := by
  simp only [family29, Finset.mem_insert, Finset.mem_singleton] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [actualDet_empty, supportPolynomial, coefficient]
  · rw [actualDet_single]
    simp [supportPolynomial, coefficient, powerset_single]
    ring
  · rw [actualDet_single]
    simp [supportPolynomial, coefficient, powerset_single]
    ring
  · rw [actualDet_single]
    simp [supportPolynomial, coefficient, powerset_single]
    ring
  · rw [actualDet_single]
    simp [supportPolynomial, coefficient, powerset_single]
    ring
  · rw [actualDet_single]
    simp [supportPolynomial, coefficient, powerset_single]
    ring
  · exact actualDet_polynomial_pair_02 X d
  · exact actualDet_polynomial_pair_03 X d
  · exact actualDet_polynomial_pair_04 X d
  · exact actualDet_polynomial_pair_12 X d
  · exact actualDet_polynomial_pair_13 X d
  · exact actualDet_polynomial_pair_14 X d
  · exact actualDet_polynomial_pair_34 X d
  · exact actualDet_polynomial_triple_034 X d
  · exact actualDet_polynomial_triple_134 X d

/-- This contract is given by the actual finite matrix determinants. -/
structure ValidActualTable (r1 r2 : Finset (Fin 5) → ℝ)
    (A B : Matrix (Fin 5) (Fin 5) ℝ) : Prop where
  den1 : ∀ F ∈ family29, F ≠ ∅ → actualDet A F 1 ≠ 0
  den2 : ∀ F ∈ family29, F ≠ ∅ → actualDet A F 2 ≠ 0
  obs1 : ∀ F ∈ family29, F ≠ ∅ → actualDet B F 1 / actualDet A F 1 = r1 F
  obs2 : ∀ F ∈ family29, F ≠ ∅ → actualDet B F 2 / actualDet A F 2 = r2 F

theorem valid_scalar (r1 r2 : Finset (Fin 5) → ℝ)
    (A B : Matrix (Fin 5) (Fin 5) ℝ) (h : ValidActualTable r1 r2 A B) :
    ValidTable family29 r1 r2 (coefficient A) (coefficient B) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [coefficient]
  · simp [coefficient]
  · intro F hf hn
    rw [← actualDet_polynomial A F hf]
    exact h.den1 F hf hn
  · intro F hf hn
    rw [← actualDet_polynomial A F hf]
    exact h.den2 F hf hn
  · intro F hf hn
    unfold response
    rw [← actualDet_polynomial A F hf, ← actualDet_polynomial B F hf]
    exact h.obs1 F hf hn
  · intro F hf hn
    unfold response
    rw [← actualDet_polynomial A F hf, ← actualDet_polynomial B F hf]
    exact h.obs2 F hf hn

theorem numerator_coefficients_unique (r1 r2 : Finset (Fin 5) → ℝ)
    (hgap : ∀ F ∈ family29, F ≠ ∅ → r1 F ≠ r2 F)
    (A B A' B' : Matrix (Fin 5) (Fin 5) ℝ)
    (h : ValidActualTable r1 r2 A B) (h' : ValidActualTable r1 r2 A' B') :
    ∀ F ∈ family29, coefficient B' F = coefficient B F := by
  intro F hf
  exact (table_unique family29 family29_downward r1 r2 hgap _ _ _ _
    (valid_scalar r1 r2 A B h) (valid_scalar r1 r2 A' B' h') F hf).2

theorem coefficient02 (r : Rates ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    coefficient (transfer r T) {0,2} = beta02 r T := by
  norm_num [coefficient, beta02, block2, TripleDeterminants.principal2,
    Matrix.det_fin_two, Matrix.submatrix]

theorem coefficient12 (r : Rates ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    coefficient (transfer r T) {1,2} = beta12 r T := by
  norm_num [coefficient, beta12, block2, TripleDeterminants.principal2,
    Matrix.det_fin_two, Matrix.submatrix]

theorem coefficient034 (r : Rates ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    coefficient (transfer r T) {0,3,4} = beta034 r T := by
  norm_num [coefficient, beta034, block3, TripleDeterminants.principal3]

theorem coefficient134 (r : Rates ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    coefficient (transfer r T) {1,3,4} = beta134 r T := by
  norm_num [coefficient, beta134, block3, TripleDeterminants.principal3]

/-- The full prescribed 29 determinant observations determine the direct rate
ratio for every competitor satisfying its own transfer and positivity premises.
Both Green blocks are arbitrary and may arise from different exterior models.
The denominator transfer matrices A,A' are completely unrelated. -/
theorem actual29_identifies_direct_ratio (r1 r2 : Finset (Fin 5) → ℝ)
    (hgap : ∀ F ∈ family29, F ≠ ∅ → r1 F ≠ r2 F)
    (r r' : Rates ℝ) (T T' : Matrix (Fin 3) (Fin 3) ℝ)
    (hp : Positive r T) (hp' : Positive r' T')
    (A A' : Matrix (Fin 5) (Fin 5) ℝ)
    (h : ValidActualTable r1 r2 A (transfer r T))
    (h' : ValidActualTable r1 r2 A' (transfer r' T')) :
    rateRatio r' = rateRatio r := by
  have hc := numerator_coefficients_unique r1 r2 hgap _ _ _ _ h h'
  have h02 : beta02 r' T' = beta02 r T := by
    simpa only [coefficient02] using hc {0,2} (by simp [family29])
  have h12 : beta12 r' T' = beta12 r T := by
    simpa only [coefficient12] using hc {1,2} (by simp [family29])
  have h034 : beta034 r' T' = beta034 r T := by
    simpa only [coefficient034] using hc {0,3,4} (by simp [family29])
  have h134 : beta134 r' T' = beta134 r T := by
    simpa only [coefficient134] using hc {1,3,4} (by simp [family29])
  rw [← forest_ratio_eq_direct r' T' hp', ← forest_ratio_eq_direct r T hp]
  simp only [forestRatio, h02, h12, h034, h134]

theorem actual29_identifies_affinity (r1 r2 : Finset (Fin 5) → ℝ)
    (hgap : ∀ F ∈ family29, F ≠ ∅ → r1 F ≠ r2 F)
    (r r' : Rates ℝ) (T T' : Matrix (Fin 3) (Fin 3) ℝ)
    (hp : Positive r T) (hp' : Positive r' T')
    (A A' : Matrix (Fin 5) (Fin 5) ℝ)
    (h : ValidActualTable r1 r2 A (transfer r T))
    (h' : ValidActualTable r1 r2 A' (transfer r' T')) :
    triangleAffinity r' = triangleAffinity r := by
  rw [triangle_affinity_eq_log_forest r' T' hp', triangle_affinity_eq_log_forest r T hp,
    forest_ratio_eq_direct r' T' hp', forest_ratio_eq_direct r T hp,
    actual29_identifies_direct_ratio r1 r2 hgap r r' T T' hp hp' A A' h h']

end
end CXS6106n.ForestObservations29

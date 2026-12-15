/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.OrderedCongruence
public import LeanPool.C149.C149.ProfileDensity

/-!
The target is source DRE26 equation (7), using x = log(M / epsilon). This retains
the actual finite support projection and avoids introducing a separate
improper d-epsilon/epsilon integral framework.
-/

@[expose] public section



noncomputable section
open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators

namespace C149.InverseDualLayer

open C149.InverseDualQR C149.ProfileIntegral
open C003B.PositiveTrace
variable {n : ℕ}

/-- Real diagonal weights of the signal matrix in the unitary basis. -/
def unitaryWeights
    (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (i : Fin (n + 1)) : ℝ :=
  (((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᴴ * R *
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) i i).re

/-- Signal mass in the unitary image of the spectral cutoff projection. -/
def unitaryCutoffMass (lam : Fin (n + 1) → ℝ)
    (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (eps : ℝ) : ℝ :=
  rTr (R * ((U : Matrix _ _ ℂ) * cutoffProjection lam eps * (U : Matrix _ _ ℂ)ᴴ))

/-- Actual inverse-dual range-projection mass at a real threshold. -/
def inverseDualCutoffMass (lam : Fin (n + 1) → ℝ)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (eps : ℝ) : ℝ :=
  rTr (R * C149.SpectralGapConcrete.gramSupportProjection
    ((Vᴴ)⁻¹ * ((E : Matrix _ _ ℂ) * cutoffProjection lam eps * (E : Matrix _ _ ℂ)ᴴ)))

/-- Inverse-dual cutoff mass evaluated at the exponential layer threshold. -/
def inverseDualLayer (lam : Fin (n + 1) → ℝ)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (M x : ℝ) : ℝ :=
  inverseDualCutoffMass lam E V R (M * Real.exp (-x))

lemma unitaryWeights_nonneg
    (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hR : R.PosSemidef) :
    ∀ i, 0 ≤ unitaryWeights U R i := by
  intro i
  have hW := hR.conjTranspose_mul_mul_same (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
  exact (Complex.nonneg_iff.mp (hW.diag_nonneg (i := i))).1

lemma unitaryWeights_sum
    (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hTr : rTr R = 1) :
    ∑ i, unitaryWeights U R i = 1 := by
  let u : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := U
  have hU : u * uᴴ = 1 := Unitary.coe_mul_star_self U
  calc
    (∑ i, unitaryWeights U R i) = (Matrix.trace (uᴴ * R * u)).re := by
      simp only [unitaryWeights, Matrix.trace, Matrix.diag, Complex.re_sum, u]
    _ = rTr R := by rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]; rfl
    _ = 1 := hTr

lemma rTr_mul_unitary_diagonal
    (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (d : Fin (n + 1) → ℝ) :
    rTr (R * ((U : Matrix _ _ ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) *
      (U : Matrix _ _ ℂ)ᴴ)) = ∑ i, unitaryWeights U R i * d i := by
  unfold rTr
  rw [trace_mul_conj_diagonal]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, unitaryWeights]

lemma unitaryCutoffMass_eq_weighted
    (lam : Fin (n + 1) → ℝ)
    (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (M : ℝ) (hM : 0 < M) (x : ℝ) :
    unitaryCutoffMass lam U R (M * Real.exp (-x)) =
      weightedLowProfile (fun i => lam i / M) (unitaryWeights U R) x := by
  unfold unitaryCutoffMass cutoffProjection rTr
  rw [trace_mul_conj_diagonal]
  simp only [Complex.re_sum, weightedLowProfile, scalarLowProfile]
  apply Finset.sum_congr rfl
  intro i _
  have hiff : lam i / M ≤ Real.exp (-x) ↔ lam i ≤ M * Real.exp (-x) := by
    rw [div_le_iff₀ hM, mul_comm]
  by_cases hi : lam i / M ≤ Real.exp (-x)
  · simp only [hi, hiff.mp hi, ite_true, mul_one, unitaryWeights]
  · have hi' : ¬lam i ≤ M * Real.exp (-x) := fun h => hi (hiff.mpr h)
    simp only [hi, hi', ite_false, mul_zero, Complex.zero_re]

/-- Exact ceiling-scaled finite layer identity. The reference is not required
to have trace one, and M may strictly exceed its top eigenvalue. -/
theorem unitary_layer_identity
    (lam : Fin (n + 1) → ℝ) (hlam : ∀ i, 0 < lam i)
    (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hTr : rTr R = 1)
    (M : ℝ) (hM : 0 < M) (hceil : ∀ i, lam i ≤ M) :
    -Real.log M +
      (∫ x in Ici (0 : ℝ), unitaryCutoffMass lam U R (M * Real.exp (-x))) =
      -rTr (R * ((U : Matrix _ _ ℂ) *
        Matrix.diagonal (fun i => (Real.log (lam i) : ℂ)) * (U : Matrix _ _ ℂ)ᴴ)) := by
  have hp : ∀ i, 0 < lam i / M := fun i => div_pos (hlam i) hM
  have hp1 : ∀ i, lam i / M ≤ 1 := fun i => (div_le_one hM).mpr (hceil i)
  have hpoint : (fun x => unitaryCutoffMass lam U R (M * Real.exp (-x))) =
      weightedLowProfile (fun i => lam i / M) (unitaryWeights U R) := by
    funext x
    exact unitaryCutoffMass_eq_weighted lam U R M hM x
  rw [hpoint, weightedLowProfile_integral _ _ hp hp1, rTr_mul_unitary_diagonal]
  have hlog (i : Fin (n + 1)) :
      -Real.log (lam i / M) = -Real.log (lam i) + Real.log M := by
    rw [Real.log_div (hlam i).ne' hM.ne']
    ring
  simp_rw [hlog, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, unitaryWeights_sum U R hTr]
  simp only [one_mul, mul_neg, Finset.sum_neg_distrib]
  ring

lemma rTr_real_smul (c : ℝ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    rTr (c • X) = c * rTr X := by
  simp [rTr, Matrix.trace_smul]

/-- Source equation (7), in the equivalent x=log(M/epsilon) variable.
R is an actual PSD trace-one density, singular R is permitted, and the
integrand uses the actual inverse-dual support projection at every cutoff.
The same constructed U and its all-threshold identity remain explicit. -/
theorem inverse_dual_crossEntropy_bound
    (lam : Fin (n + 1) → ℝ) (hlam : ∀ i, 0 < lam i) (hmono : Monotone lam)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hV : IsUnit V) (hR : R.PosSemidef) (hTr : rTr R = 1)
    (alpha beta : ℝ) (halpha : 0 < alpha) (hbeta : 0 < beta)
    (hlo : alpha • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ≤ Vᴴ * V)
    (hhi : Vᴴ * V ≤ beta • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
    (M : ℝ) (hM : 0 < M) (hceil : ∀ i, lam i ≤ M) :
    ∃ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
      (∀ eps : ℝ,
        C149.SpectralGapConcrete.gramSupportProjection
          ((Vᴴ)⁻¹ * ((E : Matrix _ _ ℂ) * cutoffProjection lam eps * (E : Matrix _ _ ℂ)ᴴ)) =
          (U : Matrix _ _ ℂ) * cutoffProjection lam eps * (U : Matrix _ _ ℂ)ᴴ) ∧
      IntegrableOn (inverseDualLayer lam E V R M) (Ici (0 : ℝ)) ∧
      (∀ x : ℝ, 0 ≤ inverseDualLayer lam E V R M x ∧
        inverseDualLayer lam E V R M x ≤ 1) ∧
      matrixCrossEntropy
          (V * (E : Matrix _ _ ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)) *
            (E : Matrix _ _ ℂ)ᴴ * Vᴴ) R ≤
        -Real.log M + (∫ x in Ici (0 : ℝ), inverseDualLayer lam E V R M x) +
          Real.log (1 / alpha) := by
  obtain ⟨U, hflags, _, _, hloglo, _⟩ :=
    C149.OrderedCongruence.ordered_dual_flags_log_sandwich
      lam hlam hmono E V hV alpha beta halpha hbeta hlo hhi
  let T := V * (E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
    Matrix.diagonal (fun i => (lam i : ℂ)) * (E : Matrix _ _ ℂ)ᴴ * Vᴴ
  let logB := (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
    Matrix.diagonal (fun i => (Real.log (lam i) : ℂ)) * (U : Matrix _ _ ℂ)ᴴ
  have hloglo' : logB + Real.log alpha • (1 : Matrix _ _ ℂ) ≤ CFC.log T := hloglo
  have hpoint (x : ℝ) : inverseDualLayer lam E V R M x =
      unitaryCutoffMass lam U R (M * Real.exp (-x)) := by
    unfold inverseDualLayer inverseDualCutoffMass unitaryCutoffMass
    rw [hflags]
  have hweighted : inverseDualLayer lam E V R M =
      weightedLowProfile (fun i => lam i / M) (unitaryWeights U R) := by
    funext x
    rw [hpoint, unitaryCutoffMass_eq_weighted lam U R M hM]
  have hp : ∀ i, 0 < lam i / M := fun i => div_pos (hlam i) hM
  have hp1 : ∀ i, lam i / M ≤ 1 := fun i => (div_le_one hM).mpr (hceil i)
  have hInt : IntegrableOn (inverseDualLayer lam E V R M) (Ici (0 : ℝ)) := by
    rw [hweighted]
    exact weightedLowProfile_integrableOn _ _ hp hp1
  have hRange (x : ℝ) : 0 ≤ inverseDualLayer lam E V R M x ∧
      inverseDualLayer lam E V R M x ≤ 1 := by
    rw [hweighted]
    exact weightedLowProfile_zero_one _ _ (unitaryWeights_nonneg U R hR)
      (unitaryWeights_sum U R hTr) x
  have hLayer : -Real.log M + (∫ x in Ici (0 : ℝ), inverseDualLayer lam E V R M x) =
      -rTr (R * logB) := by
    have hf := funext hpoint
    rw [hf]
    exact unitary_layer_identity lam hlam U R hTr M hM hceil
  have hpTrace := C003B.PositiveTrace.trace_mul_nonneg hR (Matrix.le_iff.mp hloglo')
  have hpair : rTr (R * (logB + Real.log alpha • (1 : Matrix _ _ ℂ))) ≤
      rTr (R * CFC.log T) := by
    simpa only [Matrix.mul_sub, rTr_sub, sub_nonneg] using hpTrace
  simp only [Matrix.mul_add, Matrix.mul_smul, rTr_add,
    rTr_real_smul, hTr, mul_one] at hpair
  refine ⟨U, hflags, hInt, hRange, ?_⟩
  change -rTr (R * CFC.log T) ≤ _
  rw [hLayer]
  simp only [one_div, Real.log_inv]
  linarith


end C149.InverseDualLayer

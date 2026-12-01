/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.CQLossIntegral

/-! Binary pure-CQ Umegaki loss and its integral and resolvent comparisons. -/

@[expose] public section


noncomputable section
open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker Interval Matrix.Norms.L2Operator
namespace C149.PhysicalHS
open C003B C003B.ArithmeticResolvent C003B.UmegakiHessian
variable {k : Type*} [Fintype k] [DecidableEq k]

omit [Fintype k] [DecidableEq k] in
lemma reference_sub (A₁ B₁ A₀ B₀ : Matrix k k ℂ) :
    reference (A₁-A₀) (B₁-B₀) = reference A₁ B₁ - reference A₀ B₀ := by
  ext i j
  cases i <;> cases j <;> simp [reference]

omit [Fintype k] [DecidableEq k] in
lemma reference_affinePath (A₀ B₀ A₁ B₁ : Matrix k k ℂ) (s : ℝ) :
    reference (affinePath A₀ (A₁-A₀) s) (affinePath B₀ (B₁-B₀) s) =
      affinePath (reference A₀ B₀) (reference A₁ B₁-reference A₀ B₀) s := by
  ext i j
  cases i <;> cases j <;> simp [reference, affinePath]

omit [DecidableEq k] in
lemma cq_affinePath (V A B : Matrix (Q k) (Q k) ℂ) (s : ℝ) :
    V * affinePath A (B-A) s * Vᴴ =
      affinePath (V*A*Vᴴ) (V*B*Vᴴ-V*A*Vᴴ) s := by
  simp only [affinePath, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]

omit [DecidableEq k] in
lemma trace_fromBlocks (A B C D : Matrix k k ℂ) :
    Matrix.trace (fromBlocks A B C D) = Matrix.trace A + Matrix.trace D := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type,
    fromBlocks_apply₁₁, fromBlocks_apply₂₂]

/-- Trace preservation proved from the literal two pure unit output vectors,
for every pinched matrix, including unequal-trace endpoint differences. -/
theorem cq_pinched_trace (A B : Matrix k k ℂ) {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) :
    Matrix.trace (cqVectors v*reference A B*(cqVectors v)ᴴ) = Matrix.trace (reference A B) := by
  have hv2 : v^2 ≤ 1 := by nlinarith
  rw [cq_congruence_reference A B v hv2, trace_fromBlocks]
  simp only [Matrix.trace_add, Matrix.trace_smul, reference, trace_fromBlocks]
  rw [add_assoc, ← add_smul, show v^2+(1-v^2) = (1:ℝ) by ring, one_smul]

/-- All scalar curvature integrands used for the entropy comparison are
continuous on the whole faithful endpoint segment, hence interval integrable. -/
lemma weighted_pathSecond_integrable {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (hA : A.PosDef) (hB : B.PosDef) :
    IntervalIntegrable (fun s => (1-s) * pathSecond A (B-A) s) volume 0 1 := by
  have hc : ContinuousOn (pathSecond A (B-A)) (Set.uIcc (0 : ℝ) 1) := by
    intro s hs
    exact (continuousAt_pathSecond A (B-A) s (affinePath_posDef A B hA hB s
      (by simpa only [Set.uIcc_of_le zero_le_one] using hs))).continuousWithinAt
  have hweight : ContinuousOn (fun s : ℝ => 1 - s) (Set.uIcc (0 : ℝ) 1) := by fun_prop
  exact (hweight.mul hc).intervalIntegrable

/-- Pointwise comparison of the genuine entropy second derivatives on the
input segment and on its two literal pure-CQ output segments. -/
theorem cq_pathSecond_loss_comparison {A₀ B₀ A₁ B₁ : Matrix k k ℂ}
    (hA₀ : A₀.PosDef) (hB₀ : B₀.PosDef) (hA₁ : A₁.PosDef) (hB₁ : B₁.PosDef)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    {c v : ℝ} (hc : 0 < c) (hcv : c ≤ v) (hv : v < 1) :
    (c^2*(1-v^2)/(v^2*(1-c^2))) *
      (pathSecond (reference A₀ B₀) (reference A₁ B₁-reference A₀ B₀) s -
       pathSecond (cqVectors v*reference A₀ B₀*(cqVectors v)ᴴ)
        (cqVectors v*reference A₁ B₁*(cqVectors v)ᴴ-
          cqVectors v*reference A₀ B₀*(cqVectors v)ᴴ) s) ≤
      pathSecond (reference A₀ B₀) (reference A₁ B₁-reference A₀ B₀) s -
       pathSecond (cqVectors c*reference A₀ B₀*(cqVectors c)ᴴ)
        (cqVectors c*reference A₁ B₁*(cqVectors c)ᴴ-
          cqVectors c*reference A₀ B₀*(cqVectors c)ᴴ) s := by
  have ha := affinePath_posDef A₀ A₁ hA₀ hA₁ s hs
  have hb := affinePath_posDef B₀ B₁ hB₀ hB₁ s hs
  have hr := reference_posDef ha hb
  have h := cq_bkm_loss_comparison
    (A := affinePath A₀ (A₁-A₀) s) (B := affinePath B₀ (B₁-B₀) s)
    (Y := A₁-A₀) (W := B₁-B₀) ha hb
    (hA₁.isHermitian.sub hA₀.isHermitian) (hB₁.isHermitian.sub hB₀.isHermitian) hc hcv hv
  simp only [faithfulBKM] at h
  rw [← LogBanachIntegral.compactLogDerivative_apply _ hr,
    ← LogBanachIntegral.compactLogDerivative_apply _ (cqOutput_posDef hr (le_trans hc.le hcv) hv),
    ← LogBanachIntegral.compactLogDerivative_apply _
      (cqOutput_posDef hr hc.le (lt_of_le_of_lt hcv hv))] at h
  simpa only [pathSecond, reference_affinePath, reference_sub, cq_affinePath, mul_sub, sub_mul]
    using h
/-- The actual oriented faithful-CQ divergence loss. The first endpoint is the
reference, so the source divergence orientation is R₁ || R₀. -/
def cqEntropyLoss (A₀ B₀ A₁ B₁ : Matrix k k ℂ) (v : ℝ) : ℝ :=
  QuantumEntropy.quantumRelEntropy (reference A₁ B₁) (reference A₀ B₀) -
    QuantumEntropy.quantumRelEntropy
      (cqVectors v*reference A₁ B₁*(cqVectors v)ᴴ)
      (cqVectors v*reference A₀ B₀*(cqVectors v)ᴴ)

/-- Input curvature minus pure-CQ output curvature along the affine path. -/
def cqPathLoss (A₀ B₀ A₁ B₁ : Matrix k k ℂ) (v s : ℝ) : ℝ :=
  pathSecond (reference A₀ B₀) (reference A₁ B₁-reference A₀ B₀) s -
    pathSecond (cqVectors v*reference A₀ B₀*(cqVectors v)ᴴ)
      (cqVectors v*reference A₁ B₁*(cqVectors v)ᴴ-
        cqVectors v*reference A₀ B₀*(cqVectors v)ᴴ) s

lemma weighted_cqPathLoss_integrable {A₀ B₀ A₁ B₁ : Matrix k k ℂ}
    (hA₀ : A₀.PosDef) (hB₀ : B₀.PosDef) (hA₁ : A₁.PosDef) (hB₁ : B₁.PosDef)
    {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) :
    IntervalIntegrable (fun s => (1-s)*cqPathLoss A₀ B₀ A₁ B₁ v s) volume 0 1 := by
  simpa only [cqPathLoss, mul_sub] using
    (weighted_pathSecond_integrable (reference A₀ B₀) (reference A₁ B₁)
      (reference_posDef hA₀ hB₀) (reference_posDef hA₁ hB₁)).sub
    (weighted_pathSecond_integrable
      (cqVectors v*reference A₀ B₀*(cqVectors v)ᴴ)
      (cqVectors v*reference A₁ B₁*(cqVectors v)ᴴ)
      (cqOutput_posDef (reference_posDef hA₀ hB₀) hv hv1)
      (cqOutput_posDef (reference_posDef hA₁ hB₁) hv hv1))

/-- Genuine oriented Umegaki loss identity. The trace corrections cancel by the
actual pure-CQ trace-preservation calculation; equal endpoint traces are not
assumed. Every input/output segment is proved faithful and integrable. -/
theorem cqEntropyLoss_eq_integral {A₀ B₀ A₁ B₁ : Matrix k k ℂ}
    (hA₀ : A₀.PosDef) (hB₀ : B₀.PosDef) (hA₁ : A₁.PosDef) (hB₁ : B₁.PosDef)
    {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) :
    cqEntropyLoss A₀ B₀ A₁ B₁ v =
      ∫ s in (0 : ℝ)..1, (1-s)*cqPathLoss A₀ B₀ A₁ B₁ v s := by
  have hi := weighted_pathSecond_integrable (reference A₀ B₀) (reference A₁ B₁)
    (reference_posDef hA₀ hB₀) (reference_posDef hA₁ hB₁)
  have ho := weighted_pathSecond_integrable
    (cqVectors v*reference A₀ B₀*(cqVectors v)ᴴ)
    (cqVectors v*reference A₁ B₁*(cqVectors v)ᴴ)
    (cqOutput_posDef (reference_posDef hA₀ hB₀) hv hv1)
    (cqOutput_posDef (reference_posDef hA₁ hB₁) hv hv1)
  have htr : PositiveTrace.rTr
      (cqVectors v*reference A₁ B₁*(cqVectors v)ᴴ-
        cqVectors v*reference A₀ B₀*(cqVectors v)ᴴ) =
      PositiveTrace.rTr (reference A₁ B₁-reference A₀ B₀) := by
    simp only [PositiveTrace.rTr, Matrix.trace_sub, cq_pinched_trace _ _ hv hv1]
  rw [cqEntropyLoss,
    quantumRelEntropy_eq_weighted_integral_add_trace _ _
      (reference_posDef hA₀ hB₀) (reference_posDef hA₁ hB₁),
    quantumRelEntropy_eq_weighted_integral_add_trace _ _
      (cqOutput_posDef (reference_posDef hA₀ hB₀) hv hv1)
      (cqOutput_posDef (reference_posDef hA₁ hB₁) hv hv1), htr]
  simp only [cqPathLoss, mul_sub]
  rw [intervalIntegral.integral_sub hi ho]
  ring

/-- DRE23's overlap-loss comparison for actual oriented Umegaki divergence on
arbitrary faithful pinched endpoints and literal binary pure-CQ outputs.
This does not assert a global fixed-marginal coefficient or a singular limit. -/
theorem cq_umegaki_loss_comparison {A₀ B₀ A₁ B₁ : Matrix k k ℂ}
    (hA₀ : A₀.PosDef) (hB₀ : B₀.PosDef) (hA₁ : A₁.PosDef) (hB₁ : B₁.PosDef)
    {c v : ℝ} (hc : 0 < c) (hcv : c ≤ v) (hv : v < 1) :
    (c^2*(1-v^2)/(v^2*(1-c^2))) * cqEntropyLoss A₀ B₀ A₁ B₁ v ≤
      cqEntropyLoss A₀ B₀ A₁ B₁ c := by
  rw [cqEntropyLoss_eq_integral hA₀ hB₀ hA₁ hB₁ (le_trans hc.le hcv) hv,
    cqEntropyLoss_eq_integral hA₀ hB₀ hA₁ hB₁ hc.le (lt_of_le_of_lt hcv hv),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one
    ((weighted_cqPathLoss_integrable hA₀ hB₀ hA₁ hB₁ (le_trans hc.le hcv) hv).const_mul _)
    (weighted_cqPathLoss_integrable hA₀ hB₀ hA₁ hB₁ hc.le (lt_of_le_of_lt hcv hv))
  intro s hs
  have h := cq_pathSecond_loss_comparison hA₀ hB₀ hA₁ hB₁ hs hc hcv hv
  dsimp only [cqPathLoss]
  convert mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs.2) using 1
  ring


/-- Positivity of the particular physical CQ resolvent loss follows from its
proved Schur/CFC deficit, without using a generic data-processing theorem. -/
theorem cq_resolvent_operator_loss_nonneg {A B : Matrix k k ℂ}
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) :
    0 ≤ ((arithmetic (reference A B) t)⁻¹).submatrix diagonalCoordinate diagonalCoordinate -
      cqDiagonalOutput A B t v := by
  have hD := diagonalBlock_posDef hA hB ht.1 ht.2
  have hE := offBlock_posDef hA hB ht.1 ht.2
  have hP := physical_block_posSemidef hA hB ht.1 ht.2
  have hv2 : v^2 < 1 := by nlinarith
  obtain ⟨h0,h1⟩ := OverlapLoss.schurOperator_pos_contraction hD hE (coupling A B t) hP
  rw [input_inverse_diagonal hA hB ht.1 ht.2,
    cqDiagonalOutput_eq hA hB ht.1 ht.2 hv hv1,
    OverlapLoss.overlapBlock_deficit hD hE (coupling A B t) hP hv2]
  exact Matrix.nonneg_iff_posSemidef.mpr
    ((OverlapLoss.loss_nonneg h0 h1 (sq_nonneg v) hv2).posSemidef.mul_mul_conjTranspose_same _)

lemma cq_resolvent_trace_loss_eq {A B Y W : Matrix k k ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hY : Y.IsHermitian) (hW : W.IsHermitian)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) :
    PositiveTrace.rTr (reference Y W * faithfulResolvent (reference A B)
      (reference_posDef hA hB) t (reference Y W)) -
    PositiveTrace.rTr ((cqVectors v*reference Y W*(cqVectors v)ᴴ) *
      faithfulResolvent (cqVectors v*reference A B*(cqVectors v)ᴴ)
        (cqOutput_posDef (reference_posDef hA hB) hv hv1) t
        (cqVectors v*reference Y W*(cqVectors v)ᴴ)) =
    (star (Sum.elim (vec Y) (vec W)) ⬝ᵥ
      ((((arithmetic (reference A B) t)⁻¹).submatrix diagonalCoordinate diagonalCoordinate -
        cqDiagonalOutput A B t v) *ᵥ Sum.elim (vec Y) (vec W))).re := by
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re]
  congr 1
  · exact congrArg Complex.re ((inverse_arithmetic_pairing _ (reference_posDef hA hB) t ht _
      (reference_isHermitian Y W hY hW)).symm.trans (pinched_quadratic_restrict _ Y W))
  · exact congrArg Complex.re ((inverse_arithmetic_pairing _
      (cqOutput_posDef (reference_posDef hA hB) hv hv1) t ht _
      (congruence_isHermitian _ _ (reference_isHermitian Y W hY hW))).symm.trans
      ((output_pairing_pullback _ _ _).trans (pinched_quadratic_restrict _ Y W)))

theorem cq_resolvent_trace_loss_nonneg {A B Y W : Matrix k k ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hY : Y.IsHermitian) (hW : W.IsHermitian)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) :
    0 ≤ PositiveTrace.rTr (reference Y W * faithfulResolvent (reference A B)
      (reference_posDef hA hB) t (reference Y W)) -
    PositiveTrace.rTr ((cqVectors v*reference Y W*(cqVectors v)ᴴ) *
      faithfulResolvent (cqVectors v*reference A B*(cqVectors v)ᴴ)
        (cqOutput_posDef (reference_posDef hA hB) hv hv1) t
        (cqVectors v*reference Y W*(cqVectors v)ᴴ)) := by
  rw [cq_resolvent_trace_loss_eq hA hB hY hW ht hv hv1]
  exact (Complex.nonneg_iff.mp ((Matrix.nonneg_iff_posSemidef.mp
    (cq_resolvent_operator_loss_nonneg hA hB ht hv hv1)).dotProduct_mulVec_nonneg _)).1

theorem cq_bkm_loss_nonneg {A B Y W : Matrix k k ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hY : Y.IsHermitian) (hW : W.IsHermitian)
    {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) :
    0 ≤ faithfulBKM (reference A B) (reference_posDef hA hB) (reference Y W) -
      faithfulBKM (cqVectors v*reference A B*(cqVectors v)ᴴ)
        (cqOutput_posDef (reference_posDef hA hB) hv hv1)
        (cqVectors v*reference Y W*(cqVectors v)ᴴ) := by
  have hi := intervalIntegrable_resolvent_trace (reference A B) (reference_posDef hA hB)
    (reference Y W)
  have ho := intervalIntegrable_resolvent_trace
    (cqVectors v*reference A B*(cqVectors v)ᴴ)
    (cqOutput_posDef (reference_posDef hA hB) hv hv1)
    (cqVectors v*reference Y W*(cqVectors v)ᴴ)
  have h := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
    (fun t ht => cq_resolvent_trace_loss_nonneg hA hB hY hW ht hv hv1)
  rw [intervalIntegral.integral_sub hi ho, integral_resolvent_trace, integral_resolvent_trace] at h
  exact h

theorem cqPathLoss_nonneg {A₀ B₀ A₁ B₁ : Matrix k k ℂ}
    (hA₀ : A₀.PosDef) (hB₀ : B₀.PosDef) (hA₁ : A₁.PosDef) (hB₁ : B₁.PosDef)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) :
    0 ≤ cqPathLoss A₀ B₀ A₁ B₁ v s := by
  have ha := affinePath_posDef A₀ A₁ hA₀ hA₁ s hs
  have hb := affinePath_posDef B₀ B₁ hB₀ hB₁ s hs
  have hr := reference_posDef ha hb
  have h := cq_bkm_loss_nonneg
    (A := affinePath A₀ (A₁-A₀) s) (B := affinePath B₀ (B₁-B₀) s)
    (Y := A₁-A₀) (W := B₁-B₀) ha hb
    (hA₁.isHermitian.sub hA₀.isHermitian) (hB₁.isHermitian.sub hB₀.isHermitian) hv hv1
  simp only [faithfulBKM] at h
  rw [← LogBanachIntegral.compactLogDerivative_apply _ hr,
    ← LogBanachIntegral.compactLogDerivative_apply _ (cqOutput_posDef hr hv hv1)] at h
  simpa only [cqPathLoss, pathSecond, reference_affinePath, reference_sub,
    cq_affinePath, mul_sub, sub_mul] using h

theorem cqEntropyLoss_nonneg {A₀ B₀ A₁ B₁ : Matrix k k ℂ}
    (hA₀ : A₀.PosDef) (hB₀ : B₀.PosDef) (hA₁ : A₁.PosDef) (hB₁ : B₁.PosDef)
    {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) : 0 ≤ cqEntropyLoss A₀ B₀ A₁ B₁ v := by
  rw [cqEntropyLoss_eq_integral hA₀ hB₀ hA₁ hB₁ hv hv1]
  exact intervalIntegral.integral_nonneg zero_le_one (fun s hs =>
    mul_nonneg (sub_nonneg.mpr hs.2) (cqPathLoss_nonneg hA₀ hB₀ hA₁ hB₁ hs hv hv1))


end C149.PhysicalHS

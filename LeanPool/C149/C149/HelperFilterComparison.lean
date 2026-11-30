/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.BoundedCongruenceMetric

/-!
# Helper-filter comparison

Helper congruence preserves the trace comparison for equal block sums. These identities
transfer a relative-entropy comparison to filtered endpoints and give an overlap strictness
criterion.
-/

@[expose] public section

noncomputable section
open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker Interval Matrix.Norms.L2Operator
namespace C149.PhysicalHS
open C003B C003B.ArithmeticResolvent C003B.UmegakiHessian
variable {k : Type*} [Fintype k] [DecidableEq k]

/-- The actual same helper filter on both input/output labels. -/
def helperFilter (S : Matrix k k ℂ) : Matrix (Q k) (Q k) ℂ := reference S S

omit [DecidableEq k] in
lemma helperFilter_reference (S A B : Matrix k k ℂ) :
    helperFilter S * reference A B * (helperFilter S)ᴴ =
      reference (S*A*Sᴴ) (S*B*Sᴴ) := by
  classical
  simp [helperFilter, reference, fromBlocks_conjTranspose, fromBlocks_multiply]

lemma helperFilter_isUnit {S : Matrix k k ℂ} (hS : IsUnit S) : IsUnit (helperFilter S) :=
  Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hS,hS⟩

lemma helperFilter_commutes (S : Matrix k k ℂ) (v : ℝ) :
    helperFilter S * cqVectors v = cqVectors v * helperFilter S := by
  simp [helperFilter, reference, cqVectors, fromBlocks_multiply]

/-- Helper filtering genuinely commutes with the pure-CQ map. This is an
algebraic identity; it asserts no entropy isometry or loss monotonicity. -/
lemma helperFilter_cq (S R : Matrix (Q k) (Q k) ℂ) (v : ℝ)
    (hSV : S * cqVectors v = cqVectors v * S) :
    S * (cqVectors v*R*(cqVectors v)ᴴ) * Sᴴ =
      cqVectors v * (S*R*Sᴴ) * (cqVectors v)ᴴ := by
  have hstar := congrArg Matrix.conjTranspose hSV
  simp only [conjTranspose_mul] at hstar
  calc
    _ = (S*cqVectors v)*R*((cqVectors v)ᴴ*Sᴴ) := by noncomm_ring
    _ = (cqVectors v*S)*R*(Sᴴ*(cqVectors v)ᴴ) := by rw [hSV,hstar]
    _ = _ := by noncomm_ring

omit [DecidableEq k] in
lemma reference_trace_eq_of_sum {A₀ B₀ A₁ B₁ : Matrix k k ℂ}
    (h : A₁ + B₁ = A₀ + B₀) :
    PositiveTrace.rTr (reference A₁ B₁-reference A₀ B₀) = 0 := by
  have ht := congrArg Matrix.trace h
  simp only [Matrix.trace_add] at ht
  simp only [PositiveTrace.rTr, Matrix.trace_sub, reference, trace_fromBlocks, ht,
    sub_self, Complex.zero_re]

omit [DecidableEq k] in
lemma filtered_reference_trace_eq_of_sum {A₀ B₀ A₁ B₁ S : Matrix k k ℂ}
    (h : A₁ + B₁ = A₀ + B₀) :
    PositiveTrace.rTr
      (helperFilter S*reference A₁ B₁*(helperFilter S)ᴴ-
       helperFilter S*reference A₀ B₀*(helperFilter S)ᴴ) = 0 := by
  rw [helperFilter_reference, helperFilter_reference]
  apply reference_trace_eq_of_sum
  simpa only [mul_add, add_mul] using congrArg (fun A => S*A*Sᴴ) h

lemma cq_reference_trace_eq_of_sum {A₀ B₀ A₁ B₁ : Matrix k k ℂ}
    (h : A₁ + B₁ = A₀ + B₀) {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) :
    PositiveTrace.rTr
      (cqVectors v * reference A₁ B₁ * (cqVectors v)ᴴ-
       cqVectors v * reference A₀ B₀ * (cqVectors v)ᴴ) = 0 := by
  simpa only [PositiveTrace.rTr, Matrix.trace_sub, cq_pinched_trace _ _ hv hv1] using
    reference_trace_eq_of_sum h

lemma filtered_cq_trace_eq_of_sum {A₀ B₀ A₁ B₁ S : Matrix k k ℂ}
    (h : A₁ + B₁ = A₀ + B₀) {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) :
    PositiveTrace.rTr
      (helperFilter S * (cqVectors v * reference A₁ B₁ * (cqVectors v)ᴴ) * (helperFilter S)ᴴ -
       helperFilter S * (cqVectors v * reference A₀ B₀ * (cqVectors v)ᴴ) * (helperFilter S)ᴴ) =
      0 := by
  rw [helperFilter_cq _ _ v (helperFilter_commutes S v),
    helperFilter_cq _ _ v (helperFilter_commutes S v),
    helperFilter_reference, helperFilter_reference]
  apply cq_reference_trace_eq_of_sum _ hv hv1
  simpa only [mul_add, add_mul] using congrArg (fun A => S*A*Sᴴ) h

/-- The condition-number change of measure for actual faithful pinched
endpoints. The sole scientific coefficient premise is the tracial comparison
at the unfiltered endpoints; no helper-processing comparison of losses is used.
If Aᵢ+Bᵢ=I and S>0, the filtered helper is the fixed matrix S². -/
theorem helperFilter_coefficient_transfer {A₀ B₀ A₁ B₁ S : Matrix k k ℂ}
    (hA₀ : A₀.PosDef) (hB₀ : B₀.PosDef) (hA₁ : A₁.PosDef) (hB₁ : B₁.PosDef)
    (hS : IsUnit S) (hsum : A₁ + B₁ = A₀ + B₀)
    {m M η v : ℝ} (hm : 0 < m) (hM : 0 < M) (hη : 0 ≤ η)
    (hv : 0 ≤ v) (hv1 : v < 1)
    (hlo : m • (1 : Matrix (Q k) (Q k) ℂ) ≤ (helperFilter S)ᴴ * helperFilter S)
    (hhi : (helperFilter S)ᴴ * helperFilter S ≤ M • (1 : Matrix (Q k) (Q k) ℂ))
    (hbase : QuantumEntropy.quantumRelEntropy
       (cqVectors v * reference A₁ B₁ * (cqVectors v)ᴴ)
       (cqVectors v * reference A₀ B₀ * (cqVectors v)ᴴ) ≤
       η * QuantumEntropy.quantumRelEntropy (reference A₁ B₁) (reference A₀ B₀)) :
    QuantumEntropy.quantumRelEntropy
      (cqVectors v*reference (S*A₁*Sᴴ) (S*B₁*Sᴴ)*(cqVectors v)ᴴ)
      (cqVectors v*reference (S*A₀*Sᴴ) (S*B₀*Sᴴ)*(cqVectors v)ᴴ) ≤
      (M/m*η) * QuantumEntropy.quantumRelEntropy
        (reference (S*A₁*Sᴴ) (S*B₁*Sᴴ)) (reference (S*A₀*Sᴴ) (S*B₀*Sᴴ)) := by
  have hin := (bounded_umegaki_congruence (reference_posDef hA₀ hB₀)
    (reference_posDef hA₁ hB₁) (helperFilter_isUnit hS) hm hM hlo hhi
    (reference_trace_eq_of_sum hsum) (filtered_reference_trace_eq_of_sum hsum)).1
  have hout := (bounded_umegaki_congruence
    (cqOutput_posDef (reference_posDef hA₀ hB₀) hv hv1)
    (cqOutput_posDef (reference_posDef hA₁ hB₁) hv hv1)
    (helperFilter_isUnit hS) hm hM hlo hhi
    (cq_reference_trace_eq_of_sum hsum hv hv1)
    (filtered_cq_trace_eq_of_sum hsum hv hv1)).2
  rw [helperFilter_cq _ _ v (helperFilter_commutes S v),
    helperFilter_cq _ _ v (helperFilter_commutes S v),
    helperFilter_reference, helperFilter_reference] at hout
  rw [helperFilter_reference, helperFilter_reference] at hin
  have htrans := hout.trans (mul_le_mul_of_nonneg_left hbase hM.le)
  have hmi := mul_le_mul_of_nonneg_left hin (mul_nonneg hM.le hη)
  apply (mul_le_mul_iff_right₀ hm).mp
  calc
    _ ≤ m * (M * (η * QuantumEntropy.quantumRelEntropy (reference A₁ B₁)
      (reference A₀ B₀))) := mul_le_mul_of_nonneg_left htrans hm.le
    _ = M*η*(m*QuantumEntropy.quantumRelEntropy (reference A₁ B₁)
      (reference A₀ B₀)) := by ring
    _ ≤ M*η*QuantumEntropy.quantumRelEntropy
      (reference (S*A₁*Sᴴ) (S*B₁*Sᴴ)) (reference (S*A₀*Sᴴ) (S*B₀*Sᴴ)) := hmi
    _ = m*((M/m*η)*QuantumEntropy.quantumRelEntropy
      (reference (S*A₁*Sᴴ) (S*B₁*Sᴴ)) (reference (S*A₀*Sᴴ) (S*B₀*Sᴴ))) := by
      field_simp [hm.ne']

/-- Actual faithful overlap strictness join after a valid comparison coefficient
β at v. This is the source's independent overlap-loss argument, with the
coefficient premise explicit until the scalar/tracial theorem is supplied. -/
theorem cq_strict_from_comparison {A₀ B₀ A₁ B₁ : Matrix k k ℂ}
    (hA₀ : A₀.PosDef) (hB₀ : B₀.PosDef) (hA₁ : A₁.PosDef) (hB₁ : B₁.PosDef)
    {c v β : ℝ} (hc : 0 < c) (hcv : c ≤ v) (hv : v < 1) (hβ : β < 1)
    (hbase : QuantumEntropy.quantumRelEntropy
       (cqVectors v * reference A₁ B₁ * (cqVectors v)ᴴ)
       (cqVectors v * reference A₀ B₀ * (cqVectors v)ᴴ) ≤
       β * QuantumEntropy.quantumRelEntropy (reference A₁ B₁) (reference A₀ B₀)) :
    QuantumEntropy.quantumRelEntropy
      (cqVectors c*reference A₁ B₁*(cqVectors c)ᴴ)
      (cqVectors c*reference A₀ B₀*(cqVectors c)ᴴ) ≤
      (1-(c^2*(1-v^2)/(v^2*(1-c^2)))*(1-β)) *
        QuantumEntropy.quantumRelEntropy (reference A₁ B₁) (reference A₀ B₀) ∧
      1-(c^2*(1-v^2)/(v^2*(1-c^2)))*(1-β) < 1 := by
  have hv0 : 0 < v := lt_of_lt_of_le hc hcv
  have hc1 : c < 1 := lt_of_le_of_lt hcv hv
  have hv2 : v^2 < 1 := by nlinarith
  have hc2 : c^2 < 1 := by nlinarith
  have ha : 0 < c^2*(1-v^2)/(v^2*(1-c^2)) :=
    div_pos (mul_pos (sq_pos_of_pos hc) (sub_pos.mpr hv2))
      (mul_pos (sq_pos_of_pos hv0) (sub_pos.mpr hc2))
  have h := cq_umegaki_loss_comparison hA₀ hB₀ hA₁ hB₁ hc hcv hv
  unfold cqEntropyLoss at h
  have hb := mul_le_mul_of_nonneg_left hbase ha.le
  constructor
  · nlinarith
  · nlinarith [mul_pos ha (sub_pos.mpr hβ)]

end C149.PhysicalHS

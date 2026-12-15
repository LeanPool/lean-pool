/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.TracialBlockCoordinates
public import LeanPool.C149.C003B.PureBinaryContraction

/-!
# Strict contraction for faithful fixed helpers

The scalar square-root estimate gives strict contraction and an explicit rate
on the faithful fixed-helper domain.
-/

@[expose] public section

noncomputable section
open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker Interval Matrix.Norms.L2Operator
namespace C149.PhysicalHS
open C003B C003B.ArithmeticResolvent C003B.UmegakiHessian
variable {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]

lemma physicalPureZero_eq : physicalPureZero = PureBinaryCQ.pureZero := rfl
lemma physicalPureOne_eq (v : ℝ) : physicalPureOne v = PureBinaryCQ.pureOne v := rfl

/-- Genuine faithful fixed-helper strict contraction, with the separately
proved actual scalar sqrt coefficient. No tracial/divergence premise remains. -/
theorem fixedHelper_strict_sqrt {τ A₀ B₀ A₁ B₁ : Matrix k k ℂ}
    (hτ : τ.PosDef) (hA₀ : A₀.PosDef) (hB₀ : B₀.PosDef)
    (hA₁ : A₁.PosDef) (hB₁ : B₁.PosDef)
    (hsum₀ : A₀ + B₀ = τ) (hsum₁ : A₁ + B₁ = τ)
    {m M c v : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hc : 0 < c) (hcv : c ≤ v) (hv : v < 1)
    (hlo : m • (1 : Matrix k k ℂ) ≤ τ) (hhi : τ ≤ M • (1 : Matrix k k ℂ))
    (hstrict : M / m * Real.sqrt (1 - v ^ 2) < 1) :
    QuantumEntropy.quantumRelEntropy
      (cqVectors c*reference A₁ B₁*(cqVectors c)ᴴ)
      (cqVectors c*reference A₀ B₀*(cqVectors c)ᴴ) ≤
      (1-(c^2*(1-v^2)/(v^2*(1-c^2)))*(1-M/m*Real.sqrt (1-v^2))) *
        QuantumEntropy.quantumRelEntropy (reference A₁ B₁) (reference A₀ B₀) ∧
      1-(c^2*(1-v^2)/(v^2*(1-c^2)))*(1-M/m*Real.sqrt (1-v^2)) < 1 := by
  have hv0 := lt_of_lt_of_le hc hcv
  apply fixedHelper_strict_of_scalar hτ hA₀ hB₀ hA₁ hB₁ hsum₀ hsum₁
    hm hM (Real.sqrt_nonneg _) hc hcv hv hlo hhi hstrict
  · rw [physicalPureZero_eq,physicalPureOne_eq]
    exact PureBinaryCQ.pure_onCommonSupport v hv0 hv
  · intro p q hp hp1 hq hq1
    rw [physicalPureZero_eq,physicalPureOne_eq]
    exact PureBinaryCQ.scalar_contraction_sqrt v hv0 hv p q hp hp1 hq hq1

/-- The source's elementary auxiliary overlap, used with the sufficient
sqrt coefficient. It is dimension independent. -/
def explicitOverlap (c K : ℝ) : ℝ := Real.sqrt (1-(1-c^2)/(4*K^2))

theorem explicitOverlap_bounds {c K : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hK : 1 ≤ K) :
    c < explicitOverlap c K ∧ explicitOverlap c K < 1 ∧
      K*Real.sqrt (1-(explicitOverlap c K)^2) ≤ 1/2 := by
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hK2 : 1 ≤ K^2 := by nlinarith
  have ha : 0 < 1-c^2 := by nlinarith
  have ha1 : 1-c^2 ≤ 1 := by nlinarith
  have hd : 0 < 4*K^2 := by positivity
  have hh : 0 < (1-c^2)/(4*K^2) := div_pos ha hd
  have hh4 : (1-c^2)/(4*K^2) ≤ 1/4 := by
    apply (div_le_iff₀ hd).mpr
    nlinarith
  have hsq : (explicitOverlap c K)^2 = 1-(1-c^2)/(4*K^2) :=
    Real.sq_sqrt (by linarith : 0 ≤ 1-(1-c^2)/(4*K^2))
  have hhc : (1-c^2)/(4*K^2) < 1-c^2 := by
    apply (div_lt_iff₀ hd).mpr
    nlinarith
  have hv0 : 0 ≤ explicitOverlap c K := Real.sqrt_nonneg _
  have hv1 : explicitOverlap c K < 1 := by nlinarith
  have hv2 : 0 ≤ 1-(explicitOverlap c K)^2 := by rw [hsq]; linarith
  have hroot := Real.sq_sqrt hv2
  have hmul := congrArg (fun r : ℝ => K^2*r) hroot
  have hcancel : K^2*(1-(explicitOverlap c K)^2) = (1-c^2)/4 := by
    rw [hsq]
    field_simp
    ring
  refine ⟨by nlinarith, hv1, ?_⟩
  have hnonneg : 0 ≤ K*Real.sqrt (1-(explicitOverlap c K)^2) := by positivity
  nlinarith [hcancel]

omit [Fintype k] in
lemma scalar_bounds_constants {τ : Matrix k k ℂ} {m M : ℝ}
    (hlo : m • (1 : Matrix k k ℂ) ≤ τ) (hhi : τ ≤ M • (1 : Matrix k k ℂ)) :
    m ≤ M := by
  let i : k := Classical.choice inferInstance
  have h := (Matrix.le_iff.mp (hlo.trans hhi)).diag_nonneg (i:=i)
  have hr := (Complex.nonneg_iff.mp h).1
  simpa [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul] using hr

/-- A concrete auxiliary overlap certifies a positive dimension-free gap at
every faithful fixed helper and every physical 0<c<1. The actual coefficient
is retained; no sharpness or exact q-coefficient is claimed. -/
theorem fixedHelper_explicit_strict {τ A₀ B₀ A₁ B₁ : Matrix k k ℂ}
    (hτ : τ.PosDef) (hA₀ : A₀.PosDef) (hB₀ : B₀.PosDef)
    (hA₁ : A₁.PosDef) (hB₁ : B₁.PosDef)
    (hsum₀ : A₀ + B₀ = τ) (hsum₁ : A₁ + B₁ = τ)
    {m M c : ℝ} (hm : 0 < m) (hM : 0 < M) (hc : 0 < c) (hc1 : c < 1)
    (hlo : m • (1 : Matrix k k ℂ) ≤ τ) (hhi : τ ≤ M • (1 : Matrix k k ℂ)) :
    let K := M/m
    let v := explicitOverlap c K
    QuantumEntropy.quantumRelEntropy
      (cqVectors c*reference A₁ B₁*(cqVectors c)ᴴ)
      (cqVectors c*reference A₀ B₀*(cqVectors c)ᴴ) ≤
      (1-(c^2*(1-v^2)/(v^2*(1-c^2)))*(1-K*Real.sqrt (1-v^2))) *
        QuantumEntropy.quantumRelEntropy (reference A₁ B₁) (reference A₀ B₀) ∧
      1-(c^2*(1-v^2)/(v^2*(1-c^2)))*(1-K*Real.sqrt (1-v^2)) < 1 := by
  have hK : 1 ≤ M/m := (le_div_iff₀ hm).mpr (by simpa using scalar_bounds_constants hlo hhi)
  obtain ⟨hcv,hv,hhalf⟩ := explicitOverlap_bounds hc hc1 hK
  exact fixedHelper_strict_sqrt hτ hA₀ hB₀ hA₁ hB₁ hsum₀ hsum₁ hm hM
    hc hcv.le hv hlo hhi (lt_of_le_of_lt hhalf (by norm_num))

lemma explicitOverlap_alpha {c K : ℝ} (hc : 0 < c) (hc1 : c < 1) (hK : 1 ≤ K) :
    c^2*(1-(explicitOverlap c K)^2)/((explicitOverlap c K)^2*(1-c^2)) =
      c^2/(4*K^2-1+c^2) := by
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hK2 : 1 ≤ K^2 := by nlinarith
  have ha : 0 < 1-c^2 := by nlinarith
  have hh : (1-c^2)/(4*K^2) ≤ 1/4 := by
    apply (div_le_iff₀ (by positivity : 0 < 4*K^2)).mpr
    nlinarith [sq_nonneg c]
  have hroot : (explicitOverlap c K)^2 = 1-(1-c^2)/(4*K^2) :=
    Real.sq_sqrt (by linarith : 0 ≤ 1-(1-c^2)/(4*K^2))
  have hv : 1-(1-c^2)/(4*K^2) ≠ 0 := by linarith
  have hd : 4*K^2-1+c^2 ≠ 0 := by nlinarith [sq_nonneg c]
  have hvpos : 0 < (explicitOverlap c K)^2 := by
    have hb := (explicitOverlap_bounds hc hc1 hK).1
    nlinarith
  apply (div_eq_div_iff (mul_ne_zero hvpos.ne' ha.ne') hd).mpr
  rw [hroot]
  field_simp [hK0.ne']
  ring

/-- DRE23 equation (2) on the genuine faithful pinched fixed-helper domain.
The source's positive-information premise supplies `hD`; no exact scalar
q coefficient, helper-loss monotonicity, or numerical optimizer is used. -/
theorem fixedHelper_explicit_rate {τ A₀ B₀ A₁ B₁ : Matrix k k ℂ}
    (hτ : τ.PosDef) (hA₀ : A₀.PosDef) (hB₀ : B₀.PosDef)
    (hA₁ : A₁.PosDef) (hB₁ : B₁.PosDef)
    (hsum₀ : A₀ + B₀ = τ) (hsum₁ : A₁ + B₁ = τ)
    {m M c : ℝ} (hm : 0 < m) (hM : 0 < M) (hc : 0 < c) (hc1 : c < 1)
    (hlo : m • (1 : Matrix k k ℂ) ≤ τ) (hhi : τ ≤ M • (1 : Matrix k k ℂ))
    (hD : 0 ≤ QuantumEntropy.quantumRelEntropy (reference A₁ B₁) (reference A₀ B₀)) :
    QuantumEntropy.quantumRelEntropy
      (cqVectors c*reference A₁ B₁*(cqVectors c)ᴴ)
      (cqVectors c*reference A₀ B₀*(cqVectors c)ᴴ) ≤
      (1-c^2/(2*(4*(M/m)^2-1+c^2))) *
        QuantumEntropy.quantumRelEntropy (reference A₁ B₁) (reference A₀ B₀) ∧
      1-c^2/(2*(4*(M/m)^2-1+c^2)) < 1 := by
  have hK : 1 ≤ M/m := (le_div_iff₀ hm).mpr (by simpa using scalar_bounds_constants hlo hhi)
  let v := explicitOverlap c (M/m)
  obtain ⟨hcv,hv,hhalf⟩ := explicitOverlap_bounds hc hc1 hK
  have hmain := (fixedHelper_explicit_strict hτ hA₀ hB₀ hA₁ hB₁ hsum₀ hsum₁
    hm hM hc hc1 hlo hhi).1
  have hα := explicitOverlap_alpha hc hc1 hK
  have hK2 : 1 ≤ (M/m)^2 := by nlinarith
  have hd : 0 < 4*(M/m)^2-1+c^2 := by nlinarith [sq_nonneg c]
  have ha : 0 ≤ c^2*(1-v^2)/(v^2*(1-c^2)) := by
    rw [show v=explicitOverlap c (M/m) from rfl, hα]
    exact div_nonneg (sq_nonneg c) hd.le
  have hcoeff : 1-(c^2*(1-v^2)/(v^2*(1-c^2)))*(1-M/m*Real.sqrt (1-v^2)) ≤
      1-(c^2*(1-v^2)/(v^2*(1-c^2)))/2 := by
    have h := mul_nonneg ha (sub_nonneg.mpr hhalf)
    dsimp only [v] at *
    nlinarith
  have hbound := hmain.trans (mul_le_mul_of_nonneg_right hcoeff hD)
  rw [show v=explicitOverlap c (M/m) from rfl,hα] at hbound
  constructor
  · simpa only [div_div, mul_comm (4*(M/m)^2-1+c^2) (2:ℝ)] using hbound
  · have hpos : 0 < c^2/(2*(4*(M/m)^2-1+c^2)) :=
      div_pos (sq_pos_of_pos hc) (mul_pos (by norm_num) hd)
    linarith

end C149.PhysicalHS

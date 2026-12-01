/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C003B.PureBinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.Convex.Deriv

/-! Determinant-based entropy bounds for the tracial two-dimensional model. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace C149.DRE32ScalarAnchor

/-- Entropy of a trace-one positive 2-by-2 matrix as a function of its
determinant. This includes both the pure and maximally mixed endpoints. -/
def entropyOfDeterminant (u : ℝ) : ℝ :=
  Real.binEntropy ((1 - Real.sqrt (1 - 4*u))/2)

/-- The scalar function occurring in DRE32's determinant-entropy derivative. -/
def artanhRatio (v : ℝ) : ℝ := Real.artanh v / v

private lemma hasDerivAt_artanh (x : ℝ) (hx : -1 < x) (hx1 : x < 1) :
    HasDerivAt Real.artanh (1/(1-x^2)) x := by
  let f : ℝ → ℝ := fun y => (1/2 : ℝ) * Real.log ((1+y)/(1-y))
  have hn : 1+x ≠ 0 := by linarith
  have hd : 1-x ≠ 0 := by linarith
  have ha : (1+x)/(1-x) ≠ 0 := div_ne_zero hn hd
  have h := ((((hasDerivAt_id x).const_add 1).div
    ((hasDerivAt_id x).const_sub 1) hd).log ha).const_mul (1/2 : ℝ)
  have hf : HasDerivAt f (1/(1-x^2)) x := by
    convert h using 1
    · rfl
    · simp only [id_eq, Pi.div_apply]
      field_simp [hn, hd, ha, show 1-x^2 ≠ 0 by nlinarith]
      ring
  have heq : Real.artanh =ᶠ[𝓝 x] f := by
    filter_upwards [eventually_gt_nhds hx, eventually_lt_nhds hx1] with y hy hy1
    exact Real.artanh_eq_half_log ⟨by linarith, by linarith⟩
  exact hf.congr_of_eventuallyEq heq

lemma artanh_le_div_one_sub_sq (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) :
    Real.artanh x ≤ x/(1-x^2) := by
  have hD : 0 < 1-x^2 := by nlinarith
  have hS : 0 < Real.sqrt (1-x^2) := Real.sqrt_pos.mpr hD
  have hsq := Real.sq_sqrt hD.le
  have hle : 1-x^2 ≤ Real.sqrt (1-x^2) := by nlinarith [sq_nonneg x]
  exact (C003B.PureBinaryCQ.artanh_le_div_sqrt hx hx1).trans
    (div_le_div_of_nonneg_left hx hD hle)

lemma hasDerivAt_artanhRatio (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt artanhRatio
      ((x/(1-x^2)-Real.artanh x)/x^2) x := by
  convert (hasDerivAt_artanh x (by linarith) hx1).div
    (hasDerivAt_id x) hx.ne' using 1
  · rfl
  · simp only [id_eq]
    ring

/-- DRE32's elementary monotonicity input; no SDPI hypothesis is assumed. -/
theorem artanhRatio_monotoneOn : MonotoneOn artanhRatio (Ioo 0 1) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo (0:ℝ) 1)
  · intro x hx
    exact (hasDerivAt_artanhRatio x hx.1 hx.2).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : x ∈ Ioo (0:ℝ) 1 := interior_subset hx
    exact (hasDerivAt_artanhRatio x hx'.1 hx'.2).hasDerivWithinAt
  · intro x hx
    have hx' : x ∈ Ioo (0:ℝ) 1 := interior_subset hx
    exact div_nonneg (sub_nonneg.mpr
      (artanh_le_div_one_sub_sq x hx'.1.le hx'.2)) (sq_nonneg x)

@[fun_prop] theorem entropyOfDeterminant_continuous :
    Continuous entropyOfDeterminant := by
  unfold entropyOfDeterminant
  fun_prop

@[simp] theorem entropyOfDeterminant_zero : entropyOfDeterminant 0 = 0 := by
  norm_num [entropyOfDeterminant]

lemma hasDerivAt_entropyOfDeterminant (u : ℝ) (hu : 0 < u) (hu1 : u < 1 / 4) :
    HasDerivAt entropyOfDeterminant
      (2 * artanhRatio (Real.sqrt (1-4*u))) u := by
  let v := Real.sqrt (1-4*u)
  have hD : 0 < 1-4*u := by linarith
  have hv : 0 < v := Real.sqrt_pos.mpr hD
  have hvsq : v^2 = 1-4*u := Real.sq_sqrt hD.le
  have hv1 : v < 1 := by nlinarith
  have hp : (1-v)/2 ≠ 0 := by linarith
  have hp1 : (1-v)/2 ≠ 1 := by linarith
  have hs := (((hasDerivAt_id u).const_mul 4).const_sub 1).sqrt hD.ne'
  have hb := (Real.hasDerivAt_binEntropy hp hp1).comp u
    ((hs.const_sub 1).div_const 2)
  have hlog : Real.log ((1+v)/2)-Real.log ((1-v)/2) = 2*Real.artanh v := by
    have hh := C003B.PureBinaryCQ.logSlope_eq_artanh v hv hv1
    unfold C003B.PureBinaryCQ.logSlope at hh
    exact (div_left_inj₀ hv.ne').mp hh
  convert hb using 1
  · rfl
  · simp only [id_eq]
    change _ = (Real.log (1-(1-v)/2)-Real.log ((1-v)/2)) * _
    rw [show 1-(1-v)/2 = (1+v)/2 by ring, hlog]
    dsimp [artanhRatio]
    field_simp
    ring

/-- The full closed-domain concavity claimed in DRE32 section 3.
Continuity, rather than logarithmic differentiation at a pure endpoint,
supplies the endpoint cases. -/
theorem entropyOfDeterminant_concaveOn :
    ConcaveOn ℝ (Icc 0 (1 / 4)) entropyOfDeterminant := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc (0:ℝ) (1 / 4))
    entropyOfDeterminant_continuous.continuousOn
  · intro u hu
    rw [interior_Icc] at hu
    exact (hasDerivAt_entropyOfDeterminant u hu.1 hu.2).differentiableAt.differentiableWithinAt
  · intro u hu v hv huv
    rw [interior_Icc] at hu hv
    rw [(hasDerivAt_entropyOfDeterminant u hu.1 hu.2).deriv,
      (hasDerivAt_entropyOfDeterminant v hv.1 hv.2).deriv]
    have hpu : 0 < Real.sqrt (1-4*u) := Real.sqrt_pos.mpr (by linarith [hu.2])
    have hpv : 0 < Real.sqrt (1-4*v) := Real.sqrt_pos.mpr (by linarith [hv.2])
    have hlu : Real.sqrt (1-4*u) < 1 := by
      nlinarith [hu.1, Real.sq_sqrt (show 0 ≤ 1-4*u by linarith [hu.2])]
    have hlv : Real.sqrt (1-4*v) < 1 := by
      nlinarith [hv.1, Real.sq_sqrt (show 0 ≤ 1-4*v by linarith [hv.2])]
    have hroot : Real.sqrt (1-4*v) ≤ Real.sqrt (1-4*u) :=
      Real.sqrt_le_sqrt (by linarith)
    have hm := artanhRatio_monotoneOn ⟨hpv,hlv⟩ ⟨hpu,hlu⟩ hroot
    linarith

/-- The scaling inequality used in DRE32's tracial full-domain gap. -/
theorem entropyOfDeterminant_scale_lower (a u : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hu : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    a * entropyOfDeterminant u ≤ entropyOfDeterminant (a*u) := by
  have h := entropyOfDeterminant_concaveOn.2
    (show (0:ℝ) ∈ Icc (0:ℝ) (1 / 4) by norm_num) ⟨hu,hu1⟩
    (show 0 ≤ 1-a by linarith) ha (show 1-a+a=1 by ring)
  simpa only [smul_eq_mul, mul_zero, zero_add, entropyOfDeterminant_zero] using h

lemma entropyOfDeterminant_probability (p : ℝ) (_hp : 0 ≤ p) (_hp1 : p ≤ 1) :
    entropyOfDeterminant (p*(1-p)) = Real.binEntropy p := by
  have he : 1-4*(p*(1-p)) = (2*p-1)^2 := by ring
  rw [entropyOfDeterminant, he, Real.sqrt_sq_eq_abs]
  by_cases h : p ≤ 1/2
  · rw [abs_of_nonpos (by linarith)]
    congr 1
    ring
  · rw [abs_of_nonneg (by linarith)]
    rw [show (1-(2*p-1))/2 = 1-p by ring, Real.binEntropy_one_sub]

/-- Literal scalar inequality S(N_c(p)) ≥ (1-c²) H₂(p), with the output
entropy expressed by its explicit two eigenvalues. This includes p=0,1. -/
theorem binary_output_entropy_lower (c p : ℝ)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (1-c^2) * Real.binEntropy p ≤
      Real.binEntropy ((1-Real.sqrt (1-4*(1-c^2)*p*(1-p)))/2) := by
  have ha : 0 ≤ 1-c^2 := by nlinarith
  have hu : 0 ≤ p*(1-p) := mul_nonneg hp (by linarith)
  have hu1 : p*(1-p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p-1/2)]
  have h := entropyOfDeterminant_scale_lower (1-c^2) (p*(1-p)) ha
    (by nlinarith [sq_nonneg c]) hu hu1
  rw [entropyOfDeterminant_probability p hp hp1] at h
  simpa only [entropyOfDeterminant, mul_assoc] using h

/-- The scalar two-eigenvalue representation on the right side of DRE32
(32.17). Identifying this expression with the literal boundary matrix
functional J(E) is a separate spectral bridge, not an assumption hidden in
the scalar entropy inequality. -/
def tracialBoundaryScalar (c e₀ e₁ ℓ : ℝ) : ℝ :=
  -(1/2 : ℝ) *
    ((entropyOfDeterminant ((1-c^2)*e₀*(1-e₀)) - (1-c^2)*Real.binEntropy e₀) +
     (entropyOfDeterminant ((1-c^2)*e₁*(1-e₁)) - (1-c^2)*Real.binEntropy e₁)) -
    (1-c^2)*(1-ℓ/2)*Real.log (1-c^2)

/-- The intercept of the tracial scalar bound at the projective endpoint. -/
def tracialProjectiveIntercept (c : ℝ) : ℝ := -(1-c^2)*Real.log (1-c^2)

theorem tracialProjectiveIntercept_pos (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    0 < tracialProjectiveIntercept c := by
  have ha : 0 < 1-c^2 := by nlinarith
  have ha1 : 1-c^2 < 1 := by nlinarith [sq_pos_of_pos hc]
  exact mul_pos_of_neg_of_neg (by linarith) (Real.log_neg ha ha1)

/-- The full-domain sharp gap of DRE32 (32.18) for its explicit scalar
tracial representation. The two effect eigenvalues may be singular; no
small-neighborhood or positive-eigenvalue restriction occurs. -/
theorem tracialBoundaryScalar_sharp_gap (c e₀ e₁ ℓ : ℝ)
    (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (he₀ : 0 ≤ e₀) (he₀1 : e₀ ≤ 1) (he₁ : 0 ≤ e₁) (he₁1 : e₁ ≤ 1) :
    tracialBoundaryScalar c e₀ e₁ ℓ ≤
      tracialProjectiveIntercept c - (tracialProjectiveIntercept c / 2)*ℓ := by
  have h₀ : (1-c^2)*Real.binEntropy e₀ ≤
      entropyOfDeterminant ((1-c^2)*e₀*(1-e₀)) := by
    simpa only [entropyOfDeterminant, mul_assoc] using
      binary_output_entropy_lower c e₀ hc hc1 he₀ he₀1
  have h₁ : (1-c^2)*Real.binEntropy e₁ ≤
      entropyOfDeterminant ((1-c^2)*e₁*(1-e₁)) := by
    simpa only [entropyOfDeterminant, mul_assoc] using
      binary_output_entropy_lower c e₁ hc hc1 he₁ he₁1
  unfold tracialBoundaryScalar tracialProjectiveIntercept
  nlinarith

/-- Whenever the mismatch is strictly positive, the scalar tracial formula
is strictly below the projective intercept. The geometric identification
ℓ(E)=0 iff E=Q remains a separate matrix statement. -/
theorem tracialBoundaryScalar_lt_intercept (c e₀ e₁ ℓ : ℝ)
    (hc : 0 < c) (hc1 : c < 1)
    (he₀ : 0 ≤ e₀) (he₀1 : e₀ ≤ 1) (he₁ : 0 ≤ e₁) (he₁1 : e₁ ≤ 1)
    (hℓ : 0 < ℓ) :
    tracialBoundaryScalar c e₀ e₁ ℓ < tracialProjectiveIntercept c := by
  have hg := tracialBoundaryScalar_sharp_gap c e₀ e₁ ℓ hc.le hc1.le
    he₀ he₀1 he₁ he₁1
  have hj := tracialProjectiveIntercept_pos c hc hc1
  nlinarith


end C149.DRE32ScalarAnchor

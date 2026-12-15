/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149QubitLatePhysical
public import LeanPool.C149.C149QubitParametricRegularity
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Convex.Deriv

/-! True derivatives of the literal compact fixed-control support H. The
inverse is constructed by the inverse function theorem from the actual
capacity derivative, and H is identified locally by H_at_capacity. Every
claim is strictly inside d < v < 1: no two-sided endpoint derivative is asserted. -/

@[expose] public section


noncomputable section
namespace C149.QubitLiteralHDerivatives
open C149.DRE46Scalar C149.QubitLateScalar C149.QubitParametricDerivatives
open Filter
open scoped Topology

/-- The fixed-control qubit value that takes the maximum of the capped product branch and the
angle-optimized branch. -/
abbrev literalH : ℝ → ℝ := C149.DRE44.FixedAnchorSupport.H

/-- A genuine local inverse of the source capacity, constructed without any
inverse or differentiability assumption on literal H. -/
def capacityLocalInverse (v : ℝ) (hv : d < v) : ℝ → ℝ :=
  (hasStrictDerivAt_C v hv).localInverse C (1+mp v) v
    (ne_of_gt (capacityDerivative_pos v hv))

theorem capacityLocalInverse_at (v : ℝ) (hv : d < v) :
    capacityLocalInverse v hv (C v) = v := by
  exact (hasStrictDerivAt_C v hv).eventually_left_inverse
    (ne_of_gt (capacityDerivative_pos v hv)) |>.self_of_nhds

theorem capacityLocalInverse_right (v : ℝ) (hv : d < v) :
    ∀ᶠ c in 𝓝 (C v), C (capacityLocalInverse v hv c) = c := by
  exact (hasStrictDerivAt_C v hv).eventually_right_inverse
    (ne_of_gt (capacityDerivative_pos v hv))

theorem hasDerivAt_capacityLocalInverse (v : ℝ) (hv : d < v) :
    HasDerivAt (capacityLocalInverse v hv) (1+mp v)⁻¹ (C v) := by
  exact ((hasStrictDerivAt_C v hv).to_localInverse
    (ne_of_gt (capacityDerivative_pos v hv))).hasDerivAt

theorem capacityLocalInverse_tendsto (v : ℝ) (hv : d < v) :
    Tendsto (capacityLocalInverse v hv) (𝓝 (C v)) (𝓝 v) := by
  have h := (hasDerivAt_capacityLocalInverse v hv).continuousAt
  rwa [ContinuousAt, capacityLocalInverse_at v hv] at h

theorem capacityLocalInverse_interior (v : ℝ) (hv : d < v) (hv1 : v < 1) :
    ∀ᶠ c in 𝓝 (C v), capacityLocalInverse v hv c ∈ Set.Ioo d 1 := by
  exact (capacityLocalInverse_tendsto v hv) (Ioo_mem_nhds hv hv1)

/-- H is actually equal to Y composed with the constructed inverse in a
whole neighborhood of each strictly interior source capacity. -/
theorem literalH_eventuallyEq_inverse (v : ℝ) (hv : d < v) (hv1 : v < 1) :
    literalH =ᶠ[𝓝 (C v)] fun c => Y (capacityLocalInverse v hv c) := by
  filter_upwards [capacityLocalInverse_right v hv,
    capacityLocalInverse_interior v hv hv1] with c hc hci
  calc
    literalH c = literalH (C (capacityLocalInverse v hv c)) := congrArg literalH hc.symm
    _ = Y (capacityLocalInverse v hv c) :=
      C149.QubitLatePhysical.H_at_capacity _ hci.1 hci.2.le

/-- The literal support has the manuscript slope as its genuine derivative. -/
theorem hasDerivAt_literalH_capacity (v : ℝ) (hv : d < v) (hv1 : v < 1) :
    HasDerivAt literalH (C149.DRE46Scalar.slope v) (C v) := by
  have hy : HasDerivAt Y (C149.DRE46Scalar.slope v*(1+mp v))
      (capacityLocalInverse v hv (C v)) := by
    rw [capacityLocalInverse_at v hv]
    exact hasDerivAt_Y v hv
  have h := hy.comp (C v) (hasDerivAt_capacityLocalInverse v hv)
  have he : C149.DRE46Scalar.slope v*(1+mp v)*(1+mp v)⁻¹ =
      C149.DRE46Scalar.slope v := by
    field_simp [ne_of_gt (capacityDerivative_pos v hv)]
  rw [he] at h
  exact h.congr_of_eventuallyEq (literalH_eventuallyEq_inverse v hv hv1)

theorem deriv_literalH_capacity (v : ℝ) (hv : d < v) (hv1 : v < 1) :
    deriv literalH (C v) = C149.DRE46Scalar.slope v :=
  (hasDerivAt_literalH_capacity v hv hv1).deriv

/-- The first derivative itself is locally the scalar slope of the inverse. -/
theorem deriv_literalH_eventuallyEq_inverse (v : ℝ) (hv : d < v) (hv1 : v < 1) :
    deriv literalH =ᶠ[𝓝 (C v)] fun c =>
      C149.DRE46Scalar.slope (capacityLocalInverse v hv c) := by
  filter_upwards [capacityLocalInverse_right v hv,
    capacityLocalInverse_interior v hv hv1] with c hc hci
  calc
    deriv literalH c = deriv literalH (C (capacityLocalInverse v hv c)) :=
      congrArg (deriv literalH) hc.symm
    _ = C149.DRE46Scalar.slope (capacityLocalInverse v hv c) :=
      deriv_literalH_capacity _ hci.1 hci.2

/-- The genuine second derivative follows from the first derivative's local
identity, rather than from a formal parametric chain-rule assertion. -/
theorem hasDerivAt_deriv_literalH_capacity (v : ℝ) (hv : d < v) (hv1 : v < 1) :
    HasDerivAt (deriv literalH) (slopeDerivative v/(1+mp v)) (C v) := by
  have hs : HasDerivAt C149.DRE46Scalar.slope (slopeDerivative v)
      (capacityLocalInverse v hv (C v)) := by
    rw [capacityLocalInverse_at v hv]
    exact hasDerivAt_slope v hv
  have h := hs.comp (C v) (hasDerivAt_capacityLocalInverse v hv)
  rw [←div_eq_mul_inv] at h
  exact h.congr_of_eventuallyEq (deriv_literalH_eventuallyEq_inverse v hv hv1)

theorem deriv2_literalH_capacity (v : ℝ) (hv : d < v) (hv1 : v < 1) :
    deriv (deriv literalH) (C v) = slopeDerivative v/(1+mp v) :=
  (hasDerivAt_deriv_literalH_capacity v hv hv1).deriv

theorem deriv2_literalH_capacity_neg (v : ℝ) (hv : d < v) (hv1 : v < 1) :
    deriv (deriv literalH) (C v) < 0 := by
  rw [deriv2_literalH_capacity v hv hv1]
  exact div_neg_of_neg_of_pos (slopeDerivative_neg v hv) (capacityDerivative_pos v hv)

/-- IVT supplies the actual capacity parameter throughout the open curved
input branch; neither an optimizer nor a supplied inverse is required. -/
theorem exists_interior_angle (c : ℝ) (hc : c ∈ Set.Ioo (24 / 25 : ℝ) (9 / 5)) :
    ∃ v ∈ Set.Ioo d 1, C v = c := by
  have hd1 : d ≤ (1:ℝ) := by norm_num [d]
  have hvalues : c ∈ Set.Icc (C d) (C 1) := by
    rw [C149.DRE46Scalar.C_at_d, C_at_one]
    exact ⟨hc.1.le,hc.2.le⟩
  obtain ⟨v,hv,hCv⟩ := intermediate_value_Icc hd1
    C149.QubitLateScalar.continuous_C.continuousOn hvalues
  refine ⟨v,⟨?_,?_⟩,hCv⟩
  · by_contra hn
    have he : v = d := le_antisymm (le_of_not_gt hn) hv.1
    rw [he,C149.DRE46Scalar.C_at_d] at hCv
    linarith [hc.1]
  · by_contra hn
    have he : v = 1 := le_antisymm hv.2 (le_of_not_gt hn)
    rw [he,C_at_one] at hCv
    linarith [hc.2]

/-- Ordinary differentiability of literal H on its complete open curved branch. -/
theorem differentiableAt_literalH_interior (c : ℝ)
    (hc : c ∈ Set.Ioo (24 / 25 : ℝ) (9 / 5)) : DifferentiableAt ℝ literalH c := by
  obtain ⟨v,hv,hCv⟩ := exists_interior_angle c hc
  simpa only [hCv] using (hasDerivAt_literalH_capacity v hv.1 hv.2).differentiableAt

theorem deriv2_literalH_interior_neg (c : ℝ)
    (hc : c ∈ Set.Ioo (24 / 25 : ℝ) (9 / 5)) : deriv (deriv literalH) c < 0 := by
  obtain ⟨v,hv,hCv⟩ := exists_interior_angle c hc
  simpa only [hCv] using deriv2_literalH_capacity_neg v hv.1 hv.2

/-- The literal support, rather than merely its parametric output, is strictly
concave on the complete final open curved branch at the fixed source controls. -/
theorem strictConcaveOn_literalH_curved :
    StrictConcaveOn ℝ (Set.Ioo (24/25:ℝ) (9/5)) literalH := by
  apply strictConcaveOn_of_deriv2_neg (convex_Ioo (24/25:ℝ) (9/5))
  · intro c hc
    exact (differentiableAt_literalH_interior c hc).continuousAt.continuousWithinAt
  · intro c hc
    rw [interior_Ioo] at hc
    change deriv (deriv literalH) c < 0
    exact deriv2_literalH_interior_neg c hc

end C149.QubitLiteralHDerivatives

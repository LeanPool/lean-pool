/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import LeanPool.Hilbert16.Target
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixGap

/-!
# Reference saddle-connection data for Melnikov variation

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 205–213,
and §2.3, lines 224–249; DAG node `D_G06_ConnectionData` expands the structural
hypotheses implicit in `lem:melnikov`. See also `coord/PROOF_ROUTE.md`, Section 2, item 3.

The record contains actual smooth fields, a regular closed arc, its complete reference
orbit and a signed transverse section. It does not contain perturbed intersections,
parameter derivatives, endpoint estimates or the Melnikov identity. The host bridge
must construct these structural data from the source polynomial field.

The ambient plane and signed section are the existing project notions. In particular,
the default norm on `Plane` is the sup norm; a later exact Euclidean gradient-square
density must use a sum of coordinate squares, not that norm squared.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Hilbert16.Melnikov

open Hilbert16Target (Plane)

/-- Structural data for one oriented heteroclinic edge, with finitely many perturbations.
Source: §2.2–§2.3, lines 205–249, and the explicit record specification of
`D_G06_ConnectionData`.

`curve` is a regular embedded parametrization extending beyond both ends of `[0,1]`;
`gamma` has the actual `X0` time and traverses its interior from `curve 0` to `curve 1`.
The outgoing tangent eigenvalue is `lambdaMinus`, the incoming one is `-muPlus`.
All four magnitudes are positive, without nonresonance or uniform ratio restrictions.
Every perturbation has zero first jet at both saddles. Smoothness and the cofactor
identity are required only on the open field domain.

The central section may have either orientation. Compatible auxiliary branch routes,
tubes and crossing windows are chosen later for each fixed nonnegative `T`; no
perturbed-hit existence or regularity is assumed here. The finite type `I` may be empty. -/
structure ConnectionData (I : Type*) [Fintype I] where
  /-- State or product domain used by the local construction. -/
  domain : Set Plane
  domain_open : IsOpen domain
  /-- Unperturbed vector field along the reference connection. -/
  X0 : Plane → Plane
  /-- Indexed perturbation fields used to vary the connection. -/
  Y : I → Plane → Plane
  /-- Defining scalar function for the regular arc. -/
  F : Plane → ℝ
  /-- Quantitative bound used by the accompanying estimates. -/
  K : Plane → ℝ
  /-- Nonnegative scalar weight of the polynomial time change. -/
  Z : Plane → ℝ
  X0_smooth : ContDiffOn ℝ ∞ X0 domain
  Y_smooth : ∀ b, ContDiffOn ℝ ∞ (Y b) domain
  F_smooth : ContDiffOn ℝ ∞ F domain
  K_smooth : ContDiffOn ℝ ∞ K domain
  Z_smooth : ContDiffOn ℝ ∞ Z domain
  cofactor_identity : ∀ z ∈ domain, fderiv ℝ F z (X0 z) = K z * F z
  Z_nonneg : ∀ z ∈ domain, 0 ≤ Z z
  /-- Reference arc parameterized on the given interval. -/
  curve : ℝ → Plane
  /-- Domain of the arc parameterization. -/
  arcDomain : Set ℝ
  arcDomain_open : IsOpen arcDomain
  interval_subset_arcDomain : Icc (0 : ℝ) 1 ⊆ arcDomain
  curve_smooth : ContDiffOn ℝ ∞ curve arcDomain
  curve_mem_domain : ∀ r ∈ arcDomain, curve r ∈ domain
  curve_injective : InjOn curve (Icc (0 : ℝ) 1)
  curve_regular : ∀ r ∈ Icc (0 : ℝ) 1, deriv curve r ≠ 0
  F_zero : ∀ r ∈ Icc (0 : ℝ) 1, F (curve r) = 0
  F_regular : ∀ r ∈ Icc (0 : ℝ) 1, fderiv ℝ F (curve r) ≠ 0
  /-- Coefficients of the second block in the registered path. -/
  gamma : ℝ → Plane
  gamma_integralCurve : IsIntegralCurve gamma (fun _ ↦ X0)
  gamma_injective : Function.Injective gamma
  gamma_range : range gamma = curve '' Ioo (0 : ℝ) 1
  gamma_regular : ∀ t, X0 (gamma t) ≠ 0
  gamma_atBot : Tendsto gamma atBot (𝓝 (curve 0))
  gamma_atTop : Tendsto gamma atTop (𝓝 (curve 1))
  X0_minus : X0 (curve 0) = 0
  X0_plus : X0 (curve 1) = 0
  /-- Unstable rate at the initial endpoint of the connection. -/
  lambdaMinus : ℝ
  /-- Magnitude of the stable rate at the initial endpoint. -/
  muMinus : ℝ
  /-- Unstable rate at the terminal endpoint of the connection. -/
  lambdaPlus : ℝ
  /-- Magnitude of the stable rate at the terminal endpoint. -/
  muPlus : ℝ
  lambdaMinus_pos : 0 < lambdaMinus
  muMinus_pos : 0 < muMinus
  lambdaPlus_pos : 0 < lambdaPlus
  muPlus_pos : 0 < muPlus
  tangent_minus : fderiv ℝ X0 (curve 0) (deriv curve 0) = lambdaMinus • deriv curve 0
  normal_minus : Module.End.HasEigenvalue (fderiv ℝ X0 (curve 0)).toLinearMap (-muMinus)
  tangent_plus : fderiv ℝ X0 (curve 1) (deriv curve 1) = (-muPlus) • deriv curve 1
  normal_plus : Module.End.HasEigenvalue (fderiv ℝ X0 (curve 1)).toLinearMap lambdaPlus
  Y_minus : ∀ b, Y b (curve 0) = 0
  Y_plus : ∀ b, Y b (curve 1) = 0
  Y_deriv_minus : ∀ b, fderiv ℝ (Y b) (curve 0) = 0
  Y_deriv_plus : ∀ b, fderiv ℝ (Y b) (curve 1) = 0
  /-- Physical cross-section transverse to the reference flow. -/
  crossSection : SeparatrixGap.SignedSection
  section_in_domain : crossSection.image ⊆ domain
  section_zero : crossSection.parametrization 0 = gamma 0
  section_transverse :
    X0 (gamma 0) 0 * (deriv crossSection.parametrization 0) 1 -
      X0 (gamma 0) 1 * (deriv crossSection.parametrization 0) 0 ≠ 0

namespace ConnectionData

variable {I : Type*} [Fintype I]

/-- The outgoing endpoint of the source oriented edge (§2.2–§2.3). -/
def pointMinus (D : ConnectionData I) : Plane := D.curve 0

/-- The incoming endpoint of the source oriented edge (§2.2–§2.3). -/
def pointPlus (D : ConnectionData I) : Plane := D.curve 1

/-- The closed regular edge, including its two saddles (§2.2–§2.3). Its compactness
follows from the continuity of `curve` on `[0,1]`. -/
def closedArc (D : ConnectionData I) : Set Plane := D.curve '' Icc (0 : ℝ) 1

/-- The open edge traversed by the complete reference orbit (§2.2–§2.3). -/
def openArc (D : ConnectionData I) : Set Plane := D.curve '' Ioo (0 : ℝ) 1

/-- The concentration time factor `h_T = 1 + T Z` (§2.3, lines 233–236).
It is at least one on the field domain when `T ≥ 0`; negative `T` is still a valid
argument of this total arithmetic definition but carries no positivity assertion. -/
def timeFactor (D : ConnectionData I) (T : ℝ) (z : Plane) : ℝ := 1 + T * D.Z z

/-- The actual perturbed field `X_(T,q)` (§2.3, lines 233–236), with the finite
sum interpreted as zero when the parameter type is empty. -/
def field (D : ConnectionData I) (T : ℝ) (q : I → ℝ) (z : Plane) : Plane :=
  D.timeFactor T z • D.X0 z + ∑ b, q b • D.Y b z

/-- The field divided by the positive time factor (§2.3, line 243).
The total inverse is used here; the time-change interpretation is only claimed later
on the field domain for `T ≥ 0`, where the denominator is nonzero. -/
def dividedField (D : ConnectionData I) (T : ℝ) (q : I → ℝ) (z : Plane) : Plane :=
  (D.timeFactor T z)⁻¹ • D.field T q z

/-- The unscaled cofactor along the original `X0`-time orbit (§2.3, line 243).
It is independent of both the concentration parameter and the perturbation parameters. -/
def cofactorAlong (D : ConnectionData I) (t : ℝ) : ℝ := D.K (D.gamma t)

/-- The normalized integrating factor from §2.3, lines 243–247. The oriented interval
integral handles negative times as well as positive ones, and gives value one at zero.
No integrability over the whole real line or endpoint estimate is part of this definition. -/
def integratingFactor (D : ConnectionData I) (t : ℝ) : ℝ :=
  Real.exp (-(∫ u in (0 : ℝ)..t, D.cofactorAlong u))

end ConnectionData
end Hilbert16.Melnikov

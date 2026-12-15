/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.InvariantSaddles
public import LeanPool.Hilbert16.Proof.Analysis.InjectiveOrbitRegular
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! Exact coordinate transfer for the source saddles and connections.
Source: §§2.2–2.3, lines 209–250; DAG node G05_HostReferenceCoordinates. -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.InvariantSaddles
open Hilbert16Target (Plane PolynomialVectorField fieldValue)

/-- The source pair coordinates as a continuous linear equivalence to the frozen plane. -/
def coordinatesEquiv : (ℝ × ℝ) ≃L[ℝ] Plane :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm

/-- Polynomial evaluation is smooth in the frozen plane. -/
theorem fieldValue_smooth (X : PolynomialVectorField) : ContDiff ℝ ∞ (fieldValue X) :=
  contDiff_pi.mpr (fun i ↦ (AnalyticOnNhd.eval_mvPolynomial (X i)).contDiff)

/-- A forward saddle in the source coordinates has the same signed eigenvalues in
the target plane. Source: §2.2, lines 209–213. The chain rule conjugates the two
derivatives. Apply the inverse diagonalizing equivalence to the two coordinate vectors,
then transfer them to Plane; invertibility preserves their nonvanishing. -/
theorem saddle_plane_eigenvalues (X : PolynomialVectorField) (p : ℝ × ℝ) (ν : ℝ)
    (h : HasForwardSaddleRatio (pairValue X) p ν) :
    ∃ mu lam : ℝ, mu < 0 ∧ 0 < lam ∧
      Module.End.HasEigenvalue (fderiv ℝ (fieldValue X) (coordinates p)).toLinearMap mu ∧
      Module.End.HasEigenvalue (fderiv ℝ (fieldValue X) (coordinates p)).toLinearMap lam := by
  obtain ⟨_, μ, rate, P, hμ, hrate, _, hdiag⟩ := h
  let C := coordinatesEquiv
  have hd : HasFDerivAt (pairValue X)
      (C.symm.toContinuousLinearMap.comp
        ((fderiv ℝ (fieldValue X) (C p)).comp C.toContinuousLinearMap)) p :=
    C.symm.hasFDerivAt.comp p
      (((fieldValue_smooth X).differentiable (by simp) (C p)).hasFDerivAt.comp p C.hasFDerivAt)
  have hconj (z : ℝ × ℝ) :
      fderiv ℝ (fieldValue X) (coordinates p) (C z) = C (fderiv ℝ (pairValue X) p z) := by
    rw [hd.fderiv]
    change _ = C (C.symm _)
    rw [C.apply_symm_apply]
    rfl
  have heig (a : ℝ) (z : ℝ × ℝ) (hz : z ≠ 0)
      (he : fderiv ℝ (pairValue X) p z = a • z) :
      Module.End.HasEigenvalue (fderiv ℝ (fieldValue X) (coordinates p)).toLinearMap a := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := C z)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · change fderiv ℝ (fieldValue X) (coordinates p) (C z) = a • C z
      rw [hconj, he, map_smul]
    · exact fun hzero ↦ hz (C.injective (hzero.trans (map_zero C).symm))
  refine ⟨-μ, rate, neg_neg_of_pos hμ, hrate, heig (-μ) (P.symm (1, 0)) ?_ ?_,
    heig rate (P.symm (0, 1)) ?_ ?_⟩
  · intro hz
    have := congrArg P hz
    simp at this
  · apply P.injective
    rw [hdiag, map_smul, P.apply_symm_apply]
    ext <;> simp
  · intro hz
    have := congrArg P hz
    simp at this
  · apply P.injective
    rw [hdiag, map_smul, P.apply_symm_apply]
    ext <;> simp

/-- Transfer and time-shift a complete source connection so that a specified point
is its time-zero center. Source: §2.3, lines 232–250. The point lies on the orbit
by the exact range identity. Compose the shifted curve with the continuous linear
coordinate equivalence; the chain rule and continuity preserve the ODE and both limits.
Local ODE uniqueness and injectivity give the required regularity. -/
theorem completeConnection_plane (X : PolynomialVectorField) (E : Set (ℝ × ℝ))
    (a b : ℝ × ℝ) (h : IsCompleteConnection (pairValue X) E a b)
    (z : Plane) (hz : z ∈ coordinates '' E) :
    ∃ γ : ℝ → Plane,
      IsIntegralCurve γ (fun _ ↦ fieldValue X) ∧
      (∀ t, γ t ∈ coordinates '' E) ∧
      (∀ t, fieldValue X (γ t) ≠ 0) ∧
      Tendsto γ atBot (𝓝 (coordinates a)) ∧
      Tendsto γ atTop (𝓝 (coordinates b)) ∧ γ 0 = z := by
  obtain ⟨_, _, _, η, hinj, hrange, hη, hback, hforward⟩ := h
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨t₀, rfl⟩ := hrange.symm ▸ hx
  let C := coordinatesEquiv
  let γ : ℝ → Plane := fun t ↦ C (η (t + t₀))
  have hγ : IsIntegralCurve γ (fun _ ↦ fieldValue X) := by
    intro t
    have ht := C.hasFDerivAt.comp_hasDerivAt t
      ((hη (t + t₀)).scomp t ((hasDerivAt_id t).add_const t₀))
    change HasDerivAt γ (C (1 • C.symm (fieldValue X (γ t)))) t at ht
    simpa only [one_smul, C.apply_symm_apply] using ht
  refine ⟨γ, hγ, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    exact ⟨η (t + t₀), hrange ▸ mem_range_self _, rfl⟩
  · apply Hilbert16.injectiveOrbit_regular (fieldValue X)
      ((fieldValue_smooth X).of_le (by simp)) γ hγ
    intro t u heq
    exact add_right_cancel (hinj (C.injective heq))
  · exact C.continuous.continuousAt.tendsto.comp
      (hback.comp (tendsto_atBot_add_const_right _ t₀ tendsto_id))
  · exact C.continuous.continuousAt.tendsto.comp
      (hforward.comp (tendsto_atTop_add_const_right _ t₀ tendsto_id))
  · simp [γ, C, coordinatesEquiv, coordinates]

end Hilbert16.InvariantSaddles

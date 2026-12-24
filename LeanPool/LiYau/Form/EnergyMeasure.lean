/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Core
public import LeanPool.LiYau.Form.EnergyPositive

/-! # Energy measures of bounded form elements by positive extension -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
namespace IsDirichlet
variable [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)

include h in
theorem core_majorizes (g : C_c(X, ℝ)) : ∃ f : D.coreSpace, 0 ≤ f.val + g := by
  obtain ⟨M,b⟩ :=
    g.hasCompactSupport.isCompact.exists_bound_of_continuousOn g.continuous.continuousOn
  obtain ⟨r,ψ,c,k,e,m,i,_⟩ := h.cutoff g.hasCompactSupport.isCompact isOpen_univ (subset_univ _)
  let a : D.coreSpace := ⟨⟨⟨ψ,c⟩,k⟩,r,e⟩
  refine ⟨|M| • a,CompactlySupportedContinuousMap.le_def.mpr fun x => ?_⟩
  change 0 ≤ |M| * ψ x + g x
  by_cases hx : x ∈ tsupport g
  · rw [show ψ x = 1 from i hx,mul_one]
    have k' : |g x| ≤ |M| := (b x hx).trans (le_abs_self _)
    linarith [(abs_le.mp k').1]
  rw [image_eq_zero_of_notMem_tsupport hx,add_zero]
  exact mul_nonneg (abs_nonneg _) (m x).1

include h in
theorem core_measure (L : D.coreSpace →ₗ[ℝ] ℝ)
    (hp : ∀ f : D.coreSpace, 0 ≤ f.val → 0 ≤ L f) :
    ∃ ν : Measure X, ν.Regular ∧ ∀ f : D.coreSpace, (∫ x, f.val x ∂ν) = L f := by
  let : PosSMulMono ℝ C_c(X, ℝ) := by
    refine PosSMulMono.of_smul_nonneg (α := ℝ) (β := C_c(X, ℝ)) ?_
    intro c hc f hf
    exact CompactlySupportedContinuousMap.le_def.mpr fun x =>
      mul_nonneg hc (CompactlySupportedContinuousMap.le_def.mp hf x)
  let C := PointedCone.positive ℝ C_c(X, ℝ)
  let P : C_c(X, ℝ) →ₗ.[ℝ] ℝ := ⟨D.coreSpace,L⟩
  have b : ∀ f : P.domain, (f : C_c(X, ℝ)) ∈ C → 0 ≤ P f :=
    fun f hf => hp f ((PointedCone.mem_positive ℝ C_c(X, ℝ)).mp hf)
  have m : ∀ g : C_c(X, ℝ), ∃ f : P.domain, (f : C_c(X, ℝ)) + g ∈ C := by
    intro g
    obtain ⟨f,hf⟩ := h.core_majorizes g
    exact ⟨f,(PointedCone.mem_positive ℝ C_c(X, ℝ)).mpr hf⟩
  obtain ⟨A,e,p⟩ := riesz_extension C P b m
  let B : C_c(X, ℝ) →ₚ[ℝ] ℝ := {
    toLinearMap := A
    monotone' := by
      intro f g hfg
      have j := p (g-f) ((PointedCone.mem_positive ℝ C_c(X, ℝ)).mpr (sub_nonneg.mpr hfg))
      rw [map_sub] at j
      exact sub_nonneg.mp j }
  exact ⟨RealRMK.rieszMeasure B,inferInstance,fun f =>
    (RealRMK.integral_rieszMeasure B f.val).trans (e f)⟩

variable {u v : F} {M : ℝ} (bu : ∀ᵐ x ∂μ, |D.j u x| ≤ M)

/-- The polarized energy functional on core test functions. -/
def coreEnergy (h : D.IsDirichlet) (bu : ∀ᵐ x ∂μ, |D.j u x| ≤ M) (v : F) :
    D.coreSpace →ₗ[ℝ] ℝ :=
  (D.energy u).toLinearMap.comp (h.coreMul bu) -
    (1/2:ℝ) • (D.energy v).toLinearMap.comp h.coreLift

theorem coreEnergy_eq (v : F) (f : D.coreSpace) :
    h.coreEnergy bu v f = D.energy u (h.coreMul bu f) - D.energy v (h.coreLift f) / 2 := by
  change D.energy u _ - (1/2:ℝ) * D.energy v _ = _
  ring

theorem coreEnergy_pos (hv : ∀ᵐ x ∂μ, D.j v x = (D.j u x) ^ 2)
    (f : D.coreSpace) (hf : 0 ≤ f.val) : 0 ≤ h.coreEnergy bu v f := by
  rw [h.coreEnergy_eq]
  apply h.energy_functional_nonneg hv _ (h.coreMul_ae bu f)
  filter_upwards [h.coreLift_ae f] with x hx
  rw [hx]
  exact CompactlySupportedContinuousMap.le_def.mp hf x

/-- The diagonal energy-measure identity on the common continuous core.
The argument uses no heat-kernel assumption. -/
theorem exists_energy_measure (hv : ∀ᵐ x ∂μ, D.j v x = (D.j u x) ^ 2) :
    ∃ ν : Measure X, ν.Regular ∧ ∀ f : D.coreSpace,
      (∫ x, f.val x ∂ν) = D.energy u (h.coreMul bu f) - D.energy v (h.coreLift f) / 2 := by
  obtain ⟨ν,r,e⟩ := h.core_measure _ (h.coreEnergy_pos bu hv)
  exact ⟨ν,r,fun f => (e f).trans (h.coreEnergy_eq bu v f)⟩

end IsDirichlet
end
end LiYau.FormData

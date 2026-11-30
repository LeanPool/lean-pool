/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Geometry.NominalFactorCofactors
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevFactorDerivatives
public import LeanPool.Hilbert16.Proof.Analysis.RegularLevelSide

/-! # The inward side of a nominal source section

Source: manuscript §2.3, lines 232–250, and §2.4, lines 253–274.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace Hilbert16
open HostSourceFamily HostSectionGaps Hilbert16Target

/-- The locally supplied inward orientation determines the sign of all nearby interior
section points. Source: §§2.3–2.4, fixed transverse sections. Proof: the active
source factor is regular on the open edge and vanishes at the section origin.
Its differential annihilates the nominal field by the cofactor identity. Since
the section tangent and field have nonzero determinant, its derivative along
the section is nonzero. Inward positive values make this derivative negative;
the two-sided scalar first-order expansion gives the assertion.
This is the local-hypothesis version of sourceNominalSectionSide; only an
arbitrarily small positive interval is used in its difference-quotient argument.
DAG: G11_SourceNominalSectionLocalSide. -/
theorem sourceNominalSectionLocalSide {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (D₀ : HostSectionGaps.Data d T) (k : Edge s)
    (hinward : ∃ a : ℝ, 0 < a ∧ ∀ t ∈ Ioo (0 : ℝ) a,
      finTwoArrowEquiv ℝ ((D₀.localData k).crossSection.parametrization t) ∈
        ChebyshevData.domain s) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      finTwoArrowEquiv ℝ ((D₀.localData k).crossSection.parametrization t) ∈
        ChebyshevData.domain s → 0 < t := by
  let S := (D₀.localData k).crossSection
  let E := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let F := ChebyshevGeometry.factor s (d.labeling.geometry.active k)
  let r := D₀.sectionPosition k
  let p := d.labeling.geometry.edge k r
  have hr := D₀.sectionPosition_mem k
  have h0 : (0 : ℝ) ∈ Ioo (-S.radius) S.radius := ⟨neg_neg_of_pos S.radius_pos, S.radius_pos⟩
  have hpoint : E (S.parametrization 0) = p := by
    rw [show S.parametrization 0 = edgePoint d k r from D₀.section_origin k]
    exact (finTwoArrowEquiv ℝ).apply_symm_apply _
  have hFsmooth : ContDiff ℝ ∞ F := by
    obtain ⟨hA, hB, hC, _⟩ := ChebyshevData.factor_derivatives s
    have hall (i : Fin 3) : ContDiff ℝ ∞ (ChebyshevGeometry.factor s i) := by
      fin_cases i
      · exact hA
      · exact hB
      · exact hC
    exact hall _
  have hF := (hFsmooth.differentiable (by simp) p).hasFDerivAt
  have hFzero : F p = 0 := d.labeling.geometry.edge_factor_zero k r ⟨hr.1.le, hr.2.le⟩
  have hFnz : fderiv ℝ F p ≠ 0 := by
    intro hzero
    obtain ⟨a, _, ha⟩ := d.labeling.geometry.edge_oriented k r ⟨hr.1.le, hr.2.le⟩
    have hgrad : ChebyshevGeometry.gradient s (d.labeling.geometry.active k) p = 0 := by
      change (fderiv ℝ F p (1, 0), fderiv ℝ F p (0, 1)) = 0
      rw [hzero]
      rfl
    apply d.labeling.geometry.edge_regular k r ⟨hr.1.le, hr.2.le⟩
    rw [hgrad] at ha
    change deriv (d.labeling.geometry.edge k) r = (0, 0)
    simpa [ChebyshevData.J] using ha
  let L := (fderiv ℝ F p).comp (E : Plane →L[ℝ] (ℝ × ℝ))
  have hphys : HasFDerivAt (fun w ↦ F (E w)) L (S.parametrization 0) := by
    have hh := hF
    rw [← hpoint] at hh
    simpa only [L, hpoint, Function.comp_def] using hh.comp _ E.hasFDerivAt
  have hLnz : L ≠ 0 := by
    intro hz
    apply hFnz
    apply ContinuousLinearMap.ext
    intro w
    have hh := congrArg (fun M : Plane →L[ℝ] ℝ ↦ M (E.symm w)) hz
    change fderiv ℝ F p (E (E.symm w)) = 0 at hh
    simpa only [E.apply_symm_apply, zero_apply] using hh
  let V := parameterField d T 0 (S.parametrization 0)
  let v := deriv S.parametrization 0
  have hLV : L V = 0 := by
    obtain ⟨K, _, hK⟩ := nominalFactorCofactors d T
    have hh := hK (d.labeling.geometry.active k) (S.parametrization 0)
    change fderiv ℝ (fun w ↦ F (E w)) (S.parametrization 0) V =
      K _ _ * F (E (S.parametrization 0)) at hh
    rw [hphys.fderiv, hpoint, hFzero, mul_zero] at hh
    exact hh
  have hdet : v 0 * V 1 - v 1 * V 0 ≠ 0 :=
    (D₀.localData k).transverse 0 (D₀.localData k).zero_mem 0 h0
  have hcoord (w : Plane) : L w = w 0 * L ![1, 0] + w 1 * L ![0, 1] := by
    have hw : w = w 0 • ![1, 0] + w 1 • ![0, 1] := by ext i; fin_cases i <;> simp
    conv_lhs => rw [hw, map_add, map_smul, map_smul]
    rfl
  have hLv : L v ≠ 0 := by
    intro hz
    have hVeq := hLV
    rw [hcoord] at hz hVeq
    have ha : L ![1, 0] * (v 0 * V 1 - v 1 * V 0) = 0 := by
      linear_combination V 1 * hz - v 1 * hVeq
    have hb : L ![0, 1] * (v 0 * V 1 - v 1 * V 0) = 0 := by
      linear_combination v 0 * hVeq - V 0 * hz
    have ha0 := (mul_eq_zero.mp ha).resolve_right hdet
    have hb0 := (mul_eq_zero.mp hb).resolve_right hdet
    apply hLnz
    apply ContinuousLinearMap.ext
    intro w
    rw [hcoord, ha0, hb0]
    simp
  let f := fun t ↦ F (E (S.parametrization t))
  have hf : HasDerivAt f (L v) 0 := hphys.comp_hasDerivAt 0
    ((S.parametrization_smooth.contDiffAt (isOpen_Ioo.mem_nhds h0)).differentiableAt
      (by simp)).hasDerivAt
  have hf0 : f 0 = 0 := by dsimp [f]; rw [hpoint, hFzero]
  have hdomainF (w : Plane) (hw : E w ∈ ChebyshevData.domain s) : F (E w) < 0 := by
    have hall (i : Fin 3) : ChebyshevGeometry.factor s i (E w) < 0 := by
      fin_cases i
      · exact hw.1
      · exact hw.2.1
      · exact hw.2.2
    exact hall _
  have hnegative : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < 0 := by
    obtain ⟨a, ha, hin⟩ := hinward
    filter_upwards [Ioo_mem_nhdsGT ha] with t ht
    exact hdomainF _ (hin t ht)
  filter_upwards [regularLevelSide hf hf0 hLv hnegative] with t ht hdom
  exact ht.mp (hdomainF _ hdom)

end Hilbert16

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
public import LeanPool.Hilbert16.Proof.Geometry.NominalEdgeTangency
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevFactorDerivatives
public import LeanPool.Hilbert16.Proof.Analysis.RegularLevelSide

/-! # The interior side of a nominal transverse section
Source: manuscript §2.4, lines 269–280.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.HostSourceFamily
open Hilbert16Target

/-- A nominal transverse section whose small positive inputs are interior has no
nearby interior points on its nonpositive side. Source: §2.4, lines 269–280.
The active factor vanishes at the section origin. Its derivative along the section
is nonzero: the nominal field is a scalar multiple of the rotated active gradient,
so a zero derivative would make the section-field determinant vanish. Negative
values on the positive side orient this regular defining function. Apply the
scalar negative-side lemma. Only the original edge and section are used.
DAG: G11_NominalSectionSide. -/
theorem nominalSectionSide {s : ℕ} (d : Data s) (T : ℝ) (k : Edge s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (σ : ℝ → Plane)
    (hσ : DifferentiableAt ℝ σ 0)
    (hσ0 : σ 0 = HostSectionGaps.edgePoint d k t)
    (htrans : deriv σ 0 0 * parameterField d T 0 (σ 0) 1 -
      deriv σ 0 1 * parameterField d T 0 (σ 0) 0 ≠ 0)
    (hright : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      (finTwoArrowEquiv ℝ) (σ x) ∈ ChebyshevData.domain s) :
    ∀ᶠ x in 𝓝 (0 : ℝ),
      (finTwoArrowEquiv ℝ) (σ x) ∈ ChebyshevData.domain s → 0 < x := by
  let g := d.labeling.geometry
  let i := g.active k
  let E := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let F := ChebyshevGeometry.factor s i
  let L := fderiv ℝ F (g.edge k t)
  let f : ℝ → ℝ := fun x ↦ F (E (σ x))
  have hFs (j : Fin 3) : ContDiff ℝ ∞ (ChebyshevGeometry.factor s j) := by
    obtain ⟨hA, hB, hC, _⟩ := ChebyshevData.factor_derivatives s
    fin_cases j
    · exact hA
    · exact hB
    · exact hC
  have hF : ContDiff ℝ ∞ F := hFs i
  have horigin : E (σ 0) = g.edge k t := by
    rw [hσ0]
    exact (finTwoArrowEquiv ℝ).apply_symm_apply _
  have hzero : f 0 = 0 := by
    change F (E (σ 0)) = 0
    rw [horigin]
    exact g.edge_factor_zero k t ht
  have hder : HasDerivAt f (L (E (deriv σ 0))) 0 := by
    have hd := ((hF.differentiable (by simp)).differentiableAt
      (x := E (σ 0))).hasFDerivAt.comp_hasDerivAt 0
      (E.hasFDerivAt.comp_hasDerivAt 0 hσ.hasDerivAt)
    simpa only [horigin, f, L, Function.comp_def] using! hd
  have hlin (w : ℝ × ℝ) : L w = w.1 * L (1, 0) + w.2 * L (0, 1) := by
    have hw : w = w.1 • (1, 0) + w.2 • (0, 1) := by ext <;> simp
    calc
      L w = L (w.1 • (1, 0) + w.2 • (0, 1)) := congrArg L hw
      _ = w.1 * L (1, 0) + w.2 * L (0, 1) := by
        rw [map_add, map_smul, map_smul]
        rfl
  obtain ⟨a, ha⟩ := nominalEdgeTangency d T k ht
  obtain ⟨b, _, hb⟩ := g.edge_oriented k t ht
  rw [hb, smul_smul] at ha
  have hfield : E (parameterField d T 0 (σ 0)) =
      (a * b) • ChebyshevData.J (ChebyshevGeometry.gradient s i (g.edge k t)) := by
    rw [hσ0]
    exact ha
  have hfirst : parameterField d T 0 (σ 0) 0 = (a * b) * (-L (0, 1)) :=
    congrArg Prod.fst hfield
  have hsecond : parameterField d T 0 (σ 0) 1 = (a * b) * L (1, 0) :=
    congrArg Prod.snd hfield
  have hregular : L (E (deriv σ 0)) ≠ 0 := by
    intro h
    apply htrans
    have h' := hlin (E (deriv σ 0))
    change L (E (deriv σ 0)) = deriv σ 0 0 * L (1, 0) +
      deriv σ 0 1 * L (0, 1) at h'
    rw [h] at h'
    rw [hfirst, hsecond]
    calc
      _ = (a * b) * (deriv σ 0 0 * L (1, 0) + deriv σ 0 1 * L (0, 1)) := by ring
      _ = 0 := by rw [← h', mul_zero]
  have hnegative (x : ℝ)
      (hx : (finTwoArrowEquiv ℝ) (σ x) ∈ ChebyshevData.domain s) : f x < 0 := by
    change ChebyshevGeometry.factor s i ((finTwoArrowEquiv ℝ) (σ x)) < 0
    have hfact (j : Fin 3) :
        ChebyshevGeometry.factor s j ((finTwoArrowEquiv ℝ) (σ x)) < 0 := by
      fin_cases j
      · exact hx.1
      · exact hx.2.1
      · exact hx.2.2
    exact hfact i
  have hside := regularLevelSide hder hzero hregular (hright.mono hnegative)
  exact hside.mono (fun x hx hdom ↦ hx.mp (hnegative x hdom))

end Hilbert16.HostSourceFamily

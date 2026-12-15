/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.Additive
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ProcessEnvironment
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.RecoveryAE
public import LeanPool.LPPCommonDirection.LPP_Foundations.Analysis.LatticeMajorant
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.RecoveryAntidiagonal
public import LeanPool.LPPCommonDirection.LPP_Foundations.Statements.ShapeDefinitions
import Mathlib.Tactic

/-!
# The shape lies below the cocycle drift

Fixed-ray limits of a recovering additive field give a linear upper bound on a uniformly
approximated homogeneous shape. This comparison identifies supporting drifts in the proof of
Theorem A.4(a) of arXiv:1908.09040v3.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability
open scoped NNReal Topology

namespace LPP.Busemann

/-- A recovering additive field whose fixed integer-ray limits have linear rates
majorizes any uniformly approximating homogeneous shape. -/
theorem ae_shape_below_drift_of_fixed_ray_limits
    (μ : Measure ℝ)
    (P : Measure ProcessSample)
    (hMarginal : P.map processEnvironment = environmentLaw μ)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (B : Lattice → Lattice → ProcessSample → ℝ)
    (hAdd : ∀ᵐ s ∂P, isAdditive (fun x y => B x y s))
    (hRec : recoversWeightMapAE P processEnvironment B)
    (u : Fin 2 → ProcessSample → ℝ)
    (hRay : ∀ᵐ s ∂P, ∀ d : ℕ × ℕ, Tendsto
      (fun n : ℕ => B 0 (n • ((d.1 : ℤ), (d.2 : ℤ))) s / (n : ℝ)) atTop
      (𝓝 (u 0 s * (d.1 : ℝ) + u 1 s * (d.2 : ℝ)))) :
    ∀ᵐ s ∂P, ∀ z : Quadrant,
      g z ≤ u 0 s * (z.1 : ℝ) + u 1 s * (z.2 : ℝ) := by
  classical
  have hhom (c : ℝ≥0) (z : Quadrant) :
      g (c * z.1, c * z.2) = (c : ℝ) * g z := hShape.2.1 c z
  have hcont : Continuous g := hShape.1
  have hShapeP : ∀ᵐ s ∂P, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ d : ℕ × ℕ,
      N ≤ d.1 + d.2 →
        |lastPassage (processEnvironment s) 0 d -
          g ((d.1 : ℝ≥0), (d.2 : ℝ≥0))| ≤ ε * ((d.1 + d.2 : ℕ) : ℝ) := by
    have hMP : MeasurePreserving processEnvironment P (environmentLaw μ) :=
      ⟨measurable_fst, hMarginal⟩
    exact hMP.quasiMeasurePreserving.ae hShape.2.2.2
  filter_upwards [hAdd, hRec, hShapeP, hRay] with s hAddS hRecS hShapeS hRayS
  have hLastPassageLe (d : ℕ × ℕ) :
      lastPassage (processEnvironment s) 0 d ≤
        B 0 ((d.1 : ℤ), (d.2 : ℤ)) s := by
    have hd := (LPP.lastPassage_antidiagonal_comparison_and_attainment
      (processEnvironment s) (fun x y => B x y s) hAddS hRecS 0 (d.1 + d.2)).1 d rfl
    simpa only [zero_add] using hd
  have hShapeRay (d : ℕ × ℕ) :
      Tendsto (fun n : ℕ =>
        lastPassage (processEnvironment s) 0 (n * d.1, n * d.2) / (n : ℝ))
        atTop (𝓝 (g ((d.1 : ℝ≥0), (d.2 : ℝ≥0)))) := by
    by_cases hd : d.1 + d.2 = 0
    · have hd1 : d.1 = 0 := by omega
      have hd2 : d.2 = 0 := by omega
      have hg0 : g ((0 : ℝ≥0), (0 : ℝ≥0)) = 0 := by
        have h := hhom 0 ((0 : ℝ≥0), (0 : ℝ≥0))
        simpa using h
      simp [hd1, hd2, hg0]
    · have hdpos : 0 < d.1 + d.2 := by omega
      apply Metric.tendsto_atTop.2
      intro ε hε
      let L : ℝ := (d.1 + d.2 : ℕ)
      have hL : 0 < L := Nat.cast_pos.mpr hdpos
      obtain ⟨N, hbound⟩ := hShapeS (ε / (2 * L)) (by positivity)
      let N' := max N 1
      refine ⟨N', fun n hn => ?_⟩
      have hnN : N ≤ n := (le_max_left N 1).trans hn
      have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
      have hlevel : N ≤ n * d.1 + n * d.2 := by
        rw [← Nat.mul_add]
        exact hnN.trans (Nat.le_mul_of_pos_right n hdpos)
      have hhomn := hhom (n : ℝ≥0) ((d.1 : ℝ≥0), (d.2 : ℝ≥0))
      simp only [← Nat.cast_mul, NNReal.coe_natCast] at hhomn
      have h := hbound (n * d.1, n * d.2) hlevel
      rw [hhomn, ← Nat.mul_add, Nat.cast_mul] at h
      have herr : lastPassage (processEnvironment s) 0 (n * d.1, n * d.2) /
            (n : ℝ) - g ((d.1 : ℝ≥0), (d.2 : ℝ≥0)) =
          (lastPassage (processEnvironment s) 0 (n * d.1, n * d.2) -
            (n : ℝ) * g ((d.1 : ℝ≥0), (d.2 : ℝ≥0))) / (n : ℝ) := by
        rw [sub_div, mul_div_cancel_left₀ _ hnR.ne']
      rw [Real.dist_eq, herr, abs_div, abs_of_pos hnR, div_lt_iff₀ hnR]
      calc
        _ ≤ ε / (2 * L) * ((n : ℝ) * L) := h
        _ = ε / 2 * (n : ℝ) := by field_simp [hL.ne']
        _ < ε * (n : ℝ) := mul_lt_mul_of_pos_right (by linarith) hnR
  let G : ℕ × ℕ → ℝ := fun d => g ((d.1 : ℝ≥0), (d.2 : ℝ≥0))
  let C : ℕ × ℕ → ℝ := fun d =>
    u 0 s * (d.1 : ℝ) + u 1 s * (d.2 : ℝ)
  have hdom (d : ℕ × ℕ) : G d ≤ C d := by
    have hRayShapeD := hShapeRay d
    have hRayD := hRayS d
    have hpointwise (n : ℕ) :
        lastPassage (processEnvironment s) 0 (n * d.1, n * d.2) / (n : ℝ) ≤
          B 0 (n • ((d.1 : ℤ), (d.2 : ℤ))) s / (n : ℝ) := by
      have hraw := hLastPassageLe (n * d.1, n * d.2)
      have hcast : (((n * d.1 : ℕ) : ℤ), ((n * d.2 : ℕ) : ℤ)) =
          n • ((d.1 : ℤ), (d.2 : ℤ)) := by
        ext <;> simp [Nat.cast_mul]
      rw [hcast] at hraw
      exact div_le_div_of_nonneg_right hraw (Nat.cast_nonneg n)
    have hlim := le_of_tendsto_of_tendsto hRayShapeD hRayD
      (Eventually.of_forall hpointwise)
    change g ((d.1 : ℝ≥0), (d.2 : ℝ≥0)) ≤
      u 0 s * (d.1 : ℝ) + u 1 s * (d.2 : ℝ)
    exact hlim
  have hhomScalar (c : ℝ≥0) (z : Quadrant) :
      g (c • z) = (c : ℝ) * g z := by
    change g (c * z.1, c * z.2) = (c : ℝ) * g z
    exact hhom c z
  have hshape0 : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ d : ℕ × ℕ,
      N ≤ d.1 + d.2 →
        |G d - g ((d.1 : ℝ≥0), (d.2 : ℝ≥0))| ≤
          ε * ((d.1 + d.2 : ℕ) : ℝ) := by
    intro ε hε
    refine ⟨0, fun d _ => ?_⟩
    simp only [G, Nat.cast_add, sub_self, abs_zero]
    positivity
  have hcenter : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ d : ℕ × ℕ,
      N ≤ d.1 + d.2 →
        |C d - (u 0 s * (d.1 : ℝ) + u 1 s * (d.2 : ℝ))| ≤
          ε * ((d.1 + d.2 : ℕ) : ℝ) := by
    intro ε hε
    refine ⟨0, fun d _ => ?_⟩
    simp only [C, Fin.isValue, Nat.cast_add, sub_self, abs_zero]
    positivity
  exact LPP.quadrant_majorant_of_uniform_lattice_bounds g hcont hhomScalar
    G C (u 0 s) (u 1 s) hdom hshape0 hcenter

end LPP.Busemann

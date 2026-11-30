/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

/-! # Local intersections of transverse curves -/

@[expose] public section

open Set Filter
open scoped Topology

namespace Hilbert16.SeparatrixGap

/-- Two planar C¹ curves with the same center and linearly independent velocities
have only that intersection in some product of time intervals.

Source: the local crossing argument in §2.3 lines 232–250, expanded in
G05_ReferenceConnectionLocalSection. Apply the inverse function theorem to
`(t,s) ↦ γ(t) - σ(s)`. Its derivative has columns `γ'(0)` and `-σ'(0)`, and the
nonzero determinant gives an injective, hence bijective linear endomorphism.
A ball in the injective source contains the product of two sufficiently small
intervals. Equality of curve values forces both parameters to be zero. -/
theorem transverseCurves_localIntersection
    (γ σ : ℝ → (Fin 2 → ℝ))
    (hγ : ContDiffAt ℝ 1 γ 0) (hσ : ContDiffAt ℝ 1 σ 0)
    (hcenter : σ 0 = γ 0)
    (hdet : deriv σ 0 0 * deriv γ 0 1 - deriv σ 0 1 * deriv γ 0 0 ≠ 0) :
    ∃ δ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧
      ∀ t ∈ Ioo (-δ) δ, ∀ s ∈ Ioo (-ρ) ρ,
        γ t = σ s → t = 0 := by
  let v := deriv γ 0
  let w := deriv σ 0
  let A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    (ContinuousLinearMap.proj 0).smulRight v -
      (ContinuousLinearMap.proj 1).smulRight w
  have hker : ∀ x, A x = 0 → x = 0 := by
    intro x hx
    have h0 : x 0 * v 0 - x 1 * w 0 = 0 := congrFun hx 0
    have h1 : x 0 * v 1 - x 1 * w 1 = 0 := congrFun hx 1
    have hx0 : x 0 * (w 0 * v 1 - w 1 * v 0) = 0 := by
      linear_combination w 0 * h1 - w 1 * h0
    have hx1 : x 1 * (w 0 * v 1 - w 1 * v 0) = 0 := by
      linear_combination v 0 * h1 - v 1 * h0
    have hzero0 := (mul_eq_zero.mp hx0).resolve_right hdet
    have hzero1 := (mul_eq_zero.mp hx1).resolve_right hdet
    ext i
    fin_cases i <;> assumption
  have hinj : Function.Injective A := by
    intro x y hxy
    have hz : A (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    exact sub_eq_zero.mp (hker _ hz)
  let e : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
    (LinearEquiv.ofBijective A.toLinearMap
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  let F := fun x : Fin 2 → ℝ ↦ γ (x 0) - σ (x 1)
  have hF : ContDiffAt ℝ 1 F 0 :=
    (hγ.comp 0 (contDiffAt_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0 0)).sub
      (hσ.comp 0 (contDiffAt_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1 0))
  have hγd : HasFDerivAt (fun x : Fin 2 → ℝ ↦ γ (x 0))
      ((ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight v) 0 := by
    convert (hγ.differentiableAt one_ne_zero).hasDerivAt.hasFDerivAt.comp
      (0 : Fin 2 → ℝ) (hasFDerivAt_apply (𝕜 := ℝ) 0 (0 : Fin 2 → ℝ)) using 1 <;> rfl
  have hσd : HasFDerivAt (fun x : Fin 2 → ℝ ↦ σ (x 1))
      ((ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight w) 0 := by
    convert (hσ.differentiableAt one_ne_zero).hasDerivAt.hasFDerivAt.comp
      (0 : Fin 2 → ℝ) (hasFDerivAt_apply (𝕜 := ℝ) 1 (0 : Fin 2 → ℝ)) using 1 <;> rfl
  have hdF : HasFDerivAt F (e : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) 0 := by
    exact hγd.sub hσd
  let H := hF.toOpenPartialHomeomorph F hdF one_ne_zero
  have hmem : (0 : Fin 2 → ℝ) ∈ H.source :=
    hF.mem_toOpenPartialHomeomorph_source hdF one_ne_zero
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (H.open_source.mem_nhds hmem)
  refine ⟨r, r, hr, hr, fun t ht s hs heq ↦ ?_⟩
  have hts : (![t, s] : Fin 2 → ℝ) ∈ H.source := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr]
    intro i
    fin_cases i
    · exact abs_lt.mpr ht
    · exact abs_lt.mpr hs
  have hsame : H (![t, s]) = H 0 := by
    change γ t - σ s = γ 0 - σ 0
    rw [heq, hcenter, sub_self, sub_self]
  have hzero := H.injOn hts hmem hsame
  exact congrFun hzero 0

end Hilbert16.SeparatrixGap

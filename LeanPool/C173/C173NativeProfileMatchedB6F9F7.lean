/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileMatchedRootSpringJets
public import LeanPool.C173.C173NativeProfileMatchedF9ReducedAnchor
public import LeanPool.C173.C173NativeSpringPositiveScalarF7Secant

/-! # The exact tested local F7 conclusion from the matched B6/F9 chart -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace C173.Call47

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The bridge from an actual strict F6 test on the F9 K column to the
genuine local F7 secant, using the real checked differentiation of the
matched chart, F9, and no fitted spring coefficient premise. -/
theorem nativeProfile_matched_B6_F9_F7 {α κ T r L : ℝ}
    {fR : ℝ → E} {fS : NativeGraphParams → E} {A U K q : E}
    (χ : ℝ × ℝ → NativeGraphParams) (hχ₀ : χ (0, κ) = (α, κ, 0))
    (hχ : ContDiffAt ℝ 5 χ (0, κ)) (hS : ContDiffAt ℝ 5 fS (α, κ, 0))
    (hAxis : ∀ᶠ k in 𝓝 κ, fS (χ (0, k)) = fR 0)
    (hFirst : ∀ᶠ k in 𝓝 κ, HasDerivAt (fun g ↦ fS (χ (g, k))) U 0)
    (hr : 0 < r) (hL : 0 ≤ L)
    (hMatch : ∀ᶠ z in 𝓝 ((0, κ) : ℝ × ℝ),
      χ z ∈ Metric.closedBall (α, κ, 0) r ∧ (χ z).2.1 = z.2 ∧
        nativeRegularReadout A U (fS (χ z)) = nativeRegularReadout A U (fR z.1))
    (hInv : ∀ x ∈ Metric.closedBall (α, κ, 0) r, ∀ y ∈ Metric.closedBall (α, κ, 0) r,
      x.2.1 = y.2.1 → nativeProfileRegularDist x y ≤
        L * ‖nativeRegularReadout A U (fS x) - nativeRegularReadout A U (fS y)‖)
    (hF9 : nativeProfileF9Uniform α κ T fR fS A U K q)
    (probe : E →L[ℝ] ℝ) (hA : probe A = 0) (hU : probe U = 0) (hK : 0 < probe K) :
    let F (z : ℝ × ℝ) := fS (χ z)
    let P (z : ℝ × ℝ) := fderiv ℝ F z (0, 1)
    let P₁ (z : ℝ × ℝ) := fderiv ℝ P z (1, 0)
    let P₂ (z : ℝ × ℝ) := fderiv ℝ P₁ z (1, 0)
    0 < probe ((1/2 : ℝ) • P₂ (0, κ)) ∧ ContinuousAt P₂ (0, κ) ∧
      (∀ᶠ k in 𝓝 κ, P (0, k) = 0 ∧ P₁ (0, k) = 0) ∧
      (∀ᶠ p in 𝓝 ((0, κ) : ℝ × ℝ),
        HasDerivAt (fun g ↦ P (g, p.2)) (P₁ p) p.1 ∧
        HasDerivAt (fun g ↦ P₁ (g, p.2)) (P₂ p) p.1) ∧
      (∀ᶠ p in 𝓝 ((0, κ) : ℝ × ℝ), 0 < p.1 → HasDerivAt (fun k ↦ F (p.1, k)) (P p) p.2) ∧
      ∃ ε > 0, ∃ c > 0, ∀ g ∈ Icc 0 ε, ∀ k ∈ Icc (κ-ε) (κ + ε),
        c * g ^ 2*|k-κ| ≤ |probe (F (g, k))-probe (F (g, κ))| := by
  let F (z : ℝ × ℝ) := fS (χ z)
  let P (z : ℝ × ℝ) := fderiv ℝ F z (0, 1)
  let P₁ (z : ℝ × ℝ) := fderiv ℝ P z (1, 0)
  let P₂ (z : ℝ × ℝ) := fderiv ℝ P₁ z (1, 0)
  have hFS : ContDiffAt ℝ 5 fS (χ (0, κ)) := hχ₀.symm ▸ hS
  have hF : ContDiffAt ℝ 5 F (0, κ) := hFS.comp _ hχ
  obtain ⟨hC, h0, hD, hDA⟩ := nativeProfile_matched_root_spring_jets F (fR 0) U hF hAxis hFirst
  have hKline : ∀ᶠ p in 𝓝 ((0, κ) : ℝ × ℝ), 0 < p.1 →
      HasDerivAt (fun k ↦ F (p.1, k)) (P p) p.2 := hDA.mono (fun _ h _ ↦ h)
  have hRead := nativeProfile_matched_F9_reduced_anchor hF9 probe hA hU χ P P₁ P₂ hr hL
    hMatch hInv hC h0 hD hKline
  have hPos : 0 < probe ((1/2 : ℝ) • P₂ (0, κ)) := hRead.symm ▸ hK
  exact ⟨hPos, hC, h0, hD, hKline,
    C173.SpringBridge.native_spring_local_F7_secant_from_positive_scalar_anchor
      F P P₁ P₂ probe hPos hC h0 hD hKline⟩

end C173.Call47

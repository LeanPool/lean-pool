/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.FixedJetBranchBound
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Normal variation along a family represented by fixed-jet graphs

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 232–249;
the moving-coordinate and distance comparison in the endpoint Melnikov estimate.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace Hilbert16

/-- A local graph representation transfers the fixed-jet estimate to the actual family.
Source: §2.3, lines 232–249, expanding the endpoint argument of G06A.

Proof: apply `fixedJetBranchBound` to the singleton graph family. The radial coordinate
is the first projection through the fixed inverse frame. It is differentiable whenever
the given family is, and its reference value tends to zero. At each sufficiently remote
index, the graph identity holds on a parameter neighborhood; this neighborhood may
depend on the index. Derivative congruence and moving-coordinate cancellation give the
normal bound `CF * norm(v) * rho^2`. The inverse frame bounds `abs(rho)` by its operator
norm times the reference distance. Squaring and taking the eventual bound proves Big-O.
No uniform parameter neighborhood along the infinite tail is required. -/
theorem fixedJetBranchAsymptotics
    {Q E α : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Set Q) (a : ℝ) (g : Q → ℝ → ℝ) (p : E)
    (L : (ℝ × ℝ) ≃L[ℝ] E) (F : E → ℝ) (σ : ℝ)
    (hW : IsOpen W) (h0 : (0 : Q) ∈ W) (ha : 0 < a)
    (hσ : σ = 1 ∨ σ = -1)
    (hg : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ g z.1 z.2) (W ×ˢ Ioo (-a) a))
    (hg0 : ∀ q ∈ W, g q 0 = 0) (hgr0 : ∀ q ∈ W, deriv (g q) 0 = 0)
    (hF : ∀ q ∈ W, ∀ r ∈ Ioo (-a) a, ContDiffAt ℝ ∞ F (p + L (r, g q r)))
    (hzero : ∃ b : ℝ, 0 < b ∧ ∀ r : ℝ,
      0 < σ * r → |r| < b → F (p + L (r, g 0 r)) = 0)
    (l : Filter α) (eta : Q → α → E) (gamma : α → E)
    (hlim : Tendsto gamma l (𝓝 p))
    (href : ∀ᶠ t in l, eta 0 t = gamma t)
    (hdiff : ∀ᶠ t in l, DifferentiableAt ℝ (fun q ↦ eta q t) 0)
    (hgraph : ∀ᶠ t in l,
      (∀ᶠ q in 𝓝 (0 : Q),
        eta q t = p + L ((L.symm (eta q t - p)).1,
          g q (L.symm (eta q t - p)).1)) ∧
      0 ≤ σ * (L.symm (eta 0 t - p)).1)
    (v : Q) :
    Asymptotics.IsBigO l (fun t ↦ fderiv ℝ (fun q ↦ F (eta q t)) 0 v)
      (fun t ↦ ‖gamma t - p‖ ^ 2) := by
  obtain ⟨δ, Cκ, CF, hδ, _, _, hCF, _, hmoving⟩ :=
    fixedJetBranchBound (ι := Unit) (fun _ ↦ W) (fun _ ↦ a) (fun _ ↦ g)
      (fun _ ↦ p) (fun _ ↦ L) (fun _ ↦ F) (fun _ ↦ σ)
      (fun _ ↦ hW) (fun _ ↦ h0) (fun _ ↦ ha) (fun _ ↦ hσ)
      (fun _ ↦ hg) (fun _ ↦ hg0) (fun _ ↦ hgr0)
      (fun _ ↦ hF) (fun _ ↦ hzero)
  let ρ : Q → α → ℝ := fun q t ↦ (L.symm (eta q t - p)).1
  have hproj : Continuous (fun z : E ↦ (L.symm (z - p)).1) :=
    (L.symm.continuous.comp (continuous_id.sub continuous_const)).fst
  have hrref : Tendsto (fun t ↦ (L.symm (gamma t - p)).1) l (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, map_zero, Prod.fst_zero] using
      hproj.continuousAt.tendsto.comp hlim
  have hrlim : Tendsto (fun t ↦ ρ 0 t) l (𝓝 0) :=
    hrref.congr' (href.mono (fun t ht ↦ by simp only [ρ, ht]))
  have hrsmall : ∀ᶠ t in l, |ρ 0 t| ≤ δ := by
    have h := hrlim.eventually (Ioo_mem_nhds (neg_neg_of_pos hδ) hδ)
    exact h.mono (fun t ht ↦ (abs_lt.mpr ht).le)
  refine Asymptotics.IsBigO.of_bound
    (CF * ‖v‖ * ‖(L.symm : E →L[ℝ] ℝ × ℝ)‖ ^ 2) ?_
  filter_upwards [href, hdiff, hgraph, hrsmall] with t ht hdt hgt hrt
  have hρ : DifferentiableAt ℝ (fun q ↦ ρ q t) 0 :=
    (L.symm.differentiableAt.comp 0 (hdt.sub_const p)).fst
  have hbound := (hmoving () (fun q ↦ ρ q t) hρ hrt hgt.2).2.2 v
  have heq : (fun q ↦ F (eta q t)) =ᶠ[𝓝 (0 : Q)]
      (fun q ↦ F (p + L (ρ q t, g q (ρ q t)))) :=
    hgt.1.mono (fun q hq ↦ congrArg F hq)
  rw [heq.fderiv_eq]
  have hrnorm : |ρ 0 t| ≤ ‖(L.symm : E →L[ℝ] ℝ × ℝ)‖ * ‖gamma t - p‖ := by
    simpa only [ρ, ht, Real.norm_eq_abs] using
      (norm_fst_le (L.symm (gamma t - p))).trans
        ((L.symm : E →L[ℝ] ℝ × ℝ).le_opNorm (gamma t - p))
  have hrsq : (ρ 0 t) ^ 2 ≤
      (‖(L.symm : E →L[ℝ] ℝ × ℝ)‖ * ‖gamma t - p‖) ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg (ρ 0 t))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hrnorm
  simpa only [Real.norm_eq_abs, abs_pow, abs_norm, mul_pow, mul_assoc] using
    hbound.trans (mul_le_mul_of_nonneg_left hrsq (mul_nonneg hCF (norm_nonneg v)))

end Hilbert16

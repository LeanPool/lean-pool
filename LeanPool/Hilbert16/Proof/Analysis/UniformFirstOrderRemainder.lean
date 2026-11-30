/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform first-order remainder on a compact convex set

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4,
lines 265–267 (variational equation) and 269–274 (regular transitions);
`coord/PROOF_ROUTE.md`, Section 2, item 4. DAG node: `G09D_UniformFirstOrderRemainder`.

This is the compact-uniform C¹ estimate used in the source route to prove local
initial-state differentiability of the ODE solution map. The manuscript omits this
analytic step; the proof below expands it using continuity of the ordinary Fréchet
derivative and the convex mean-value inequality.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace Hilbert16

/-- The first-order Fréchet remainder of a C¹ map is uniformly small relative to the
increment on a compact convex subset of its open domain.

Source: §2.4, lines 265–267 and 269–274, of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`; `coord/PROOF_ROUTE.md`,
Section 2, item 4; the six proof steps of `G09D_UniformFirstOrderRemainder`.

The radius is chosen before both endpoints, so it is uniform in the base point and
in every vector direction. The derivative is Mathlib's ordinary `fderiv` on the
open domain. Empty or singleton sets, equal endpoints, and compact convex sets with
empty interior are allowed. Neither normed space is assumed complete or
finite-dimensional; only C¹ regularity is needed.

Proof (to be formalized in stage 3):

1. Put `A(z)=fderiv ℝ f z`. For `z∈Ω`, openness upgrades the C¹-on-Ω hypothesis
   to C¹ at `z`, hence ordinary differentiability there. The existing leaf
   `M_G01Q_ContinuousFDerivOn`, with differentiability order one, gives continuity
   of `A` on `Ω`; restrict this continuity to `B⊆Ω`.

2. Fix `ε>0`. Apply the general Heine–Cantor declaration registered by
   `M_G11_HeineCantor` to `A` on the compact set `B`, with codomain `E →L[ℝ] F`.
   The general metric characterization registered by `M_G11_UniformContinuityMetric`
   gives `δ>0` such that `u,v∈B` and `‖u-v‖<δ` imply `‖A(u)-A(v)‖<ε`.
   The registered declarations apply to these normed spaces even though the leaves'
   prose records scalar specializations. This choice precedes the endpoints.

3. Fix `x,y∈B` with `‖y-x‖<δ`. Their segment `S=segment ℝ x y` is convex,
   contains both endpoints, and lies in `B⊆Ω`. Each `z∈S` can be written
   `z=x+θ•(y-x)` with `0≤θ≤1`, so `‖z-x‖=θ*‖y-x‖≤‖y-x‖<δ`.
   Step 2 gives `‖A(z)-A(x)‖≤ε` throughout this segment.

4. With `x` fixed, define `g(z)=f(z)-A(x)(z)`. Subtraction of the derivative of
   `f` and the derivative of the continuous linear map `A(x)` gives
   `HasFDerivAt g (A(z)-A(x)) z` at every `z∈S`. Therefore the ordinary derivative
   of `g` has norm at most `ε` there. This does not differentiate `A`.

5. Apply `M_G09A2_ConvexDerivativeBound` to `g` on `S` with bound `ε` and endpoints
   `x,y`. It yields `‖g(y)-g(x)‖≤ε*‖y-x‖`. Only the segment is used: the derivative
   difference need not be bounded by `ε` on points of `B` farther from `x`.

6. Linearity gives `A(x)(y)-A(x)(x)=A(x)(y-x)`. Rearrange the endpoint difference
   of `g` to obtain the asserted remainder. The same positive `δ` works for all
   endpoints. For an empty `B` the claim is vacuous; for `x=y` both sides vanish.
   No division by the increment or additional regularity hypothesis is needed.
-/
theorem uniformFirstOrderRemainder
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω B : Set E) (f : E → F)
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω)
    (hB : IsCompact B) (hBconv : Convex ℝ B) (hBΩ : B ⊆ Ω) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ B, ∀ y ∈ B, ‖y - x‖ < δ →
        ‖f y - f x - (fderiv ℝ f x) (y - x)‖ ≤ ε * ‖y - x‖ := by
  intro ε hε
  have hcont : ContinuousOn (fderiv ℝ f) B :=
    (hf.continuousOn_fderiv_of_isOpen hΩ (le_refl 1)).mono hBΩ
  obtain ⟨δ, hδ, hδA⟩ := Metric.uniformContinuousOn_iff.mp
    (hB.uniformContinuousOn_of_continuous hcont) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxy
  have hseg : segment ℝ x y ⊆ B := hBconv.segment_subset hx hy
  have hdiff (z : E) (hz : z ∈ segment ℝ x y) : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hΩ.mem_nhds (hBΩ (hseg hz)))).differentiableAt_one
  have hbound (z : E) (hz : z ∈ segment ℝ x y) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ ε := by
    apply le_of_lt
    rw [← dist_eq_norm]
    apply hδA z (hseg hz) x hx
    rw [dist_eq_norm]
    exact (norm_sub_le_of_mem_segment hz).trans_lt hxy
  let g : E → F := fun z ↦ f z - (fderiv ℝ f x) z
  have hg (z : E) (hz : z ∈ segment ℝ x y) :
      HasFDerivAt g (fderiv ℝ f z - fderiv ℝ f x) z :=
    (hdiff z hz).hasFDerivAt.sub (fderiv ℝ f x).hasFDerivAt
  have hmean := (convex_segment (𝕜 := ℝ) x y).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hg z hz).differentiableAt)
    (fun z hz ↦ by rw [(hg z hz).fderiv]; exact hbound z hz)
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  calc
    ‖f y - f x - (fderiv ℝ f x) (y - x)‖ = ‖g y - g x‖ := by
      simp only [g, map_sub]
      congr 1
      abel
    _ ≤ ε * ‖y - x‖ := hmean

end Hilbert16

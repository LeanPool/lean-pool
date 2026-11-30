/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The original vector field in tube inverse coordinates

Source: §2.4, lines 269–280 of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`;
the derivative calculation in step 9 of `G11A_EmbeddedRegularTube`.
-/

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace Hilbert16

/-- The differential of an actual smooth tube inverse sends its original field to
unit physical time and zero transverse velocity.

Source: the regular tube argument omitted in source §2.4, expanded in G11A step 9.
For times near `t`, the inverse identity reads `e.symm(p,Ψ(p,u,r))=(p,(u,r))`.
Differentiate this identity. The chain rule on its left uses the given original ODE;
the right derivative is `(0,(1,0))`. Uniqueness of derivatives proves the formula.
No existence or global invertibility of a flow is assumed beyond the supplied chart.
-/
theorem tubeInverseVector
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (V : Set Q) (I J : Set ℝ) (hI : IsOpen I)
    (X : Q → (ℝ × ℝ) → (ℝ × ℝ)) (Ψ : Q → ℝ → ℝ → ℝ × ℝ)
    (e : OpenPartialHomeomorph (Q × (ℝ × ℝ)) (Q × (ℝ × ℝ)))
    (hsource : e.source = V ×ˢ (I ×ˢ J))
    (hforward : ∀ z ∈ e.source, e z = (z.1, Ψ z.1 z.2.1 z.2.2))
    (hinverse : ContDiffOn ℝ ∞ e.symm e.target)
    (hode : ∀ p ∈ V, ∀ t ∈ I, ∀ r ∈ J,
      HasDerivAt (fun u ↦ Ψ p u r) (X p (Ψ p t r)) t)
    (p : Q) (hp : p ∈ V) (t : ℝ) (ht : t ∈ I) (r : ℝ) (hr : r ∈ J) :
    fderiv ℝ e.symm (p, Ψ p t r) (0, X p (Ψ p t r)) = (0, (1, 0)) := by
  have hs : (p, (t, r)) ∈ e.source := by rw [hsource]; exact ⟨hp, ht, hr⟩
  have hy : (p, Ψ p t r) ∈ e.target := by
    rw [← hforward _ hs]
    exact e.map_source hs
  have hid : (fun u ↦ e.symm (p, Ψ p u r)) =ᶠ[𝓝 t] (fun u ↦ (p, (u, r))) := by
    filter_upwards [hI.mem_nhds ht] with u hu
    have hus : (p, (u, r)) ∈ e.source := by rw [hsource]; exact ⟨hp, hu, hr⟩
    rw [← hforward _ hus]
    exact e.left_inv hus
  have hid' : HasDerivAt (fun u ↦ e.symm (p, Ψ p u r)) (0, (1, 0)) t :=
    ((hasDerivAt_const t p).prodMk
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t r))).congr_of_eventuallyEq hid
  have hi := (hinverse.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt
    (by simp)
  exact (hi.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t p).prodMk (hode p hp t ht r hr))).unique hid'

end Hilbert16

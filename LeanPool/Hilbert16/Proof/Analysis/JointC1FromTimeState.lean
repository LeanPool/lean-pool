/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Joint C¹ regularity from continuous time and state derivatives

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 265–274;
`coord/PROOF_ROUTE.md`, Section 2 item 4; node `G09D_JointC1FromTimeState`.
This is the product-calculus step of the local variational argument.
-/

@[expose] public section

open Set

namespace Hilbert16

/-- Continuous time and state derivatives on an open product give the full C¹ derivative.

Source: source §2.4, lines 265–274; explicit expansion of local-C¹ proof steps 5–6.
At each point, the open product is a neighborhood on which both partial derivatives exist.
Convert the time derivative to the linear map `τ ↦ τ • A(t,x)` and apply Mathlib's
`hasStrictFDerivAt_uncurry_coprod` using continuity of both derivative fields.
The resulting coproduct is the displayed sum of the two projection compositions.
That derivative field is continuous, so `contDiffAt_one_iff` gives C¹ at every point
of the open product, hence C¹ on it. No second derivatives or ODE assumptions are used.
-/
theorem jointC1FromTimeState
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : Set ℝ) (U : Set E) (Φ A : ℝ → E → F) (J : ℝ → E → E →L[ℝ] F)
    (hT : IsOpen T) (hU : IsOpen U)
    (hA : ContinuousOn (fun z : ℝ × E ↦ A z.1 z.2) (T ×ˢ U))
    (hJ : ContinuousOn (fun z : ℝ × E ↦ J z.1 z.2) (T ×ˢ U))
    (ht : ∀ t ∈ T, ∀ x ∈ U, HasDerivAt (fun s ↦ Φ s x) (A t x) t)
    (hx : ∀ t ∈ T, ∀ x ∈ U, HasFDerivAt (Φ t) (J t x) x) :
    ContDiffOn ℝ 1 (fun z : ℝ × E ↦ Φ z.1 z.2) (T ×ˢ U) ∧
    ∀ t ∈ T, ∀ x ∈ U,
      HasFDerivAt (fun z : ℝ × E ↦ Φ z.1 z.2)
        ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (A t x) +
          (J t x).comp (ContinuousLinearMap.snd ℝ ℝ E)) (t, x) := by
  let D : ℝ × E → (ℝ × E →L[ℝ] F) := fun z ↦
    (ContinuousLinearMap.fst ℝ ℝ E).smulRight (A z.1 z.2) +
      (J z.1 z.2).comp (ContinuousLinearMap.snd ℝ ℝ E)
  have hopen : IsOpen (T ×ˢ U) := hT.prod hU
  have hD : ContinuousOn D (T ×ˢ U) := by
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × E) F
      (ContinuousLinearMap.fst ℝ ℝ E)).continuous.comp_continuousOn hA).add
        (hJ.clm_comp continuousOn_const)
  have hd (z : ℝ × E) (hz : z ∈ T ×ˢ U) :
      HasFDerivAt (fun z : ℝ × E ↦ Φ z.1 z.2) (D z) z := by
    have htime : ContinuousAt
        (fun p : ℝ × E ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (A p.1 p.2)) z :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ F
        (1 : ℝ →L[ℝ] ℝ)).continuous.continuousAt.comp
        (hA.continuousAt (hopen.mem_nhds hz))
    have hp := hasStrictFDerivAt_uncurry_coprod
      (f := Φ) (f₁ := fun t x ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (A t x))
      (f₂ := J)
      (Filter.Eventually.mono (hopen.mem_nhds hz) fun p hp ↦ (ht p.1 hp.1 p.2 hp.2).hasFDerivAt)
      (Filter.Eventually.mono (hopen.mem_nhds hz) fun p hp ↦ hx p.1 hp.1 p.2 hp.2)
      htime (hJ.continuousAt (hopen.mem_nhds hz))
    apply hp.hasFDerivAt.congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    rfl
  refine ⟨?_, fun t ht x hx ↦ hd (t, x) ⟨ht, hx⟩⟩
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  exact contDiffAt_one_iff.mpr ⟨D, T ×ˢ U, hopen.mem_nhds hz, hD, hd⟩

end Hilbert16

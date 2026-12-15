/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Paper.RegularSectionTransport
public import LeanPool.Hilbert16.Paper.ScalarPartialDerivative

/-!
# Scalar derivatives on a parameter strip

Source: PROOF_ROUTE.md, Section 2, items 4–5, differentiating supplied smooth section
coordinates. Parameters may lie in any set; only the scalar interval must be open.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.RegularSectionTransport

/-- A jointly smooth scalar family supplies the five C² transport hypotheses.
Source: G09F proof step 5. Restrict to each scalar fiber for differentiability; apply
`scalar_deriv_contDiffOn` twice for joint continuity of the two scalar derivatives. -/
theorem scalarC2On_of_contDiffOn {m : ℕ} (P : Set (Fin m → ℝ)) (R : ℝ)
    (f : (Fin m → ℝ) → ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun z ↦ f z.1 z.2) (P ×ˢ Ioo (-R) R)) :
    ScalarC2On P R f := by
  have hd := scalar_deriv_contDiffOn P R f hf
  have hdd := scalar_deriv_contDiffOn P R (fun p ↦ deriv (f p)) hd
  refine ⟨?_, ?_, hf.continuousOn, hd.continuousOn, hdd.continuousOn⟩
  · intro p hp
    exact (hf.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun x hx ↦ ⟨hp, hx⟩)).differentiableOn (by simp)
  · intro p hp
    exact (hd.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun x hx ↦ ⟨hp, hx⟩)).differentiableOn (by simp)

end Hilbert16.RegularSectionTransport

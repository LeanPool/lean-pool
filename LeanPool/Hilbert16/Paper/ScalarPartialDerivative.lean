/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Smooth scalar partial derivatives on arbitrary parameter sets

Source: PROOF_ROUTE.md, Section 2, items 4–5. This specializes Mathlib's bundled
partial derivative theorem to an open scalar interval and an arbitrary parameter set.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.RegularSectionTransport

/-- Smoothness of the scalar partial derivative requires no interior in the parameter set.
Source: G09F proof step 5; Mathlib's bundled partial derivative theorem. Pull the family
back along `((p,x),y) ↦ (p,y)`, differentiate in the open scalar interval, and evaluate
its Fréchet derivative at 1. Uniqueness is needed only in that scalar interval. -/
theorem scalar_deriv_contDiffOn {m : ℕ} (P : Set (Fin m → ℝ)) (R : ℝ)
    (f : (Fin m → ℝ) → ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun z ↦ f z.1 z.2) (P ×ˢ Ioo (-R) R)) :
    ContDiffOn ℝ ∞ (fun z ↦ deriv (f z.1) z.2) (P ×ˢ Ioo (-R) R) := by
  intro z hz
  have hpull : ContDiffWithinAt ℝ ∞
      (fun q : ((Fin m → ℝ) × ℝ) × ℝ ↦ f q.1.1 q.2)
      ((P ×ˢ Ioo (-R) R) ×ˢ Ioo (-R) R) (z, z.2) :=
    (hf z hz).comp (z, z.2)
      (contDiffWithinAt_fst.fst.prodMk contDiffWithinAt_snd)
      (show MapsTo (fun q : ((Fin m → ℝ) × ℝ) × ℝ ↦ (q.1.1, q.2))
        ((P ×ˢ Ioo (-R) R) ×ˢ Ioo (-R) R) (P ×ˢ Ioo (-R) R) from
        fun q hq ↦ ⟨hq.1.1, hq.2⟩)
  have hd := hpull.fderivWithin_apply
    (f := fun q : (Fin m → ℝ) × ℝ ↦ f q.1) (g := fun q ↦ q.2)
    (t := Ioo (-R) R) contDiffWithinAt_snd
    (contDiffWithinAt_const (c := (1 : ℝ))) isOpen_Ioo.uniqueDiffOn
    (show (∞ : ℕ∞ω) + 1 ≤ ∞ from le_rfl) hz (fun q hq ↦ hq.2)
  apply hd.congr
  · intro q hq
    change deriv (f q.1) q.2 = derivWithin (f q.1) (Ioo (-R) R) q.2
    exact (derivWithin_of_isOpen isOpen_Ioo hq.2).symm
  · change deriv (f z.1) z.2 = derivWithin (f z.1) (Ioo (-R) R) z.2
    exact (derivWithin_of_isOpen isOpen_Ioo hz.2).symm

end Hilbert16.RegularSectionTransport

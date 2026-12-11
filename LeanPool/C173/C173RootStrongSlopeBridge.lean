/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call18DominatedLp
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # From posterior pointwise slopes to a genuine strong derivative -/
@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C173.Call47

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A pointwise derivative with one integrable bound on squared normalized
slope errors gives an actual one-sided strong derivative in (L^2).
No point evaluation of an abstract (L^2) element is used. -/
theorem hasDerivWithinAt_toL2_of_dominated_slopes {s : Set ℝ} {a : ℝ}
    {f : ℝ → Ω → ℝ} {D : Ω → ℝ}
    (hf : ∀ t, MemLp (f t) 2 μ) (hD : MemLp D 2 μ)
    (hDer : ∀ᵐ x ∂μ, HasDerivWithinAt (fun t ↦ f t x) (D x) s a)
    (E : Ω → ℝ≥0∞) (hE : ∫⁻ x, E x ∂μ ≠ ⊤)
    (hBound : ∀ᶠ t in 𝓝[s \ {a}] a, ∀ᵐ x ∂μ,
      ‖slope (fun z ↦ f z x) a t - D x‖ₑ ^ (2 : ℝ≥0∞).toReal ≤ E x) :
    HasDerivWithinAt (fun t ↦ (hf t).toLp (f t)) (hD.toLp D) s a := by
  let fQ (t : ℝ) (x : Ω) : ℝ := slope (fun z ↦ f z x) a t
  have hQ (t : ℝ) : MemLp (fQ t) 2 μ :=
    ((hf t).sub (hf a)).const_smul (t-a)⁻¹
  have hMap (t : ℝ) : (hQ t).toLp (fQ t) = slope (fun z ↦ (hf z).toLp (f z)) a t := by
    change (((hf t).sub (hf a)).const_smul (t-a)⁻¹).toLp ((t-a)⁻¹ • (f t - f a)) =
      (t-a)⁻¹ • ((hf t).toLp (f t) - (hf a).toLp (f a))
    rw [MemLp.toLp_const_smul _ ((hf t).sub (hf a)), MemLp.toLp_sub (hf t) (hf a)]
  have hLim : ∀ᵐ x ∂μ, Tendsto (fun t ↦ fQ t x) (𝓝[s \ {a}] a) (𝓝 (D x)) :=
    hDer.mono (fun _ hx ↦ hasDerivWithinAt_iff_tendsto_slope.mp hx)
  have hLift := C173.Call18.tendsto_toLp_of_dominated_error (by simp : (2 : ℝ≥0∞) ≠ ⊤)
    hQ hD E hE hBound hLim
  exact hasDerivWithinAt_iff_tendsto_slope.mpr (by simpa only [hMap] using hLift)

end C173.Call47

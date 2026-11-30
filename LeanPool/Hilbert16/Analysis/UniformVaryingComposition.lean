/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! # Uniform convergence with both composition factors varying
Source: the two-error argument in G11_FiniteC1Composition, steps 5–6,
expanding the omitted finite-composition step in source §2.4, lines 269–280.
-/

@[expose] public section

namespace Hilbert16
open Set Filter

/-- Uniform convergence of varying inner and outer real functions on compatible sets.
Source: G11_FiniteC1Composition, steps 5–6. For ε>0, use uniform continuity of the
limiting outer map at accuracy ε/2. Eventually the inner error is below the resulting
δ, the outer error is below ε/2, and both inner maps take values in K. Insert the
limiting outer map at the perturbed inner argument and use the triangle inequality.
No regularity of the perturbed outer maps or of the parameter is needed.
-/
theorem uniform_varying_composition {ι : Type*} {l : Filter ι} {I K : Set ℝ}
    {f : ℝ → ℝ} {fParam : ι → ℝ → ℝ} {g : ℝ → ℝ} {gParam : ι → ℝ → ℝ}
    (hf : UniformContinuousOn f K)
    (hfParam : TendstoUniformlyOn fParam f l K)
    (hgParam : TendstoUniformlyOn gParam g l I)
    (hg : MapsTo g I K) (hmap : ∀ᶠ i in l, MapsTo (gParam i) I K) :
    TendstoUniformlyOn (fun i x ↦ fParam i (gParam i x)) (fun x ↦ f (g x)) l I := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp hf (ε / 2) (half_pos hε)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hfParam (ε / 2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp hgParam δ hδ, hmap] with i hi hgi hmi
  intro x hx
  have h₁ := hd (g x) (hg hx) (gParam i x) (hmi hx) (hgi x hx)
  have h₂ := hi (gParam i x) (hmi hx)
  exact (dist_triangle _ (f (gParam i x)) _).trans_lt
    (by simpa only [add_halves] using add_lt_add h₁ h₂)
end Hilbert16

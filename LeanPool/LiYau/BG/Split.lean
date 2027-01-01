/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.BG.Approximation

/-! # Splitting the heat time for the gradient and time derivative -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable {a : F} {C : ℝ}
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

open Real Metric


namespace Kernel
variable {v : Lp ℝ 2 μ} {r α β : ℝ} {o : X}
include K



omit K in
/-- The pointwise energy bound for the heat evolution of a density. -/
def DensityEstimate (p : ℝ → X → X → ℝ) (t α β : ℝ) (f : X → ℝ) : Prop :=
  let u := fun s x => ∫ y, p s x y * f y ∂μ
  ∀ᵐ x ∂μ, h.localGamma d (u t) x ≤
    α * u t x * deriv (fun s => u s x) t + β * (u t x)^2

omit [LocallyCompactSpace X] [SecondCountableTopology X] [μ.Regular] [SigmaFinite μ] in
theorem split_density (ht : 0 < t) (e : ⇑v =ᵐ[μ] f) :
    (fun z => ∫ y, p (t+t) z y * f y ∂μ) =
      (fun z => inner ℝ (h.heat t v) (K.row t z)) ∧
    ∀ x, deriv (fun s => ∫ y, p s x y * f y ∂μ) (t+t) =
      inner ℝ (h.heat t v) (K.rowD 1 t x) := by
  constructor
  · funext x
    rw [K.pair_eq (add_pos ht ht) x e,h.heat_symm ht.le,K.heat_row ht ht]
  intro x
  rw [(K.pair_derivative (add_pos ht ht) x e).deriv,h.heat_symm ht.le,
    K.rowD_heat _ ht ht,K.j_formRow _ (add_pos ht ht)]

theorem estimate_split (ht : 0 < t) (e : ⇑v =ᵐ[μ] f)
    (b : DensityEstimate h d p (t + t) α β f) :
    let w := h.heat t v
    ∀ᵐ x ∂μ, (h.formSlope d (h.heatLift w t) x)^2 ≤
      α * inner ℝ w (K.row t x) * inner ℝ w (K.rowD 1 t x) + β * (inner ℝ w (K.row t x))^2 := by
  have i : ⇑(D.j (h.heatLift (h.heat t v) t)) =ᵐ[μ] fun z => ∫ y, p (t+t) z y * f y ∂μ := by
    rw [h.j_heatLift _ ht,← h.heat_add ht.le ht.le]
    exact (K.heat_version (add_pos ht ht) v).trans
      (Eventually.of_forall fun z => (K.pair_eq (add_pos ht ht) z e).symm)
  obtain ⟨a,j⟩ := K.split_density h ht e
  filter_upwards [h.localGamma_global d i,b] with x l k
  rw [l,j,congrFun a x] at k
  exact k

end Kernel
end
end LiYau.FormData.IsDirichlet

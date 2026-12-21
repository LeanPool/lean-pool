/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.EllipticWBE
public import LeanPool.LiYau.Form.UniformHub

/-! # Theorems C and D for the original Dirichlet form, uniformly over radii -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Kernel
variable (K : h.Kernel p)
include K m

variable {S : Set ℝ}

theorem uniform_elliptic_to_wbe (q : h.UniformElliptic d S) :
    UniformGradient μ S (h.HasWBE d p) := by
  obtain ⟨C,j,g⟩ := q
  have b := zero_le_one.trans j
  refine ⟨max C (ellipticCost j b),j.trans (le_max_left _ _),?_⟩
  intro R i hr
  obtain ⟨Dbl,P,Y⟩ := g R i hr
  exact ⟨Dbl.mono (le_max_left _ _),
    (K.elliptic_to_wbe h d m j Dbl b P (Y.bound h d) hr).mono h d (le_max_right _ _)⟩

theorem LY_iff_elliptic : h.UniformLY d p S ↔ h.UniformElliptic d S :=
  ⟨K.LY_uniform_elliptic h d m,fun q =>
    (K.LY_iff_wbe h d m).mpr (K.uniform_elliptic_to_wbe h d m q)⟩

/-- All six conditions of Theorem C, with constants chosen before the radius. -/
theorem theoremC (S : Set ℝ) :
    (h.UniformLY d p S ↔ h.UniformElliptic d S) ∧
    (h.UniformLY d p S ↔ UniformGradient μ S (h.HasWBE d p)) ∧
    (h.UniformLY d p S ↔ UniformGradient μ S (h.HasGGB d p)) ∧
    (h.UniformLY d p S ↔ UniformGradient μ S (h.HasQBE d p)) ∧
    (h.UniformLY d p S ↔ UniformGradient μ S (h.HasQBE2 d p)) :=
  ⟨K.LY_iff_elliptic h d m,K.LY_iff_wbe h d m,K.LY_iff_ggb h d m,
    K.LY_iff_qbe h d m,K.LY_iff_quadratic h d m⟩

/-- Properness for the local solution class follows from the intrinsic metric. -/
theorem theoremD (S : Set ℝ) :
    letI : ProperSpace X := h.intrinsic_proper d m
    (h.UniformLY d p S ↔ h.UniformHub d S) ∧
    (h.UniformLY d p S ↔ h.UniformHG d S) ∧
    (h.UniformLY d p S ↔ h.UniformLocalLY d S) := by
  let : ProperSpace X := h.intrinsic_proper d m
  exact ⟨K.LY_iff_hub h d m,K.LY_iff_HG h d m,K.LY_iff_local h d m⟩

end Kernel
end
end LiYau.FormData.IsDirichlet

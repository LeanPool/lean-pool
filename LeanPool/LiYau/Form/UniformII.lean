/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.UniformC
public import LeanPool.LiYau.Form.ChengYau
public import LeanPool.LiYau.Form.WBEReps

/-! # Condition (ii) at every scale with one common constant -/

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
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
variable {S : Set ℝ}

/-- The form-domain Poincaré inequality uniform over balls up to the radius bound. -/
def HasPoincare (R C : ℝ) : Prop :=
  ∀ (o : X) (r : ℝ), 0 < r → r ≤ R → ∀ f : X → ℝ,
    D.LocalDomain (closure (ball o r)) f →
    ∫⁻ x in ball o r, ENNReal.ofReal |f x - ⨍ y in ball o r, f y ∂μ| ^ (2:ℝ) ∂μ ≤
      ENNReal.ofReal (C * r^2) *
        ∫⁻ x in ball o r, ENNReal.ofReal (√(h.localGamma d f x)) ^ (2:ℝ) ∂μ

/-- The uniform Poincaré and elliptic gradient conditions with volume doubling. -/
def UniformElliptic (S : Set ℝ) : Prop :=
  UniformGradient μ S (fun R C => h.HasPoincare d R C ∧ h.HasCY d R C)

namespace Kernel
variable (K : h.Kernel p)
include K m

theorem wbe_to_elliptic (u : UniformGradient μ S (h.HasWBE d p)) :
    h.UniformElliptic d S := by
  obtain ⟨C,j,w⟩ := u
  have b := zero_le_one.trans j
  let A := max C (max (wbePIConstant C C) (2*√(reverseCost j b)))
  have l : C ≤ A := le_max_left _ _
  have g : wbePIConstant C C ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have f : 2*√(reverseCost j b) ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A,j.trans l,?_⟩
  intro R i hr
  obtain ⟨Dbl,W⟩ := w R i hr
  refine ⟨Dbl.mono l,?_,?_⟩
  · intro o r h₀ k v hv
    exact (K.wbe_poincare h d m j Dbl b W hr h₀ k hv).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right g
        (sq_nonneg _))) zero_le)
  exact (K.wbe_cheng_yau h d m j Dbl b W hr).mono h d f

theorem LY_uniform_elliptic (L : h.UniformLY d p S) : h.UniformElliptic d S :=
  K.wbe_to_elliptic h d m ((K.LY_iff_wbe h d m).mp L)

end Kernel
end
end LiYau.FormData.IsDirichlet

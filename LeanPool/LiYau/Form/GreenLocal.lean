/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GreenWhole
public import LeanPool.LiYau.Form.GreenTest

/-! # Local Poisson corrections with uniform size and energy bounds -/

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
variable (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
    (hC : 0 ≤ C) (P : h.HasPoincare d R C)
include hc Dbl hC P
open ShortTimeKernel

/-- A common bound for the Green potential and the Poincaré gap correction. -/
def correctionCost (hc : 1 ≤ c) (hC : 0 ≤ C) :=
  max (greenCost hc hC) (gapCost c C)

omit K m Dbl P in
theorem correctionCost_pos : 0 < correctionCost hc hC :=
  (greenCost_pos hc hC).trans_le (le_max_left _ _)

variable {v : Lp ℝ 2 μ} (l : D.HasOperator (D.j a) v)
include l
theorem green_local (hr : 0 < r) (j : 3 * r ≤ R) (o : X)
    (hM : 0 ≤ M) (b : ∀ᵐ x ∂μ, |v x| ≤ M) :
    ∃ w : F, (∀ φ, D.Test (ball o (r/2)) φ → D.energy w φ = D.energy a φ) ∧
      (∀ᵐ x ∂μ.restrict (ball o r), |D.j w x| ≤ correctionCost hc hC * r^2 * M) ∧
      D.energy w w ≤ correctionCost hc hC * r^2 * M^2 * (μ (ball o (2*r))).toReal := by
  have e : ∀ φ, D.energy a φ = inner ℝ v (D.j φ) := by
    obtain ⟨f,hf,q⟩ := l
    rwa [← h.injective hf]
  have z : greenCost hc hC * r^2 * M ≤ correctionCost hc hC * r^2 * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (sq_nonneg _)) hM
  by_cases far : ∃ y, 2*r ≤ dist o y
  · obtain ⟨w,i,k,g⟩ := K.green_part h d m hc Dbl hC P hr j far hM b
    refine ⟨w,fun φ q => (i φ (h.test_part_ball d m hr q)).trans (e φ).symm,
      k.mono (fun _ hx => hx.trans z),g.trans ?_⟩
    unfold correctionCost
    gcongr
    exact le_max_left _ _
  have u : ball o (2*r) = univ := by
    apply eq_univ_of_forall
    intro x
    rw [mem_ball,dist_comm]
    exact lt_of_not_ge fun hx => far ⟨x,hx⟩
  obtain ⟨w,i,k,g⟩ := K.green_whole h d m hc Dbl hC P l hr j u hM b
  refine ⟨w,fun φ _ => (i φ).trans (e φ).symm,k.mono (fun _ hx => hx.trans z),g.trans ?_⟩
  unfold correctionCost
  gcongr
  exact le_max_right _ _

end Kernel
end
end LiYau.FormData.IsDirichlet

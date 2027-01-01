/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.CDKernel

/-! # The compact heat spectrum is the spectrum of the original form generator -/

@[expose] public section

namespace LiYau.FormData
open MeasureTheory
/-- Positive eigenvalues of the operator associated to the form. -/
def positiveSpectrum {X F : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : FormData μ F) : Set ℝ :=
  {r | 0 < r ∧ ∃ f : Lp ℝ 2 μ, f ≠ 0 ∧ D.HasOperator f (r • f)}
end LiYau.FormData

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable (m : h.Intrinsic d) [CompactSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

open Real Metric
namespace Kernel
variable {A Λ δ ε r R : ℝ} {o : X}

theorem compact_spectrum :
    let G := (K.intrinsicGradient h d m).borel
    letI := G.finite_compact
    G.PositiveEigenvalues = D.positiveSpectrum := by
  let G := (K.intrinsicGradient h d m).borel
  let := G.finite_compact
  have e (v : Lp ℝ 2 μ) : G.orbit v = fun t => h.heat t v := by
    funext t
    by_cases ht : 0 < t
    · apply Lp.ext
      apply (G.orbit_ae v ht).trans
      let k := K.intrinsicHeat_kernel h d m
      exact ((k.heat_version ht v).trans
        (Eventually.of_forall fun x => (k.pair_eq ht x (v := v) EventuallyEq.rfl).symm)).symm
    refine Eq.trans (b := v) ?_ ?_
    · simp [GradientKernel.orbit, ht]
    exact (h.heat_zero v).symm.trans (by
      unfold heat
      rw [max_eq_right (not_lt.mp ht),max_self])
  ext r
  change (0 < r ∧ ∃ v : Lp ℝ 2 μ, v ≠ 0 ∧ HasDerivWithinAt (G.orbit v)
    ((-r) • v) (Ici 0) 0) ↔ _
  simp only [e,neg_smul,positiveSpectrum,mem_ofPred_eq]
  exact and_congr_right fun _ => exists_congr fun v => and_congr_right fun _ => h.generator_iff v
    (r • v)

theorem compact_gap [Nontrivial X] :
    let G := (K.intrinsicGradient h d m).borel
    letI := G.finite_compact
    ∃ r : ℝ, IsLeast D.positiveSpectrum r ∧
      (∀ t, ∀ ht : 0 ≤ t, ‖G.centeredOp t ht‖ = exp (-(r*t))) := by
  let G := (K.intrinsicGradient h d m).borel
  let := G.finite_compact
  obtain ⟨r,i,_,j,_⟩ := G.compact_spectral_theorem
  exact ⟨r,by rw [← K.compact_spectrum h d m]; exact i,j⟩

end Kernel
end
end LiYau.FormData.IsDirichlet

/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.KernelWeak

/-! # Equivalence of kernel and unrestricted positive weak Li–Yau with the same constants -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  [LocallyCompactSpace X] [SecondCountableTopology X] [μ.Regular] [SigmaFinite μ]
  [μ.IsOpenPosMeasure] {A Λ δ T : ℝ}

/-- The Li–Yau estimate for positive weak solutions, expressed through suitable
representatives. -/
def WeakLY (h : D.IsDirichlet) (d : h.EnergyDominant) (A Λ δ : ℝ) : Prop :=
  ∀ T > 0, ∀ u, D.PositiveWeak T u → ∃ w, h.SolutionLY d T A Λ δ u w

variable (d : h.EnergyDominant)
theorem SolutionLY.agree {u w : ℝ → X → ℝ} (l : h.SolutionLY d T A Λ δ u w)
    (c : ContinuousOn (fun q : ℝ × X => u q.1 q.2) (Ioo 0 T ×ˢ univ)) :
    EqOn w u (Ioo 0 T) := by
  have b : ContinuousOn (fun q : ℝ × X => w q.1 q.2) (Ioo 0 T ×ˢ univ) := by
    simpa using l.2.2.1 0
  have e : ∀ᵐ t ∂volume, t ∈ Ioo 0 T → w t = u t := by
    filter_upwards [l.1] with t i j
    have y (v : ℝ → X → ℝ) (h : ContinuousOn (fun q : ℝ × X => v q.1 q.2)
        (Ioo 0 T ×ˢ univ)) : Continuous (v t) :=
      h.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨j,trivial⟩)
    exact Measure.eq_of_ae_eq (i j) (y _ b) (y _ c)
  intro t j
  funext x
  have y (v : ℝ → X → ℝ) (h : ContinuousOn (fun q : ℝ × X => v q.1 q.2)
      (Ioo 0 T ×ˢ univ)) : ContinuousOn (fun s => v s x) (Ioo 0 T) :=
    h.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ a => ⟨a,trivial⟩)
  exact Measure.eqOn_of_ae_eq ((ae_restrict_iff' measurableSet_Ioo).mpr
    (e.mono fun _ i j => congrFun (i j) x)) (y _ b) (y _ c)
    (by rw [isOpen_Ioo.interior_eq]; exact subset_closure) j

namespace Kernel
variable (K : h.Kernel p)
include K

theorem of_weak_LY (a : h.WeakLY d A Λ δ) : h.HasLY d p A Λ δ := by
  intro t ht x
  obtain ⟨w,q⟩ := a (t+1) (by linarith) _ (K.row_weak x (by linarith))
  have j : t ∈ Ioo 0 (t+1) := ⟨ht,lt_add_one _⟩
  have e := q.agree d (K.row_cont x)
  have z := (q.2.2.2.2 t j).2
  rw [e j] at z
  filter_upwards [z] with y hy
  have l : (fun s => w s y) =ᶠ[𝓝 t] (fun s => p s x y) :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds j) fun _ i => congrFun (e i) y
  rw [l.deriv_eq] at hy
  exact hy

theorem weak_LY_iff [Nonempty X] [CompleteSpace X] (m : h.Intrinsic d)
    (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) :
    h.HasLY d p A Λ δ ↔ h.WeakLY d A Λ δ :=
  ⟨fun l _ i _ => K.positive_weak_LY h d m hA hΛ hδ l i,K.of_weak_LY d⟩

end Kernel
end
end LiYau.FormData.IsDirichlet

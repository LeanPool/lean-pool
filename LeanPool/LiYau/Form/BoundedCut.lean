/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.CutKernel
public import LeanPool.LiYau.Form.LaplacianAlgebra

/-! # Restricting the cutoff predicate to bounded functions -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}
namespace IsDirichlet
variable [CompleteSpace F] (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]

variable [SigmaFinite μ] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p)
namespace Kernel
variable [CompleteSpace X] [Nonempty X]

omit [CompleteSpace X] [Nonempty X] [μ.Regular] [LocallyCompactSpace X]
    [SecondCountableTopology X] in
include K in
theorem avg_bounded [IsFiniteMeasureOnCompacts μ] (c : Continuous f) (k : HasCompactSupport f)
    {s : ℝ} (hs : 0 < s) :
    ∃ B, ∀ x, |1/s * ∫ r in s..2*s, ∫ y, p r x y * f y ∂μ| ≤ B := by
  obtain ⟨B,hB⟩ := k.exists_bound_of_continuous c
  have i : MemLp f 2 μ := c.memLp_of_hasCompactSupport k
  refine ⟨B,fun x => ?_⟩
  have m (r) (hr : r ∈ uIoc s (2*s)) : ‖∫ y, p r x y * f y ∂μ‖ ≤ B := by
    rw [uIoc_of_le (by linarith)] at hr
    exact K.pair_bound i hB (hs.trans hr.1) x
  have b := intervalIntegral.norm_integral_le_of_norm_le_const m
  rw [Real.norm_eq_abs,show 2*s-s=s by ring,abs_of_pos hs] at b
  rw [abs_mul,abs_of_pos (by positivity : 0 < 1/s)]
  exact (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 1/s)).trans_eq (by field_simp)

/-- The intrinsic cutoff heat kernel supplied with a row bound. -/
def boundedCut (K : h.Kernel p) (d : h.EnergyDominant) (m : h.Intrinsic d)
    (B : RowBound p) : CutKernel X := by
  let G := K.intrinsicCut h d m B
  exact {
    G with
    Lb := fun f C => D.GeneratorBound f C ∧ ∃ M, ∀ x, |f x| ≤ M
    duhamel := fun U o f c a k i C e t ht => G.duhamel U o f c a k i C e.1 t ht
    avg_dom := fun f c k s hs M i => ⟨G.avg_dom f c k s hs M i,
      (K.intrinsicHeat_kernel h d m).avg_bounded h c k hs⟩
    lap_comp := fun f C E l j k => ⟨G.lap_comp f C E l.1 j k,
      1,fun x => (abs_of_nonneg (G.Θ_range (f x)).1).trans_le (G.Θ_range (f x)).2⟩
    Γ_comp := fun f C E l j => G.Γ_comp f C E l.1 j }

end Kernel
end IsDirichlet
end
end LiYau.FormData

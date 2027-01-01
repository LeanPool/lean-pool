/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.NoCap
public import LeanPool.LiYau.Symbol.Time

/-! # Maximum principle for the symbol divergence operator -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable [MeasurableSpace X] {μ : Measure X}
variable {A} [BorelSpace X]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
variable (A)
include s
local notation "Y" => VectorForm.horizontal
local notation "ι" => Fin (Module.finrank ℝ E)
variable [I.Boundaryless]

theorem maximum (c : CMDiff ∞ f) (d : CMDiff ∞ g) (m : ∀ y, f y ≤ f x) :
    A.operator s f x ≤ 0 ∧ A.pair g f x = 0 := by
  constructor
  · by_contra! p
    let a := A.operator s f x / 2
    have j : 0 < a := half_pos p
    let U := {y | a < A.operator s f y}
    have o : IsOpen U := isOpen_lt continuous_const (A.op_smooth s c).continuous
    obtain ⟨χ,b,k,l,_,r⟩ := bump I isCompact_singleton o
      (singleton_subset_iff.mpr (show x ∈ U from half_lt_self p))
    obtain ⟨M,h⟩ := k.isCompact.exists_bound_of_continuousOn
      (A.op_smooth s b).continuous.continuousOn
    let ε := a / (|M|+1)
    have z : 0 < ε := by unfold ε; positivity
    have v : ε*(|M|+1) = a := div_mul_cancel₀ _ (by positivity)
    have w : CMDiff ∞ (ε • χ) := contMDiff_const.mul b
    apply A.no_cap s (x:=x) (r:=f x) (c.add w) _ k.isCompact
    · intro y hy
      have i : y ∈ tsupport χ := by
        by_contra n
        simp [image_eq_zero_of_notMem_tsupport n,not_lt.mpr (m y)] at hy
      refine ⟨i,?_⟩
      rw [A.op_add s c w,A.op_scale s ε b,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      have t : a < A.operator s f y := l i
      have u := (neg_le_abs _).trans ((h y i).trans (le_abs_self M))
      linarith [mul_le_mul_of_nonneg_left u z.le]
    · have hχ : χ x = 1 := (r x (mem_singleton x)).self_of_nhds
      simpa [hχ] using z
  obtain ⟨γ,e,_,t⟩ := testing_line (A.grad d) x
  have b : IsLocalMax (f ∘ γ) 0 :=
    Eventually.of_forall fun y => by simpa [Function.comp_apply,e] using m (γ y)
  exact (t _ (c x)).symm.trans b.deriv_eq_zero

end DiffusionSymbol
end
end LiYau

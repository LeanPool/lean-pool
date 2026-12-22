/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.WeakTest
public import LeanPool.LiYau.Vector.FormPath
public import LeanPool.LiYau.Form.TimeTesting

/-! # Form-valued paths of compact space-time tests -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
open FormData.IsDirichlet
variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] {A : ι → X → ℝ} (B : ∀ i, Adjoint μ (V i) (A i))
local notation "D" => adjointsOf B
local notation "hV" => dirichlet μ V D
variable [SigmaFinite μ]
local notation "dV" => dominant D

variable [μ.IsOpenPosMeasure] {p : ℝ → X → X → ℝ} {s t δ M : ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
open FormData.IsDirichlet.HorizontalForm (smooth_bump)
variable {J L : Set ℝ} {O U : Set X} {u w : ℝ → X → ℝ}
include B

omit B [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
    [SecondCountableTopology X] [IsManifold I ∞ X] in
theorem test_window {W₀ : Set ℝ} {T : ℝ} (p : 0 < T) (k : IsCompact W₀)
    (j : W₀ ⊆ Ioo 0 T) : ∃ a b r s, Icc a b ⊆ Ioo 0 T ∧ a < r ∧ s < b ∧ W₀ ⊆ Icc r s := by
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr p
  let W := insert t W₀
  have m : IsCompact W := k.insert _
  have l : W ⊆ Ioo 0 T := insert_subset ht j
  obtain ⟨r,i⟩ := m.exists_isLeast (insert_nonempty _ _)
  obtain ⟨s,w⟩ := m.exists_isGreatest (insert_nonempty _ _)
  obtain ⟨a,g,b⟩ := exists_between (l i.1).1
  obtain ⟨d,x,y⟩ := exists_between (l w.1).2
  exact ⟨a,d,r,s,fun _ h => ⟨g.trans_le h.1,h.2.trans_lt y⟩,b,x,
    fun _ h => ⟨i.2 (mem_insert_of_mem _ h),w.2 (mem_insert_of_mem _ h)⟩⟩

omit [SigmaFinite μ] [μ.IsOpenPosMeasure] in
theorem test_time_support {a : ℝ → Space μ V} {W₀ : Set ℝ}
    (e : ∀ s, ⇑((form μ V).j (a s)) =ᵐ[μ] w s) (k : IsCompact W₀)
    (z : ∀ s ∉ W₀, ∀ x, w s x = 0) : tsupport a ⊆ W₀ := by
  apply closure_minimal _ k.isClosed
  intro t ht
  by_contra i
  apply ht
  apply (hV).injective
  rw [map_zero]
  apply Lp.ext
  have l : w t =ᵐ[μ] (0 : X → ℝ) := Eventually.of_forall (z t i)
  exact (e t).trans (l.trans (Lp.coeFn_zero _ _ _).symm)

omit B [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
    [SecondCountableTopology X] [IsManifold I ∞ X] in
theorem dt_off (z : (t, x) ∉ tsupport w.uncurry) : dt w t x = 0 := by
  have v : (fun r => w r x) =ᶠ[𝓝 t] fun _ => 0 :=
    ((continuous_id.prodMk continuous_const).tendsto t).eventually
      (notMem_tsupport_iff_eventuallyEq.mp z)
  rw [dt,v.deriv_eq,deriv_const]

end VectorForm
end
end LiYau

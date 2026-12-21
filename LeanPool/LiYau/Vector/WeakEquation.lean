/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.FormPath
public import LeanPool.LiYau.Form.Regularize

/-! # Testing the local PDE against arbitrary form test functions -/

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
variable {t s R : ℝ} {u w : ℝ → X → ℝ} {A : ι → X → ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
variable {D T : Set (ℝ × X)} {m : ℝ}
variable {K : Set X} {r b C h θ : ℝ}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ]
variable {J L : Set ℝ} {O U : Set X} (B : ∀ i, Adjoint μ (V i) (A i))
include B
variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]

theorem form_equation {a : ℝ → Space μ V}
    (c : ContMDiff P S ∞ u.uncurry) (k : IsCompact K)
    (z : ∀ s, ∀ y ∉ K, u s y = 0) (l : ContDiff ℝ ∞ a)
    (e : ∀ s, ⇑((form μ V).j (a s)) =ᵐ[μ] u s) (h : IsCompact J)
    (q : ∀ s ∈ J, ∀ x ∈ O, dt u s x = laplace V A (u s) x) :
    (form μ V).Equation J O a := by
  apply FormData.equation_of_slice l h
  intro t i v hv
  obtain ⟨W,_,j,n⟩ := hv
  have b : CMDiff ∞ (u t) := fun y => (c (t,y)).comp y
    (contMDiffAt_const.prodMk contMDiffAt_id)
  have w : HasCompactSupport (u t) := HasCompactSupport.of_support_subset_isCompact k
    (fun y hy => by_contra fun m => hy (z t y m))
  rw [FormData.mass_eq,by_parts V A B b w (e t),← sub_eq_add_neg,sub_eq_zero]
  apply integral_congr_ae
  filter_upwards [form_path_deriv c k z l e t,n] with y hy hn
  by_cases r : y ∈ W
  · rw [hy,q t (interior_subset i) y (j r)]
  rw [hn r,mul_zero,mul_zero]

end VectorForm
end
end LiYau

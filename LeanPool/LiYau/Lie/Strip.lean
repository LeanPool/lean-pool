/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Application

/-! # Li–Yau on positive time strips, with constants from doubling alone -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
namespace Horizontal
variable [I.Boundaryless] [IsTopologicalGroup X] [FiniteDimensional ℝ E]
  [LocallyCompactSpace X] [SecondCountableTopology X] [μ.IsHaarMeasure]
variable {J : Set ℝ} {U W K : Set X} {u : ℝ → X → ℝ} {t : ℝ}
open FormData.IsDirichlet FormData.IsDirichlet.Kernel FormData.IsDirichlet.HorizontalForm
variable [IsIsometricSMul X X] {R c : ℝ} (A : HorizontalMetric V)
include A

variable {T : ℝ} (s : Solution μ V (Ioo 0 T) univ u)
  (n : ∀ r ∈ Ioo 0 T, ∀ x, 0 < u r x) (hc : 1 ≤ c)
include s n hc

theorem Solution.radius_LY (Dbl : VolumeBound μ R c) (hR : 0 < R)
    (i : t ∈ Ioo 0 T) (j : R ^ 2 < t) (x : X) :
    horizontalPair V (log ∘ u t) (log ∘ u t) x -
      localGroupDelta hc * timeD (fun r => log ∘ u r) t x ≤ localGroupA hc / 4 / R^2 := by
  have k : cyl t x R ⊆ Ioo 0 T ×ˢ (univ : Set X) := fun _ h =>
    ⟨⟨(sub_pos.mpr j).trans_le h.1.1,h.1.2.trans_lt i.2⟩,trivial⟩
  exact s.local_LY A isOpen_Ioo isOpen_univ hc Dbl hR k (fun z hz => n z.1 (k hz).1 z.2)

theorem Solution.global_LY (Dbl : ∀ r > 0, VolumeBound μ r c)
    (i : t ∈ Ioo 0 T) (x : X) :
    horizontalPair V (log ∘ u t) (log ∘ u t) x -
      localGroupDelta hc * timeD (fun r => log ∘ u r) t x ≤ localGroupA hc / t := by
  have p := i.1
  have q : 0 < √t/2 := by positivity
  have e : (√t/2)^2 = t/4 := by rw [div_pow,Real.sq_sqrt p.le];norm_num
  have y := s.radius_LY A n hc (Dbl _ q) q i (by rw [e];linarith) x
  rw [e,div_div_div_cancel_right₀ (by norm_num : (4:ℝ) ≠ 0)] at y
  exact y

theorem Solution.strip_LY (Dbl : VolumeBound μ R c) (hR : 0 < R)
    (i : t ∈ Ioo 0 T) (x : X) :
    horizontalPair V (log ∘ u t) (log ∘ u t) x -
      localGroupDelta hc * timeD (fun r => log ∘ u r) t x ≤
      localGroupA hc / R^2 + localGroupA hc / t := by
  have p := i.1
  have q := localGroupA_pos hc
  by_cases j : R^2 < t
  · exact (s.radius_LY A n hc Dbl hR i j x).trans ((div_le_div_of_nonneg_right
      (by linarith : localGroupA hc / 4 ≤ localGroupA hc) (sq_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity)))
  have l : 0 < √t/2 := by positivity
  have e : (√t/2)^2 = t/4 := by rw [div_pow,Real.sq_sqrt p.le];norm_num
  have b : √t/2 ≤ R := le_of_sq_le_sq (by rw [e];linarith) hR.le
  have a : VolumeBound μ (√t/2) c := fun z r hr k => Dbl z r hr (k.trans b)
  have y := s.radius_LY A n hc a l i (by rw [e];linarith) x
  rw [e,div_div_div_cancel_right₀ (by norm_num : (4:ℝ) ≠ 0)] at y
  exact y.trans (le_add_of_nonneg_left (by positivity))

end Horizontal
end
end LiYau

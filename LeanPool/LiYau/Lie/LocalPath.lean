/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.SmoothPath
public import LeanPool.LiYau.Form.ClassicalOn

/-! # From the differential heat equation to local caloric paths -/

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

omit [I.Boundaryless] [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X] in
theorem localize (p : IsOpen U) (k : IsCompact (closure W)) (l : closure W ⊆ U)
    (c : ∀ s ∈ J, ∀ y ∈ U, ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ u.uncurry (s, y)) :
    ∃ (v : ℝ → X → ℝ) (K : Set X), IsCompact K ∧
      (∀ s ∈ J, ∀ y, ContMDiffAt (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞ v.uncurry (s,y)) ∧
      (∀ s ∈ J, ∀ y ∉ K, v s y = 0) ∧ ∀ s, EqOn (v s) (u s) W := by
  obtain ⟨B,b,a,q,r⟩ := exists_open_between_and_isCompact_closure k p l
  obtain ⟨g,d,_,h,j⟩ := exists_contMDiff_support_eq_eq_one_iff I (n:=⊤) b isClosed_closure a
  have e : tsupport g = closure B := by rw [tsupport,h]
  refine ⟨fun s y => g y * u s y,closure B,r,?_,?_,?_⟩
  · intro s i y
    by_cases m : y ∈ closure B
    · exact ((d y).comp (s,y) contMDiffAt_snd).mul (c s i y (q m))
    rw [← e] at m
    apply (contMDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp m)] with z hz
    change g z.2 = 0 at hz
    change g z.2 * u z.1 z.2 = 0
    rw [hz,zero_mul]
  · intro s i y hy
    rw [← e] at hy
    change g y * u s y = 0
    rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
  intro s y hy
  change g y * u s y = u s y
  rw [(j y).mp (subset_closure hy),one_mul]

theorem caloric (μ : Measure X) [μ.IsHaarMeasure] (V : ι → GroupLieAlgebra I X)
    (o : IsOpen J) (p : IsOpen U) (w : IsOpen W) (k : IsCompact (closure W)) (l : closure W ⊆ U)
    (c : ∀ s ∈ J, ∀ y ∈ U, ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ u.uncurry (s, y))
    (d : ∀ s ∈ J, ∀ y ∈ U, timeD u s y = laplace μ V (u s) y) :
    ∃ a, (form μ V).CaloricPath J W u a := by
  obtain ⟨v,K,q,h,z,r⟩ := localize p k l c
  obtain ⟨a,m,e⟩ := path μ V o q h z
  have s : W ⊆ U := subset_closure.trans l
  have b (t) (i : t ∈ J) : (form μ V).Matches W (a t) (u t) :=
    EventuallyEq.trans (ae_restrict_of_ae (e t i))
      ((ae_restrict_mem w.measurableSet).mono fun _ j => r t j)
  refine ⟨a,m,b,?_⟩
  intro t i φ test
  have y := FormData.Matches.derivative o w i m b (fun x hx => timeD_has (c t i x (s hx)))
  have g : CMDiff ∞ (v t) := fun x => slice (h t i x)
  have n : HasCompactSupport (v t) := HasCompactSupport.of_support_subset_isCompact q
    fun x hx => by_contra fun j => hx (z t i x j)
  rw [FormData.mass_eq,by_parts μ V g n (e t i),add_neg_eq_zero]
  apply integral_congr_ae
  obtain ⟨C,_,j,f⟩ := test
  filter_upwards [f,(ae_restrict_iff' w.measurableSet).mp y] with x hx hy
  by_cases m : x ∈ W
  · rw [hy m,d t i x (s m),laplace_congr μ V ((r t).eventuallyEq_of_mem (w.mem_nhds m))]
  · rw [hx (mt (@j x) m),mul_zero,mul_zero]

end Horizontal
end
end LiYau

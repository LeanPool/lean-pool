/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.DualBaire

/-! # A compatible left-invariant horizontal metric from reachability and dilation -/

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
namespace Horizontal
variable {y z : X} {r s : ℝ} {κ : Type*} [Fintype κ]
namespace Reachable
variable [LocallyCompactSpace X] [SecondCountableTopology X] [FiniteDimensional ℝ E]
  (h : Reachable V)
include h

theorem separate {U : Set X} (p : IsOpen U) (i : x ∈ U) :
    ∃ r > 0, ∀ y, dual V x y < r → y ∈ U := by
  obtain ⟨W,w,j,s,k⟩ := exists_open_between_and_isCompact_closure isCompact_singleton p
    (singleton_subset_iff.mpr i)
  obtain ⟨g,c,_,l,e⟩ := exists_contMDiff_support_eq_eq_one_iff I w isClosed_singleton j
  have a : HasCompactSupport g := by rw [HasCompactSupport,tsupport,l]; exact k
  have m := horizontalPair_support V g a
  obtain ⟨M,b⟩ :=
    m.isCompact.exists_bound_of_continuousOn (horizontalPair_continuous V c c).continuousOn
  let C := max 1 M
  have o : 1 ≤ C := le_max_left _ _
  have q := zero_lt_one.trans_le o
  have t (z) : horizontalPair V (C⁻¹ • g) (C⁻¹ • g) z ≤ 1 := by
    rw [pair_scale V c,inv_pow,inv_mul_le_iff₀ (show 0 < C ^ 2 by positivity),mul_one]
    by_cases d : z ∈ tsupport (horizontalPair V g g)
    · exact (le_abs_self _).trans (((b z d).trans (le_max_right 1 M)).trans (by
        change C ≤ C ^ 2
        nlinarith))
    rw [image_eq_zero_of_notMem_tsupport d]
    exact sq_nonneg _
  refine ⟨C⁻¹,by positivity,fun y hy => ?_⟩
  by_contra d
  have z : g y = 0 := not_not.mp fun m => d (s (subset_closure (l ▸
    (show y ∈ Function.support g from m))))
  have u := (h.lub x y).1 ⟨C⁻¹ • g,contMDiff_const.mul c,t,rfl⟩
  simp only [Pi.smul_apply,smul_eq_mul,(e x).mp (mem_singleton _),z,mul_zero,mul_one,sub_zero] at u
  exact hy.not_ge u

theorem eq (x y : X) (i : dual V x y = 0) : x = y := by
  by_contra b
  obtain ⟨r,p,j⟩ := h.separate (isClosed_singleton (X:=X) (x:=y)).isOpen_compl
    (show x ∈ ({y} : Set X)ᶜ from b)
  exact j y (i.trans_lt p) (mem_singleton _)

variable [IsTopologicalGroup X]

/-- The control metric constructed from the dual distance and the grading. -/
abbrev metric (G : Grading V κ) : MetricSpace X :=
  MetricSpace.ofDistTopology (dual V) h.self h.symm h.triangle (by
    intro S
    constructor
    · exact fun p _ i => h.separate p i
    intro p
    apply isOpen_iff_mem_nhds.mpr
    intro x i
    obtain ⟨r,q,k⟩ := p x i
    exact (h.small G x q).mono k) h.eq

theorem horizontal (G : Grading V κ) :
    let : MetricSpace X := h.metric G
    HorizontalMetric V := by
  have i := h.lub
  intro
  exact i

theorem isometric (G : Grading V κ) :
    let : MetricSpace X := h.metric G
    IsIsometricSMul X X := by
  have i := h.left
  intro
  exact ⟨fun z => Isometry.of_dist_eq (i z)⟩

end Reachable
end Horizontal
end
end LiYau

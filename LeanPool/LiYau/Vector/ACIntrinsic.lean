/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ACShort
public import LeanPool.LiYau.Vector.ACUpper
public import LeanPool.LiYau.Vector.Intrinsic

/-! # Intrinsic metric of the smooth horizontal form for absolutely continuous paths -/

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
  [μ.Regular] (D : HasAdjoints μ V)
local notation "hV" => dirichlet μ V D
variable [SigmaFinite μ]
local notation "dV" => dominant D


variable [I.Boundaryless]

omit [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X]
  [SecondCountableTopology X] in
theorem SubunitDistance.contact (h : SubunitDistance V) (l : LipschitzWith 1 f) :
    Contact V f := by
  intro x g c q a k
  obtain ⟨γ,rfl,e⟩ := curve V (-a) x
  have y := (Velocity.apply e.self_of_nhds c).tendsto_slope_zero_right
  simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib] at y
  apply neg_le_neg_iff.mp
  apply ge_of_tendsto y
  have b : ∀ᶠ t in 𝓝 (0:ℝ), (f-g) (γ t) ≤ (f-g) (γ 0) :=
    (HasMFDerivAt.continuousAt e.self_of_nhds).eventually q
  filter_upwards [short_path e (by simpa using k),self_mem_nhdsWithin,
    b.filter_mono nhdsWithin_le_nhds] with t ht p j
  have i : dist (γ 0) (γ t) ≤ t := (h _ _).1
    ⟨_,_,ht,by simp,by simp,by simp⟩
  have z := l.dist_le_mul (γ 0) (γ t)
  rw [NNReal.coe_one,one_mul,Real.dist_eq] at z
  rw [smul_eq_mul,zero_add,le_inv_mul_iff₀ (show 0 < t from p)]
  simp only [Pi.sub_apply,Function.comp_apply] at j ⊢
  linarith [(le_abs_self _).trans (z.trans i)]

theorem SubunitDistance.admissible (h : SubunitDistance V) (l : LipschitzWith 1 f) :
    (hV).Admissible dV f :=
  contact_admissible D l.continuous (h.contact l)

variable [μ.IsOpenPosMeasure]

theorem SubunitDistance.admissible_iff (h : SubunitDistance V) :
    (hV).Admissible dV f ↔ LipschitzWith 1 f :=
  ⟨fun p => h.upper p.1 (admissible_contact D p),h.admissible D⟩

/-- The polar subunit distance of smooth global fields agrees with the intrinsic
distance when it is a finite metric inducing the manifold topology. -/
theorem SubunitDistance.intrinsic (h : SubunitDistance V) :
    (hV).Intrinsic dV := by
  intro x y
  constructor
  · rintro _ ⟨f,p,rfl⟩
    have q := ((h.admissible_iff D).mp p).dist_le_mul x y
    rw [Real.dist_eq,NNReal.coe_one,one_mul] at q
    exact (le_abs_self _).trans q
  intro r l
  have b : LipschitzWith 1 (fun z => dist z y) :=
    LipschitzWith.of_dist_le_mul fun z w => by
      rw [NNReal.coe_one,one_mul,Real.dist_eq]
      exact abs_dist_sub_le _ _ _
  exact l ⟨_,h.admissible D b,by simp⟩

end VectorForm
end
end LiYau

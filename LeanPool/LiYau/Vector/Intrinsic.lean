/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Travel
public import LeanPool.LiYau.Vector.Distance
public import LeanPool.LiYau.Vector.Touch

/-! # Intrinsic identification for arbitrary smooth global systems of vector fields -/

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


variable [μ.IsOpenPosMeasure]

theorem admissible_contact (p : (hV).Admissible dV f) : Contact V f := by
  intro x g c m α j
  obtain ⟨U,o,u,a,e⟩ := p.2.1 x trivial
  have t := (ae_restrict_iff' o.measurableSet).mp ((hV).localGamma_rep dV o e)
  have w : ∀ᵐ z ∂μ, z ∈ U → direction μ V α a z ≤ 1 := by
    filter_upwards [t,p.2.2,gamma D a,direction_unit a j] with z hz hy hq i k
    exact i (by rw [← hq,← hz k]; exact hy)
  obtain ⟨_,r⟩ := along_adjoint D α
  have b := touch r (o.mem_nhds u) p.1 c m e w
  rw [along,combine_apply] at b
  exact b

variable [I.Boundaryless]

theorem ControlDistance.admissible_iff (h : ControlDistance V) :
    (hV).Admissible dV f ↔ LipschitzWith 1 f :=
  ⟨fun p => (h.contact_iff p.1).mp (admissible_contact D p),h.admissible D⟩

/-- Smooth global vector fields and the travel-time metric defined by differentiable arcs.
No equiregularity, completeness, spanning hypothesis or heat kernel is required. -/
theorem ControlDistance.intrinsic (h : ControlDistance V) :
    (hV).Intrinsic dV := by
  intro x y
  constructor
  · rintro _ ⟨f,p,rfl⟩
    have q := ((h.admissible_iff D).mp p).dist_le_mul x y
    rw [Real.dist_eq,NNReal.coe_one,one_mul] at q
    exact (le_abs_self _).trans q
  intro r l
  obtain ⟨f,p,e⟩ := h.lower D x y
  exact l ⟨f,p,e.symm⟩

end VectorForm
end
end LiYau

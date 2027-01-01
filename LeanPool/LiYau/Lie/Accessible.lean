/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Reverse

/-! # Local accessibility and a compatible travel-time metric -/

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
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


/-- Every neighborhood of zero travel time reaches a neighborhood of the identity. -/
def Accessible (V : ι → GroupLieAlgebra I X) : Prop :=
  ∀ r > (0:ℝ), ∀ᶠ x in 𝓝 (1:X), ∃ t < r, Travel V 1 x t

namespace Reachable
variable (h : Reachable V)
include h

theorem infimum (x y : X) : IsGLB {r | Travel V x y r} (duration V x y) :=
  isGLB_csInf (h.finite x y) ⟨0,fun _ i => Travel.nonneg i⟩

theorem below (x y : X) : dual V x y ≤ duration V x y := by
  apply (h.infimum x y).2
  intro r hr
  apply (h.lub x y).2
  rintro _ ⟨f,c,b,rfl⟩
  exact (le_abs_self _).trans (Travel.bound hr c b)

theorem duration_zero (x : X) : duration V x x = 0 :=
  le_antisymm (Travel.refl V x).lower ((h.nonneg x x).trans (h.below x x))

theorem duration_symm (x y : X) : duration V x y = duration V y x :=
  le_antisymm ((h.infimum y x).2 fun _ p => (Travel.reverse p).lower)
    ((h.infimum x y).2 fun _ p => (Travel.reverse p).lower)

theorem duration_triangle (x y z : X) :
    duration V x z ≤ duration V x y + duration V y z := by
  rw [← sub_le_iff_le_add]
  apply (h.infimum x y).2
  intro r hr
  rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add]
  exact (h.infimum y z).2 fun _ hs => sub_le_iff_le_add.mpr
    (by rw [add_comm]; exact (Travel.join hr hs).lower)
end Reachable

namespace Accessible
variable [IsTopologicalGroup X] (A : Accessible V)
include A

theorem nearby (x : X) (p : 0 < r) : ∀ᶠ y in 𝓝 x, ∃ s < r, Travel V x y s := by
  have j : Tendsto (fun y => x⁻¹*y) (𝓝 x) (𝓝 1) := by
    simpa using! (continuous_const.mul continuous_id : Continuous (fun y : X => x⁻¹*y)).tendsto x
  filter_upwards [j.eventually (A r p)] with y hy
  obtain ⟨s,l,h⟩ := hy
  exact ⟨s,l,by simpa using h.shift x⟩

variable [PreconnectedSpace X]
theorem reachable : Reachable V := by
  let S := {x : X | ∃ r, Travel V 1 x r}
  have i : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨r,j⟩
    filter_upwards [A.nearby x one_pos] with y h
    obtain ⟨s,_,k⟩ := h
    exact ⟨_,j.join k⟩
  have c : IsOpen Sᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro x j
    filter_upwards [A.nearby x one_pos] with y h
    obtain ⟨s,_,k⟩ := h
    rintro ⟨r,d⟩
    exact j ⟨_,d.join k.reverse⟩
  have q : IsClopen S := ⟨by simpa using c.isClosed_compl,i⟩
  have e := q.eq_univ ⟨1,0,Travel.refl V 1⟩
  exact fun x => (show x ∈ S by rw [e]; trivial)

end Accessible
end Horizontal
end
end LiYau

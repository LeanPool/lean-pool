/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.SliceOrbit

/-! # Splitting off a transverse direction in parameter space -/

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
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}
variable [FiniteDimensional ℝ E] {P : Submodule ℝ E} {u w : E} {ψ : E → X}
open VectorField
local notation "J" => 𝓘(ℝ,E)
local instance : IsManifold I (minSmoothness ℝ 2) X := IsManifold.of_le (n:=∞) (by simp)

theorem slice_split (o : w ∉ P) (a : u ∈ P) :
    ∃ (L : E →L[ℝ] ℝ) (R : E →L[ℝ] E), P < P.comap R.toLinearMap ∧
      L u = 0 ∧ R u = u ∧ ∀ z, L z • w + R z = z := by
  obtain ⟨l,h,k⟩ := Submodule.exists_dual_map_eq_bot_of_notMem o inferInstance
  let L := (l w)⁻¹ • l.toContinuousLinearMap
  have b : L w = 1 := inv_mul_cancel₀ h
  have c (z : E) (i : z ∈ P) : L z = 0 := by
    have e : l z ∈ P.map l := ⟨z,i,rfl⟩
    rw [k,Submodule.mem_bot] at e
    change (l w)⁻¹ * l z = 0
    rw [e,mul_zero]
  let R := ContinuousLinearMap.id ℝ E - L.smulRight w
  have j (z : E) : R z = z - L z • w := rfl
  have g (z : E) (i : z ∈ P) : R z = z := by rw [j,c z i,zero_smul,sub_zero]
  refine ⟨L,R,⟨fun z i => ?_,fun m => o (m ?_)⟩,c _ a,g _ a,fun z => ?_⟩
  · change R z ∈ P
    rwa [g z i]
  · change R w ∈ P
    rw [j,b,one_smul,sub_self]
    exact P.zero_mem
  rw [j,add_sub_cancel]

end VectorForm
end
end LiYau

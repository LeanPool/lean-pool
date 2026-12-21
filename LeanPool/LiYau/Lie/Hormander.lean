/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Lie.Subalgebra
public import LeanPool.LiYau.Lie.AdBracket
public import LeanPool.LiYau.Lie.AdRank

/-! # The standard Hörmander condition and the rank test -/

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


variable [I.Boundaryless]
variable [FiniteDimensional ℝ E]
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
local instance : LieGroup I (minSmoothness ℝ 3) X := LieGroup.of_le (n:=∞) (by simp)

/-- The Lie algebra generation condition for the given family of horizontal generators. -/
def Hormander (V : ι → GroupLieAlgebra I X) : Prop :=
  LieSubalgebra.lieSpan ℝ (GroupLieAlgebra I X) (range V) = ⊤

private theorem span_closed {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {s : Set L} (S : Submodule ℝ L) (i : s ⊆ S)
    (b : ∀ x ∈ s, ∀ y ∈ S, ⁅x, y⁆ ∈ S)
    {x : L} (j : x ∈ LieSubalgebra.lieSpan ℝ L s) :
    x ∈ S ∧ ∀ y ∈ S, ⁅x,y⁆ ∈ S := by
  induction j using LieSubalgebra.lieSpan_induction with
  | mem x h => exact ⟨i h,b x h⟩
  | zero => simp
  | add x y _ _ u v =>
    exact ⟨S.add_mem u.1 v.1,fun z k => by rw [add_lie];exact S.add_mem (u.2 z k) (v.2 z k)⟩
  | smul a x _ u =>
    exact ⟨S.smul_mem a u.1,fun z k => by rw [smul_lie];exact S.smul_mem a (u.2 z k)⟩
  | lie x y _ _ u v =>
    refine ⟨u.2 y v.1,fun z k => ?_⟩
    rw [lie_lie]
    exact S.sub_mem (u.2 _ (v.2 z k)) (v.2 _ (u.2 z k))

local notation "T" => tangentSpaceCastModel I (1:X)
omit [Fintype ι]

theorem Hormander.generates (h : Hormander V) : Generates V := by
  intro S i b
  let L := S.comap (T).toLinearEquiv.toLinearMap
  have p : range V ⊆ L := range_subset_iff.mpr i
  have q : ∀ x ∈ range V, ∀ y ∈ L, ⁅x,y⁆ ∈ L := by
    rintro _ ⟨m,rfl⟩ y j
    change T ⁅V m,y⁆ ∈ S
    rw [← Bracket.infinitesimal_eq_bracket]
    exact b m _ j
  apply top_unique
  intro w _
  obtain ⟨x,rfl⟩ := (T).surjective w
  exact (span_closed (L:=GroupLieAlgebra I X) L p q (x:=x)
    (by rw [show LieSubalgebra.lieSpan ℝ _ (range V) = ⊤ from h];trivial)).1

theorem Generates.hormander (h : Generates V) : Hormander V := by
  let L := LieSubalgebra.lieSpan ℝ (GroupLieAlgebra I X) (range V)
  let S := L.toSubmodule.comap (T).symm.toLinearEquiv.toLinearMap
  have i (m : ι) : V m ∈ L := LieSubalgebra.subset_lieSpan (mem_range_self _)
  have e : S = ⊤ := by
    apply h
    · intro m
      change (T).symm (T (V m)) ∈ L
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact i m
    intro m w j
    obtain ⟨v,rfl⟩ := (T).surjective w
    change (T).symm (T v) ∈ L at j
    change (T).symm (infinitesimal (V m) (T v)) ∈ L
    rw [Bracket.infinitesimal_eq_bracket,ContinuousLinearEquiv.symm_apply_apply]
    rw [ContinuousLinearEquiv.symm_apply_apply] at j
    exact L.lie_mem (i m) j
  apply top_unique
  intro v _
  have j : T v ∈ S := by rw [e]; trivial
  change (T).symm (T v) ∈ L at j
  rwa [ContinuousLinearEquiv.symm_apply_apply] at j

theorem hormander_iff_rank :
    Hormander V ↔ adLayer V (Module.finrank ℝ E) = ⊤ :=
  (show Hormander V ↔ Generates V from ⟨Hormander.generates,Generates.hormander⟩).trans
    (generates_iff_rank V)

end Horizontal
end
end LiYau

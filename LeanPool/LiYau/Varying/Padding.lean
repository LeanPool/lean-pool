/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.DriftRank

/-! # Projection onto the original system with an extra zero generator -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Varying
open LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,E × ℝ)
variable [FiniteDimensional ℝ E] {V : ι → VectorForm.Field 𝓘(ℝ, E) E}
  {x : E} {A : ι → E → ℝ} (h : ∀ i, ContDiff ℝ ∞ (A i))

/-- Extension of a family by zero fields indexed by the additional summand. -/
def pad {β : Type*} (V : ι → VectorForm.Field J E) : ι ⊕ β → VectorForm.Field J E :=
  Sum.elim V (fun _ => ⟨fun _ => (0:E),contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const⟩)

omit [FiniteDimensional ℝ E] in
theorem pad_agrees {β : Type*} (V : ι → VectorForm.Field J E) :
    Agrees V (pad (β:=β) V) univ := fun _ _ => ⟨fun _ => rfl,fun _ => rfl⟩

theorem pad_rank {β : Type*} (b : BracketRank V x) :
    BracketRank (pad (β:=β) V) x := b.locality Sum.inl (fun _ => EventuallyEq.rfl)

omit [FiniteDimensional ℝ E] in
theorem pad_accessible {β : Type*} [Fintype β] [Fintype ι] (v : Accessible V) :
    Accessible (pad (β:=β) V) := by
  intro y r p
  filter_upwards [v y r p] with z h
  obtain ⟨s,j,k⟩ := h
  exact ⟨s,j,(pad_agrees V).extend k (fun _ _ _ _ => mem_univ _)⟩

theorem drift_zoom (V : ι → VectorForm.Field J E) :
    Zoom (drift V h) (pad V) Prod.fst 1 univ := by
  refine ⟨contMDiff_iff_contDiff.mpr contDiff_fst,isOpen_univ,?_⟩
  intro i z _
  rw [mfderiv_eq_fderiv,hasFDerivAt_fst.fderiv,one_smul]
  cases i <;> rfl

theorem drift_extra (V : ι → VectorForm.Field J E) (z : E × ℝ) :
    euclideanCorrection (drift V h) (.inr ()) z = 0 := by
  change -divE (fun _ : E × ℝ => ((0:E),1)) z = _
  rw [divE_trace (differentiableAt_const _),fderiv_fun_const]
  simp
end
end LiYau.Varying

/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.MassControl

/-! # Point evaluation is bounded by the local L¹ norm -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Subelliptic.Localizer
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ν : Measure E}
  {K : TopologicalSpace.Compacts E} {O : Set E}
local notation "D" => 𝓓_{K}(E, ℝ)
local notation "H" => Lp ℝ 1 ν
variable [Fintype ι] {T : VF E} {X : ι → VF E} {q : ι → Coeff E}
variable [ν.IsAddHaarMeasure] (o : IsOpen O)
  (b : ∀ K : TopologicalSpace.Compacts E, (K : Set E) ⊆ O → Rank T X K)
local notation "W" => solutions ν O T X q
include o b

theorem point_control {x : E} (i : x ∈ O) :
    ∃ C : ℝ, ∀ v : W, ∀ g : E → ℝ, (⇑v.val =ᵐ[ν.restrict O] g) →
      ContinuousAt g x → ‖g x‖ ≤ C * ‖v‖ := by
  obtain ⟨r,j,k⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds i)
  let K : TopologicalSpace.Compacts E := ⟨closedBall x r,isCompact_closedBall _ _⟩
  obtain ⟨C,_,a⟩ := mass_control (ν:=ν) (K:=K) (q:=q) o b k
  refine ⟨C,fun v g h d => ?_⟩
  apply le_of_forall_pos_le_add
  intro ε e
  have n : (K : Set E) ∩ g ⁻¹' ball (g x) ε ∈ 𝓝 x :=
    inter_mem (closedBall_mem_nhds x j) (d.preimage_mem_nhds (ball_mem_nhds _ e))
  obtain ⟨t,p,l⟩ := nhds_basis_closedBall.mem_iff.mp n
  let L : TopologicalSpace.Compacts E := ⟨closedBall x t,isCompact_closedBall _ _⟩
  have u : (L : Set E) ⊆ K := l.trans inter_subset_left
  have m : 0 < ν.real L := ENNReal.toReal_pos (measure_closedBall_pos ν x p).ne'
    L.isCompact.measure_lt_top.ne
  have y := h.filter_mono (ae_mono (Measure.restrict_mono (u.trans k) le_rfl))
  have z : IntegrableOn g L ν := ((L1.integrable_coeFn v.val).integrableOn).congr y
  have A := a v L u
  rw [integral_congr_ae y] at A
  have B : ‖∫ y in L, g x - g y ∂ν‖ ≤ ε * ν.real L :=
    norm_setIntegral_le_of_norm_le_const L.isCompact.measure_lt_top fun y hy => by
      rw [← dist_eq_norm,dist_comm]
      exact (mem_ball.mp (l hy).2).le
  rw [integral_sub (integrableOn_const L.isCompact.measure_lt_top.ne) z,setIntegral_const] at B
  have w := (norm_le_norm_sub_add (ν.real L • g x) (∫ y in L, g y ∂ν)).trans (add_le_add B A)
  rw [norm_smul,Real.norm_of_nonneg m.le] at w
  apply le_of_mul_le_mul_left _ m
  linarith

end
end LiYau.Subelliptic.Localizer

/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.PhysicalHardRateBothVariables
import all LeanPool.FermiWindowDepletion.C181Broader.FixedBodyPlaneMonotone
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10FixedBody
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10ActionComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Physical Hard Rate Monotone -/

public section
noncomputable section
open Set MeasureTheory Filter ContinuousLinearMap
open scoped InnerProductSpace Pointwise ENNReal Topology
namespace C181Broader

private def SpatialGramData {E Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] (G : E →L[ℂ] Y) : Prop :=
  ∃ (I : Type) (b : HilbertBasis I ℂ E) (ls : I → ℝ) (ε : ℝ), 0<ε ∧
    (∀ i, (G.adjoint ∘L G) (b i)=(ls i : ℂ) • b i) ∧
    (∀ i, 0 ≤ ls i) ∧ (∀ i, ε ≤ 1-ls i) ∧ Summable ls

private theorem spatialGramData_of_trace {E Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ
  E]
    [CompleteSpace E] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (G : E →L[ℂ] Y) {B : ℝ} (gap : ‖G‖ < 1)
    (bound : ∀ {I : Type} (v : I → E), Orthonormal ℂ v → ∀ t : Finset I, ∑ i ∈ t, ‖G (v i)‖^2 ≤
      B) :
    SpatialGramData G := by
  obtain ⟨I, b, l, e, pos, eig, nonneg, floor, summ, _⟩ := eq10GramFromTrace G gap bound
  exact ⟨I, b, l, e, pos, eig, nonneg, floor, summ⟩

private theorem compact_aperture_gap {d : ℕ} (hd : 0 < d) (A F : Set (PhysicalSpace d))
    (hA : IsCompact A) (hF : IsCompact F) (R : ℝ) (hR : 1 ≤ R) :
    ‖eq10PlaneInside F (R • A)‖ < 1 ∧ volume (eq10CycleBand F) ≠ ⊤ := by
  classical
  obtain ⟨MA, hMA⟩ := hA.isBounded.subset_closedBall (0 : PhysicalSpace d)
  obtain ⟨MF, hMF⟩ := hF.isBounded.subset_closedBall (0 : PhysicalSpace d)
  have pi₂ : 0 < 2 * Real.pi := by positivity
  let Amax := max 1 MA
  let M := max 1 (MF / (2 * Real.pi))
  have mA : 0 ≤ Amax := zero_le_one.trans (le_max_left _ _)
  have fb : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M := by
    intro p hp
    have z : ‖(2 * Real.pi) • p‖ ≤ MF := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hMF hp
    rw [norm_smul, Real.norm_of_nonneg pi₂.le] at z
    exact ((le_div_iff₀ pi₂).2 (by linarith only [z])).trans (le_max_right _ _)
  have fF : volume (eq10CycleBand F) ≠ ⊤ := by
    have he : eq10CycleBand F = ((2 * Real.pi)⁻¹ : ℝ) • F := by
      ext p
      change (2 * Real.pi) • p ∈ F ↔ p ∈ ((2 * Real.pi)⁻¹ : ℝ) • F
      rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero pi₂.ne'), inv_inv]
    rw [he]
    exact (hF.smul _).measure_lt_top.ne
  have ap (R : ℝ) (hr : 1 ≤ R) (x : PhysicalSpace d) (hx : x ∈ R • A) :
      ‖x‖ ≤ Amax * R := by
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hr), mul_comm Amax]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hr)
    exact (by simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hMA hy : ‖y‖ ≤
      MA).trans
      (le_max_right _ _)
  exact ⟨eq10PlaneInside_norm_lt_one hd hF.measurableSet (hA.smul R).measurableSet
    (le_max_left _ _) mA hR fb (ap R hR), fF⟩

private theorem compact_singular_data {d : ℕ} (hd : 0 < d) (A F : Set (PhysicalSpace d))
    (hA : IsCompact A) (hF : IsCompact F) (R : ℝ) (hR : 1 ≤ R) : SpatialGramData (eq10PlaneInside F
      (R • A)) := by
  obtain ⟨gap, ff⟩ := compact_aperture_gap hd A F hA hF R hR
  exact spatialGramData_of_trace (eq10PlaneInside F (R • A)) gap
    (fun v hv t => eq10PlaneInside_traceBudget hF.measurableSet ff (hA.smul R).measure_lt_top.ne
      v hv t)

/-- Inclusion of arbitrary compact observation windows at the same R≥1
orders the actual (finite-R) hard action; no assumed event coupling. -/
theorem actual_hard_action_mono_compact_window {d : ℕ} (hd : 0 < d) (A B F : Set (PhysicalSpace d))
    (ac : IsCompact A) (bc : IsCompact B) (fc : IsCompact F) (inc : A ⊆ B) (R : ℝ) (hR : 1 ≤ R) :
    -Real.log (eq10AngularSeries F (R • A) 0) ≤ -Real.log (eq10AngularSeries F (R • B) 0) := by
  classical
  obtain ⟨I, e, l, δ, p, diag, z, fl, summ⟩ := compact_singular_data hd A F ac fc R hR
  obtain ⟨J, g, k, ε, q, kdiag, kz, kfl, ksumm⟩ := compact_singular_data hd B F bc fc R hR
  obtain ⟨IV, u, _⟩ := exists_hilbertBasis (𝕜:=ℂ) (E:=Lp ℂ 2 ((volume : Measure (PhysicalSpace
    d)).restrict (R • A)))
  obtain ⟨JV, v, _⟩ := exists_hilbertBasis (𝕜:=ℂ) (E:=Lp ℂ 2 ((volume : Measure (PhysicalSpace
    d)).restrict (R • B)))
  have one := tendsto_nhds_unique ((actual_compact_hard_series hd A F ac fc hR).2 u)
    (eq10_spatial_determinant_action _ e l diag p le_rfl zero_le_one z fl summ u)
  have two := tendsto_nhds_unique ((actual_compact_hard_series hd B F bc fc hR).2 v)
    (eq10_spatial_determinant_action _ g k kdiag q le_rfl zero_le_one kz kfl ksumm v)
  rw [one, two]
  have inclusion : R • A ⊆ R • B := by
    rintro _ ⟨x, hx, rfl⟩;exact ⟨x, inc hx, rfl⟩
  exact fixedBody_exact_hard_action_order (eq10PlaneInside F (R • A)) (eq10PlaneInside F (R • B))
    e g l k diag kdiag z kz p q fl kfl ksumm (fixedBody_plane_inside_sq_mono (F:=F) inclusion)

/-- Actual canonical J is separately inclusion-monotone in both physical
arguments, with arbitrary positions; no chosen DPP premise. -/
theorem physicalHardRate_body_mono {d : ℕ} (hd : 0 < d) (A B F : Set (PhysicalSpace d))
    (ac : IsCompact A) (bc : IsCompact B) (fc : IsCompact F) (av : Convex ℝ A) (bv : Convex ℝ B)
    (fv : Convex ℝ F) (ai : (interior A).Nonempty) (bi : (interior B).Nonempty)
    (fi : (interior F).Nonempty) (inc : A ⊆ B) :
    physicalHardRate A F ≤ physicalHardRate B F ∧ physicalHardRate F A ≤ physicalHardRate F B := by
  have low := (physicalHardRate_exists_pos hd A F ac fc av fv ai fi).2
  have high := (physicalHardRate_exists_pos hd B F bc fc bv fv bi fi).2
  have m : physicalHardRate A F ≤ physicalHardRate B F := by
    apply le_of_tendsto_of_tendsto low high
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact div_le_div_of_nonneg_right (actual_hard_action_mono_compact_window hd A B F ac bc fc
      inc R hR)
      (pow_nonneg (zero_le_one.trans hR) _)
  refine ⟨m, ?_⟩
  rwa [← physicalHardRate_symmetric hd A F ac fc av fv ai fi, ← physicalHardRate_symmetric hd B F
    bc fc bv fv bi fi]

end C181Broader

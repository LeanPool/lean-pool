/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.MassEvaluation

/-! # Interior bounds of every order in terms of local L¹ mass -/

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
variable (o : IsOpen O)
  (b : ∀ K : TopologicalSpace.Compacts E, (K : Set E) ⊆ O → Rank T X K)

include o b

theorem interior_jet (ν : Measure E) [ν.IsAddHaarMeasure] (q : ι → Coeff E)
    {S : Set E} (k : IsCompact S) (i : S ⊆ O) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : E → ℝ, IntegrableOn g O ν → ContinuousOn g O →
      (∀ L : TopologicalSpace.Compacts E, (L : Set E) ⊆ O → Weak L ν g T X q) →
      ∀ x ∈ S, ‖iteratedFDeriv ℝ n g x‖ ≤ C * ∫ y in O, ‖g y‖ ∂ν := by
  obtain ⟨L,h,d⟩ := evaluation (ν:=ν) (q:=q) o b
  have a : ContinuousOn (iteratedFDeriv ℝ n L) S := fun x j =>
    ((h.contDiffAt (o.mem_nhds (i j))).continuousAt_iteratedFDeriv
      (by simp)).continuousWithinAt
  obtain ⟨C,c⟩ := k.exists_bound_of_continuousOn a
  refine ⟨max C 1,by positivity,fun g m r w x j => ?_⟩
  let v := (m.integrable_indicator o.measurableSet).toL1 _
  have l : ⇑v =ᵐ[ν] O.indicator g := Integrable.coeFn_toL1 _
  have y : ⇑v =ᵐ[ν.restrict O] g := by
    filter_upwards [ae_restrict_mem o.measurableSet,ae_restrict_of_ae l] with z hz e
    exact e.trans (indicator_of_mem hz _)
  have f : v ∈ solutions ν O T X q := by
    apply mem_solutions.mpr
    intro K u φ
    refine Eq.trans (integral_congr_ae ?_) (w K u φ)
    filter_upwards [y.filter_mono (ae_mono (Measure.restrict_mono u le_rfl))] with z hz
    rw [hz]
  let V : solutions ν O T X q := ⟨v,f⟩
  have e : g =ᶠ[𝓝 x] fun z => L z V := by
    filter_upwards [o.mem_nhds (i j)] with z hz
    exact (d z hz V g y (r.continuousAt (o.mem_nhds hz))).symm
  have t : ‖V‖ = ∫ y in O, ‖g y‖ ∂ν := by
    change ‖v‖ = _
    rw [L1.norm_eq_integral_norm,← integral_indicator o.measurableSet]
    apply integral_congr_ae
    filter_upwards [l] with z hz
    rw [hz,norm_indicator_eq_indicator_norm]
  rw [(e.iteratedFDeriv (𝕜:=ℝ) n).self_of_nhds,← t,mul_comm (max C 1)]
  exact (norm_iteratedFDeriv_clm_apply_const (h.contDiffAt (o.mem_nhds (i j)))
    (by simp)).trans (mul_le_mul_of_nonneg_left ((c x j).trans (le_max_left _ _)) (norm_nonneg _))

end
end LiYau.Subelliptic.Localizer

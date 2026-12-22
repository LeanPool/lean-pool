/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.HeatCeiling
public import LeanPool.LiYau.Form.KernelPair

/-! # Positive L¹ contraction from symmetry and the sub-Markov property -/

@[expose] public section

open MeasureTheory Set Filter Topology
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet) {t : ℝ} {v u : Lp ℝ 2 μ}

theorem heat_sub_ceiling {C : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ C)
    (i : ∀ᵐ x ∂μ, u x - v x ≤ C) : ∀ᵐ x ∂μ, h.heat t u x - h.heat t v x ≤ C := by
  have j := h.heat_ceiling (v:=u-v) ht hc (by
    filter_upwards [i,Lp.coeFn_sub u v] with x hx hy
    rwa [hy,Pi.sub_apply])
  change ∀ᵐ x ∂μ, h.heatMap t (u-v) x ≤ C at j
  rw [map_sub] at j
  filter_upwards [j,Lp.coeFn_sub (h.heatMap t u) (h.heatMap t v)] with x hx hy
  rw [hy,Pi.sub_apply] at hx
  exact hx

theorem heat_mass [SigmaFinite μ] (ht : 0 ≤ t) (i : Integrable v μ)
    (p : ∀ᵐ x ∂μ, 0 ≤ v x) :
    Integrable (h.heat t v) μ ∧ (∫ x, h.heat t v x ∂μ) ≤ ∫ x, v x ∂μ := by
  have C : AECover μ atTop (spanningSets μ) := by
    refine ⟨Eventually.of_forall fun x => ?_,measurableSet_spanningSets _⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp (show x ∈ ⋃ n, spanningSets μ n by simp)
    exact (eventually_ge_atTop n).mono fun m hm => spanningSets_mono hm hn
  have u (n : ℕ) : IntegrableOn (h.heat t v) (spanningSets μ n) μ :=
    by
      let : IsFiniteMeasure (μ.restrict (spanningSets μ n)) :=
        isFiniteMeasure_restrict.mpr (measure_spanningSets_lt_top μ n).ne
      exact ((Lp.memLp (h.heat t v)).restrict _).integrable (by norm_num)
  have q : ∀ᶠ n in atTop, (∫ x in spanningSets μ n, h.heat t v x ∂μ) ≤ ∫ x, v x ∂μ := by
    refine Eventually.of_forall fun n => ?_
    let S := spanningSets μ n
    have m : MeasurableSet S := measurableSet_spanningSets μ n
    let w := indicatorConstLp 2 m (measure_spanningSets_lt_top μ n).ne (1:ℝ)
    have r : ⇑w =ᵐ[μ] S.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
    have b := h.heat_ceiling (v:=w) ht zero_le_one (by
      filter_upwards [r] with x hx
      rw [hx]; by_cases e : x ∈ S <;> simp [e])
    have E : (∫ x in S, h.heat t v x ∂μ) = inner ℝ (h.heat t v) w := by
      rw [← integral_indicator m,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [r] with x hx
      rw [hx]
      by_cases e : x ∈ S <;> simp [e,RCLike.inner_apply]
    rw [E,h.heat_symm ht,L2.inner_def]
    apply integral_mono_ae (L2.integrable_inner (𝕜:=ℝ) v (h.heat t w)) i
    filter_upwards [b,p] with x hx hy
    simpa [RCLike.inner_apply,mul_comm] using mul_le_of_le_one_left hy hx
  have j := C.integrable_of_integral_bounded_of_nonneg_ae _ u (h.heat_nonneg ht _ p) q
  exact ⟨j,le_of_tendsto (C.integral_tendsto_of_countably_generated j) q⟩

end
end LiYau.FormData.IsDirichlet

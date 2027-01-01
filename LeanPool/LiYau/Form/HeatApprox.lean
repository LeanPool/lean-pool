/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.EnergyDecay
public import LeanPool.LiYau.Form.HeatCeiling
public import LeanPool.LiYau.PartRestriction

/-! # Strong approximation by heat flow and convergence of localized energies -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}
namespace IsDirichlet
variable [CompleteSpace F] (h : D.IsDirichlet)

variable {s : ℕ → ℝ} {M t : ℝ} {u : Lp ℝ 2 μ}

theorem heatLift_limit (a : F) (p : ∀ n, 0 < s n) (l : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => h.heatLift (D.j a) (s n)) atTop (𝓝 a) := by
  apply h.graph_limit _ (tendsto_const_nhds (x := a)) (fun n => h.energy_contract (p n) a)
  have q := ((h.heat_continuous (D.j a)).tendsto 0).comp l
  rw [h.heat_zero] at q
  exact q.congr (fun n => (h.j_heatLift _ (p n)).symm)

theorem heat_abs_bound (ht : 0 ≤ t) (p : 0 ≤ M) (i : ∀ᵐ x ∂μ, |u x| ≤ M) :
    ∀ᵐ x ∂μ, |h.heat t u x| ≤ M := by
  have b : ∀ᵐ x ∂μ, (-u : Lp ℝ 2 μ) x ≤ M := by
    filter_upwards [i,Lp.coeFn_neg u] with x hx hy
    rw [hy,Pi.neg_apply]
    exact (neg_le_abs _).trans hx
  have r := h.heat_ceiling ht p b
  rw [show h.heat t (-u) = -h.heat t u from map_neg (h.heatMap t) u] at r
  filter_upwards [r,Lp.coeFn_neg (h.heat t u),h.heat_ceiling ht p
    (i.mono fun _ hx => (le_abs_self _).trans hx)] with x hx hy hz
  rw [hy,Pi.neg_apply] at hx
  exact abs_le.mpr ⟨neg_le.mp hx,hz⟩

variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]
  [SigmaFinite μ] (d : h.EnergyDominant)

theorem formGamma_set_continuous (i : MeasurableSet U) :
    Continuous (fun a => ∫ x in U, h.formGamma d a x ∂μ) := by
  have e (a : F) : (∫ x in U, h.formGamma d a x ∂μ) =
      ‖cutL2 i (h.formSlope d a)‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,← integral_subtype_comap i]
    apply integral_congr_ae
    filter_upwards [cutL2_ae i (h.formSlope d a)] with x hx
    rw [hx,formGamma,Real.inner_apply,sq]
  simp_rw [e]
  exact ((cutL2 i).continuous.comp (h.formSlope_lipschitz d).continuous).norm.pow 2

end IsDirichlet
end
end LiYau.FormData

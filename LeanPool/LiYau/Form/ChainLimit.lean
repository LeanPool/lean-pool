/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.ChainPower

/-! # Continuous initial values of cutoff heat approximations to local elliptic chains -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Kernel
variable (K : h.Kernel p)
include K m
variable (hc : 1 ≤ c)
    (Dbl : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R →
      μ (ball x (2 * r)) ≤ ENNReal.ofReal c * μ (ball x r))
    (hC : 0 ≤ C) (W : h.HasWBE d p R C) (hR : 0 < R)
include hc Dbl hC W hR
open ShortTimeKernel

variable {r t : ℝ} {o x : X} {U : Set X} {a : ℕ → F} {χ g : X → ℝ}
  {B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

omit m hc Dbl hC W hR [LocallyCompactSpace X] [SecondCountableTopology X] [μ.Regular]
    [SigmaFinite μ] [CompleteSpace X] [μ.IsOpenPosMeasure] in
theorem chainRow_trace (e : ∀ u, ⇑(B u) =ᵐ[μ] fun x => χ x * u x)
    (a : ℕ → F) :
    ∃ s : ℕ → ℝ, (∀ n, 0 < s n) ∧ Tendsto s atTop (𝓝 0) ∧
      ∀ᵐ y ∂μ, Tendsto (fun n => K.chainRow h B a 0 (s n) y) atTop
        (𝓝 (χ y * D.j (a 0) y)) := by
  let z (n : ℕ) := 1/((n:ℝ)+1)
  have i (n : ℕ) : 0 < z n := by unfold z; positivity
  have j : Tendsto z atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let v := B (D.j (a 0))
  have L : Tendsto (fun n => h.heat (z n^2) v) atTop (𝓝 v) := by
    simpa [Function.comp_def,h.heat_zero] using ((h.heat_continuous v).tendsto 0).comp
      (by simpa using j.pow 2 : Tendsto (fun n => z n^2) atTop (𝓝 0))
  obtain ⟨k,hk,y⟩ := (tendstoInMeasure_of_tendsto_Lp L).exists_seq_tendsto_ae
  refine ⟨z ∘ k,fun _ => i _,j.comp hk.tendsto_atTop,?_⟩
  filter_upwards [y,e (D.j (a 0)),ae_all_iff.mpr (fun n => K.heat_version (pow_pos (i n) 2) v)]
    with x hx he hy
  rw [← he]
  apply hx.congr
  intro n
  rw [Function.comp_apply,hy]
  unfold v chainRow
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [e (D.j (a 0)),e (K.row (z (k n)^2) x)] with y h₁ h₂
  simp only [RCLike.inner_apply,conj_trivial,h₁,h₂]
  ring

theorem wbe_chain_limit (hr : 0 < r) (j : r ≤ R) (u : r ≤ 1) (k : ball o r ⊆ U)
    (P : a ∈ D.chains U) :
    ∃ v, ContinuousOn v (ball o (r/4)) ∧ ⇑(D.j (a 0)) =ᵐ[μ.restrict (ball o (r/4))] v := by
  obtain ⟨χ,g,q,y,l,z⟩ := K.wbe_spatial_cut h d m hc Dbl hC W hR o hr j
  obtain ⟨B,e⟩ := q.multiplier h d
  have H := K.wbe_chain_estimate h d m hc Dbl hC W hR hr j q y l z e P (y.trans k)
  obtain ⟨n,b⟩ := K.wbe_chain_power h d m hc Dbl hC W hR hr j u q y e a
  obtain ⟨N,hN,i⟩ := H.bounded_derivative hr u b
  obtain ⟨s,p₀,lim,w⟩ := K.chainRow_trace h e a
  obtain ⟨v,hv,mv⟩ := derivative_limit hr i hN (fun t ht =>
    (continuous_const.inner (B.continuous.comp (K.row_continuous (pow_pos ht 2)))).continuousOn)
    p₀ lim
  refine ⟨v,hv,?_⟩
  filter_upwards [ae_restrict_of_ae w,ae_restrict_mem measurableSet_ball] with x hx hi
  rw [q.one x (ball_subset_ball (by linarith : r/4 ≤ r/2) hi),one_mul] at hx
  exact tendsto_nhds_unique hx (mv x hi)

end Kernel
end
end LiYau.FormData.IsDirichlet

/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SourceEdgeSaddleData

/-! # Positive flight time between ordered points of a source edge

Source: manuscript §§2.2–2.4, lines 209–274.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.SourceEdgeSaddleData
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

/-- Two ordered interior edge points are joined in strictly positive physical time.

Source: §§2.2–2.4, lines 209–274, the finite regular portions of the source connections.
DAG: G11D_SourceEdgeRegularSegment.
Proof: the reciprocal clock for the positive scalar speed is strictly increasing
and maps (0,1) onto the real line. Its inverse solves the scalar ODE. Translate its
time by the clock value at x and compose with the original edge. The flight time
is clock(y)-clock(x)>0, and the inverse identities give both endpoints. The chain
rule and the source tangent identity give the original field derivative at every
real time. Positive speed and nonzero edge tangent exclude stationary points.
Strict increase and edge injectivity give injectivity of this complete trajectory. -/
theorem Data.positiveTimeSegment {s : ℕ} {d : HostSourceFamily.Data s} {T δ : ℝ}
    (S : Data d T δ) (e : Edge s) (τ : ℝ) (hτ : |τ| < δ)
    (x y : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (hxy : x < y) :
    ∃ (L : ℝ) (γ : ℝ → Plane), 0 < L ∧
      γ 0 = edgePoint d e x ∧ γ L = edgePoint d e y ∧
      Function.Injective γ ∧
      (∀ t, HasDerivAt γ (parameterField d T (0, τ) (γ t)) t) ∧
      (∀ t, parameterField d T (0, τ) (γ t) ≠ 0) := by
  have ha : ContDiffOn ℝ 1 (S.speed e τ) (S.speedDomain e) :=
    ((S.speed_smooth e).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun r hr ↦ ⟨mem_univ τ, hr⟩)).of_le (by simp)
  obtain ⟨_, hclock, _, hdclock, honto, _, _⟩ := reciprocalClock
    (S.speed e τ) (S.speedDomain e) (S.speedDomain_open e) (S.speedDomain_contains e)
    ha (S.speed_zero e τ hτ) (S.speed_one e τ hτ) (S.speed_pos e τ hτ)
  obtain ⟨θ, _, hθmono, hθrange, _, hθclock, hθd, _, _⟩ :=
    monotoneClockInverse _ (fun r ↦ (S.speed e τ r)⁻¹) hclock honto
      ((ha.continuousOn.mono (Ioo_subset_Icc_self.trans (S.speedDomain_contains e))).inv₀
        (fun r hr ↦ (S.speed_pos e τ hτ r hr).ne'))
      (fun r hr ↦ inv_pos.mpr (S.speed_pos e τ hτ r hr)) hdclock
  let clock := fun r ↦ ∫ u in (1 / 2 : ℝ)..r, (S.speed e τ u)⁻¹
  let η := fun t ↦ θ (t + clock x)
  have hηmem (t : ℝ) : η t ∈ Ioo (0 : ℝ) 1 := hθrange ▸ mem_range_self _
  have hηd (t : ℝ) : HasDerivAt η (S.speed e τ (η t)) t := by
    simpa only [η, Function.comp_def, inv_inv, mul_one, id_eq] using
      (hθd (t + clock x)).comp t ((hasDerivAt_id t).add_const (clock x))
  let γ := fun t ↦ edgePoint d e (η t)
  refine ⟨clock y - clock x, γ, sub_pos.mpr (hclock hx hy hxy), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [γ, η, zero_add, clock, hθclock x hx]
  · simp only [γ, η, sub_add_cancel, clock, hθclock y hy]
  · intro t u h
    have hh := S.edge_injective e (Ioo_subset_Icc_self (hηmem t))
      (Ioo_subset_Icc_self (hηmem u)) h
    exact add_right_cancel (hθmono.injective hh)
  · intro t
    rw [show γ t = edgePoint d e (η t) from rfl,
      S.tangent_identity e τ hτ _ (Ioo_subset_Icc_self (hηmem t))]
    exact ((S.edge_smooth e _ (Ioo_subset_Icc_self (hηmem t))).differentiableAt
      (by simp)).hasDerivAt.scomp t (hηd t)
  · intro t
    rw [show γ t = edgePoint d e (η t) from rfl,
      S.tangent_identity e τ hτ _ (Ioo_subset_Icc_self (hηmem t))]
    exact smul_ne_zero (S.speed_pos e τ hτ _ (hηmem t)).ne'
      (S.edge_regular e _ (Ioo_subset_Icc_self (hηmem t)))

end Hilbert16.SourceEdgeSaddleData

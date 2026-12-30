/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Component
public import LeanPool.MandelbrotLocalConnectivity.Delay
public import LeanPool.MandelbrotLocalConnectivity.SatConfig

/-! # One satellite component: all the settings of the later sections

Input: `AMap.SatCore`, `FinOrb.Comp` for the component and its parent, and accepted facts. Output:
`Delay.Sat` (Section 8), `Near.Component` (Section 15).
-/

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate

namespace MLC.SatAll
open MLC.Vertex MLC.AMap MLC.FinOrb MLC.SatRoot MLC.SatConf MLC.Near

/--
**The wake.** PROVED where used (`Orbit.orbit`), [Mil00b, Corollary 9.2]: `W` is the wake of `H =
ψ(𝔻)`, `mm c` the multiplier at `c` of the cycle that is attracting in the
parent `H⁻ = ψp(𝔻)`; it continues over the root of `H`, and in the wake this cycle is repelling.
-/
structure Wake (ψp ψ : ℂ → ℂ) (mm : ℂ → ℂ) (W : Set ℂ) : Prop where
  an : AnalyticAt ℂ mm (ψ 1)
  par : ∀ c ∈ ψp '' ball 0 1, ‖mm c‖ < 1 ∧ ψp (mm c) = c
  isOpen : IsOpen W
  sub : ψ '' ball 0 1 ⊆ W
  rep : ∀ c ∈ W, 1 < ‖mm c‖

lemma injOn_of_chart' {κ : ℝ} {ψp : ℂ → ℂ} (h : Chart.IsChart' κ ψp) : InjOn ψp (ball 0 1) := by
  rcases h with h | rfl
  · exact h.inj
  · intro x hx y hy h
    simp only [Chart.cardioid] at h
    have h1 : (x - y) * (2 - x - y) = 0 := by linear_combination 4 * h
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact sub_eq_zero.1 h2
    · have h3 : ‖x + y‖ = 2 := by rw [show x + y = 2 by linear_combination -h2]; norm_num
      linarith [norm_add_le x y, mem_ball_zero_iff.1 hx, mem_ball_zero_iff.1 hy]

lemma dψp_ne {κ εF : ℝ} (hκ : 0 < κ) {ψp ψ : ℂ → ℂ} {nm k : ℕ} {ξ : ℂ} {V : ℂ → ℂ}
    (D : SatCore κ εF ψp ψ nm k ξ V) : deriv ψp ξ ≠ 0 := fun h =>
  by
  have h1 : deriv ψ 1 = 0 := by rw [D.der, h]; simp
  exact
    Koebe.deriv_ne_zero_of_injOn isOpen_ball
      (D.chart.diff.mono (ball_subset_ball' (by rw [dist_zero_right, norm_one]; linarith)))
      (D.chart.inj_circle 1 (by simp)) (mem_ball_self hκ) h1

/-- the continued multiplier agrees with that of the vertices near the root -/
lemma mm_eq {κ εF : ℝ} (hκ : 0 < κ) {ψp ψ : ℂ → ℂ} {nm k : ℕ} {ξ : ℂ} {V : ℂ → ℂ}
    (D : SatCore κ εF ψp ψ nm k ξ V) (hpar : Comp κ ψp nm) {mm : ℂ → ℂ} {W : Set ℂ}
    (hW : Wake ψp ψ mm W) : ∀ᶠ μ in 𝓝[ball 0 1] 1, mm (ψ μ) = m nm (ψ μ) (V μ) :=
  by
  have hξ : ‖ξ‖ = 1 := D.prim.norm'_eq_one (by have := D.two_le; omega)
  have a1 : AnalyticAt ℂ ψp ξ := hpar.analytic (by rw [hξ]; linarith)
  have a2 : AnalyticAt ℂ (fun η => mm (ψp η)) ξ := by
    have := hW.an; rw [D.root] at this; exact this.comp a1
  have h1 : ∀ᶠ η in 𝓝 ξ, mm (ψp η) = η :=
    by
    refine (a2.frequently_eq_iff_eventually_eq analyticAt_id).1 ?_
    have hcl : ξ ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hξ]
    have h2 : ∃ᶠ η in 𝓝[ball 0 1] ξ, mm (ψp η) = id η :=
      by
      have := mem_closure_iff_nhdsWithin_neBot.1 hcl
      refine Eventually.frequently ?_
      filter_upwards [self_mem_nhdsWithin] with η hη
      obtain ⟨h3, h4⟩ := hW.par _ ⟨η, hη, rfl⟩
      exact injOn_of_chart' D.parent (mem_ball_zero_iff.2 h3) hη h4
    refine h2.filter_mono (nhdsWithin_mono _ fun η hη h => ?_)
    rw [mem_singleton_iff.1 h, mem_ball_zero_iff, hξ] at hη; exact lt_irrefl _ hη
  filter_upwards [D.V_lim.eventually h1, D.V_chart] with μ h3 h4
  rw [h4] at h3; exact h3

/-- **`Delay.Sat` for every satellite component** -/
theorem exists_delaySat (hS : Near.Schottky) (hB : BasinFact) (hP : ParabolicFact)
    {κ εF : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hεF : 0 < εF) (hFκ : εF ≤ κ) :
    ∃ C₁ : ℝ,
      1 ≤ C₁ ∧
        ∀ (ψp ψ : ℂ → ℂ) (nm k : ℕ) (ξ : ℂ) (V : ℂ → ℂ),
          SatCore κ εF ψp ψ nm k ξ V →
            Comp κ ψp nm →
              Comp κ ψ (k * nm) → (∃ mm W, Wake ψp ψ mm W) → Delay.Sat κ C₁ ψp ψ nm k :=
  by
  obtain ⟨C₁, hC₁, H⟩ := attached_fields hS hB hP hκ hεF hFκ
  refine ⟨C₁, hC₁, fun ψp ψ nm k ξ V D hpar hcomp ⟨mm, W, hW⟩ => ?_⟩
  obtain ⟨Z, h1, h2, h3, h4, h5⟩ := H ψp ψ nm k ξ V D
  have hψ : DifferentiableOn ℂ ψ (ball 0 1) :=
    D.chart.diff.mono (ball_subset_ball (by linarith [hκ.1]))
  have hψ1 : AnalyticAt ℂ ψ 1 := hcomp.analytic (by rw [norm_one]; linarith [hκ.1])
  exact
    ⟨hpar, hcomp,
      ⟨ξ, Z, mm, W, D.parent, D.chart, D.two_le, D.prim, D.root, h1, h2, h3, h4,
        h5 mm hW.an (mm_eq hκ.1 D hpar hW), hW.an, hW.par, hW.isOpen, hW.sub, hW.rep⟩,
      touch hB hP D.nm_pos D.two_le D.prim hψ hψ1 D.cyc D.V_branch D.V_lim⟩

/-- `ξ = e(ν/k)` and `ν'` with `ν ν' = 1` mod `k` -/
lemma exists_ν {ξ : ℂ} {k : ℕ} (hk : 2 ≤ k) (hξ : IsPrimitiveRoot ξ k) :
    ∃ ν ν' : ℕ,
      ξ = exp (2 * π * I * (ν / k)) ∧
        ξ ^ ν' = exp (2 * π * I / k) ∧ (k : ℤ) ∣ (ν : ℤ) * ν' - 1 :=
  by
  have hk0 : k ≠ 0 := by omega
  have : NeZero k := ⟨hk0⟩
  have he := Complex.isPrimitiveRoot_exp k hk0
  obtain ⟨ν, -, hν⟩ := he.eq_pow_of_pow_eq_one hξ.pow_eq_one
  obtain ⟨ν', -, hν'⟩ := hξ.eq_pow_of_pow_eq_one he.pow_eq_one
  refine ⟨ν, ν', ?_, hν', ?_⟩
  · rw [← hν, ← Complex.exp_natCast_mul]; congr 1; ring
  · have h1 : exp (2 * π * I / k) ^ (ν * ν') = exp (2 * π * I / k) ^ 1 := by
      rw [pow_mul, hν, hν', pow_one]
    refine (he.zpow_eq_one_iff_dvd _).1 ?_
    rw [zpow_sub₀ (exp_ne_zero _), zpow_one,
      show ((ν : ℤ) * ν') = ((ν * ν' : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, h1, pow_one,
      div_self (exp_ne_zero _)]

lemma exists_inv {ξ : ℂ} {k ν' : ℕ} (hk : 2 ≤ k) (hξ : IsPrimitiveRoot ξ k)
    (h : ξ ^ ν' = exp (2 * π * I / k)) : ∃ ν : ℕ, (k : ℤ) ∣ (ν : ℤ) * ν' - 1 :=
  by
  have hk0 : k ≠ 0 := by omega
  have : NeZero k := ⟨hk0⟩
  have he := Complex.isPrimitiveRoot_exp k hk0
  obtain ⟨ν, -, hν⟩ := he.eq_pow_of_pow_eq_one hξ.pow_eq_one
  have h1 : exp (2 * π * I / k) ^ (ν * ν') = exp (2 * π * I / k) ^ 1 := by
    rw [pow_mul, hν, h, pow_one]
  refine ⟨ν, (he.zpow_eq_one_iff_dvd _).1 ?_⟩
  rw [zpow_sub₀ (exp_ne_zero _), zpow_one,
    show ((ν : ℤ) * ν') = ((ν * ν' : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, h1, pow_one,
    div_self (exp_ne_zero _)]

/--
**The configuration at the center and the setting of Section 15, for every satellite component.**
-/
theorem exists_center_root (hS : Near.Schottky) (hB : BasinFact) (hP : ParabolicFact)
    (hJ : JordanFact) (hL : LeauFatou) (hU : CuspUniformization)
    (hU' : _root_.MLC.Cusp.Uniformization) (hGB : GaussBonnet) {κ εF : ℝ}
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hεF : 0 < εF) (hFκ : εF ≤ κ) :
    ∃ C C' : ℝ,
      1 ≤ C ∧
        C ≤ C' ∧
          ∀ (ψp ψ : ℂ → ℂ) (nm k : ℕ) (ξ : ℂ) (V : ℂ → ℂ),
            SatCore κ εF ψp ψ nm k ξ V →
              Comp κ ψp nm →
                Comp κ ψ (k * nm) →
                  ∀ P : ℂ → ℂ,
                    (∀ ν : ℕ,
                        ξ = exp (2 * π * I * (ν / k)) → RayFacts (ψ 0) k nm ν (V 0) P) →
                      ∃ (K : Config C) (s ν' : ℕ),
                        (K.c = ψ 0 ∧
                            K.k = k ∧
                              K.nm = nm ∧
                                K.ν' = ν' ∧
                                  (∀ i, K.v i = lab (ψ 0) nm (V 0) (i + s)) ∧
                                    K.ClosedBasins) ∧
                          ∀ ε : ℝ,
                            0 < ε →
                              2 * ε ≤ κ →
                                ∃ X : Component κ C' ε,
                                  X.D.k = k ∧
                                    X.D.nm = nm ∧
                                      X.D.c = ψ ∧
                                        X.D.ν' = ν' ∧
                                          X.D.ξ = ξ ∧
                                            (∀ i, X.ω i 0 = K.w i) ∧
                                              ∃ (ω₀ : ℂ → ℂ) (m : ℕ),
                                                (∀ μ : ℂ,
                                                    ‖μ‖ < 1 →
                                                      IsCycle (ψ μ) (nm * k) (ω₀ μ) μ) ∧
                                                  ∀ i μ,
                                                    X.ω i μ =
                                                      lab (ψ μ) (nm * k) (ω₀ μ) (i + m) :=
  by
  obtain ⟨C, hC, H⟩ := exists_config hS hB hP hJ hU hκ hεF hFκ
  obtain ⟨C', hCC', H'⟩ := RootCont.exists_component hL hU hU' hGB hC
  refine ⟨C, C', hC, hCC', fun ψp ψ nm k ξ V D hpar hcomp P hR => ?_⟩
  obtain ⟨ν, ν', h1, h2, h3⟩ := exists_ν D.two_le D.prim
  obtain ⟨K, s, a1, a2, a3, -, a5, -, -, a8, a9⟩ := H ψp ψ nm k ξ V D ν ν' P h3 (hR ν h1)
  refine ⟨K, s, ν', ⟨a1, a2, a3, a5, a8, a9⟩, fun ε hε hεκ => ?_⟩
  have hξ : ‖ξ‖ = 1 := D.prim.norm'_eq_one (by have := D.two_le; omega)
  have hξ1 : ξ ≠ 1 := D.prim.ne_one (by have := D.two_le; omega)
  have : NeZero (nm * k) := ⟨(Nat.mul_pos D.nm_pos (by have := D.two_le; omega)).ne'⟩
  obtain ⟨X, x1, x2, x3, x4, x5⟩ :=
    H' D.two_le D.prim (hpar.analytic (by rw [hξ]; linarith [hκ.1])) (dψp_ne hκ.1 D)
      (hpar.continues hκ.1 (by rw [hξ]; linarith [hκ.1]) hξ1) (by rwa [mul_comm]) hκ.1
      (by linarith [hκ.2]) D.chart.inj D.root h2 hε hεκ K a1 a2 a3 a5
  exact ⟨X, x1, x2, x3, x4, x5⟩

end MLC.SatAll

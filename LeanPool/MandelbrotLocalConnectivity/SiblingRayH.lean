/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RecordWire

/-!
# The choice of `q` in [Jas26b, Proposition 21.5]

`q = ⌊p^{θ/2}⌋`, and the component `H` of the record has denominator `k ≥ p^θ`. `qp_large`: for
`p` large, depending only on `θ`, `K`, `N`: `N ≤ q`, `K U(p) ≤ q`, `q² ≤ k`, where `U(p) = 1 +
log²(2p)`.
These are the conditions on `q` in `exists_sb_word` (`N = 2`) and `start_gam`. No hypothesis.

`coord_transfer`, the change of `κ`: two charts of the same component `T.main w`, on `D(0, 1+κ)`
and `D(0, 1+κ')`, give the same parameter at the coordinate `τ`, `|τ - q| < q^{1/4}`, for `q ≥
q₀(κ, κ')`. Both charts are
the inverse of the multiplier on the disk (an attracting cycle is unique, `attracting_cyc`), so
they agree on `D(0, 1 + min(κ, κ'))` by the identity theorem. No hypothesis; `w` is arbitrary.
-/

public section

open Set Filter Topology Metric

namespace MLC.SibRay
open MLC.SatFam MLC.SatRoot MLC.FinOrb
open MLC.Crossing (Up qp)

/-- `q² ≤ p^θ` -/
lemma qp_sq_le (θ : ℝ) (p : ℕ) : ((qp θ p : ℕ) : ℝ) ^ 2 ≤ (p : ℝ) ^ θ :=
  by
  have h0 : (0 : ℝ) ≤ (p : ℝ) ^ (θ / 2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc
    ((qp θ p : ℕ) : ℝ) ^ 2 ≤ ((p : ℝ) ^ (θ / 2)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le h0) 2
    _ = (p : ℝ) ^ θ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1;
      push_cast; ring

/-- `q² ≤ k` if `p^θ ≤ k` -/
lemma qp_sq_le_of {θ : ℝ} {p k : ℕ} (h : (p : ℝ) ^ θ ≤ k) : qp θ p ^ 2 ≤ k := by
  exact_mod_cast (qp_sq_le θ p).trans h

lemma tendsto_qp {θ : ℝ} (hθ : 0 < θ) : Tendsto (qp θ) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop)

/-- `K U(p) ≤ q` for large `p` -/
lemma eventually_Up_le {θ : ℝ} (hθ : 0 < θ) (K : ℝ) :
    ∀ᶠ p : ℕ in atTop, K * Up p ≤ qp θ p :=
  by
  have h1 : Tendsto (fun p : ℕ => (p : ℝ) ^ (θ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have h2 :=
    (Crossing.tendsto_Up hθ).eventually
      (ge_mem_nhds (show (0 : ℝ) < 1 / (2 * (|K| + 1)) by positivity))
  filter_upwards [h2, h1.eventually_ge_atTop 2] with p a b
  have hP : (0 : ℝ) < (p : ℝ) ^ (θ / 2) := by linarith
  rw [div_le_div_iff₀ hP (by positivity), one_mul] at a
  have hU : 0 ≤ Up p := by linarith [RecordWire.one_le_Up p]
  have h3 : K * Up p ≤ |K| * Up p := mul_le_mul_of_nonneg_right (le_abs_self K) hU
  have h4 : (p : ℝ) ^ (θ / 2) < qp θ p + 1 := Nat.lt_floor_add_one _
  nlinarith

/-- **the conditions on `q`**: `p₀` depends only on `θ`, `K`, `N` -/
theorem qp_large {θ : ℝ} (hθ : 0 < θ) (K : ℝ) (N : ℕ) :
    ∃ p₀ : ℕ,
      ∀ p : ℕ,
        p₀ ≤ p →
          N ≤ qp θ p ∧ K * Up p ≤ qp θ p ∧ ∀ k : ℕ, (p : ℝ) ^ θ ≤ k → qp θ p ^ 2 ≤ k :=
  by
  obtain ⟨p₀, h⟩ :=
    eventually_atTop.1 (((tendsto_qp hθ).eventually_ge_atTop N).and (eventually_Up_le hθ K))
  exact ⟨p₀, fun p hp => ⟨(h p hp).1, (h p hp).2, fun k hk => qp_sq_le_of hk⟩⟩

/-- two charts of the same component are equal on the disk -/
lemma chart_eqOn {T : TuningData} {κ κ' : ℝ} {w : List T.P} {ψ ψ' : ℂ → ℂ}
    (h : WordChart T κ w ψ) (h' : WordChart T κ' w ψ') : EqOn ψ ψ' (ball 0 1) :=
  by
  intro μ hμ
  have h1 : ψ μ ∈ ψ' '' ball 0 1 := by rw [h'.image, ← h.image]; exact ⟨μ, hμ, rfl⟩
  obtain ⟨μ', hμ', h2⟩ := h1
  obtain ⟨z, hz⟩ := h.comp.att μ (mem_ball_zero_iff.1 hμ)
  obtain ⟨z', hz'⟩ := h'.comp.att μ' (mem_ball_zero_iff.1 hμ')
  rw [h2] at hz'
  have h4 : μ = μ' :=
    (attracting_cyc hz hz' (mem_ball_zero_iff.1 hμ) (mem_ball_zero_iff.1 hμ')).2
  rw [← h2, h4]

/-- the charts agree on the common disk of definition -/
lemma chart_eqOn_big {T : TuningData} {κ κ' : ℝ} (hκ : 0 < κ) (hκ' : 0 < κ') {w : List T.P}
    {ψ ψ' : ℂ → ℂ} (h : WordChart T κ w ψ) (h' : WordChart T κ' w ψ') :
    EqOn ψ ψ' (ball 0 (1 + min κ κ')) :=
  by
  have hs : ball (0 : ℂ) (1 + min κ κ') ⊆ ball 0 (1 + κ) :=
    ball_subset_ball (by linarith [min_le_left κ κ'])
  have hs' : ball (0 : ℂ) (1 + min κ κ') ⊆ ball 0 (1 + κ') :=
    ball_subset_ball (by linarith [min_le_right κ κ'])
  have hm : 0 < min κ κ' := lt_min hκ hκ'
  refine
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (z₀ := 0)
      (fun μ hμ => h.comp.analytic (mem_ball_zero_iff.1 (hs hμ)))
      (fun μ hμ => h'.comp.analytic (mem_ball_zero_iff.1 (hs' hμ)))
      (convex_ball _ _).isPreconnected (mem_ball_self (by linarith)) ?_
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with μ hμ using chart_eqOn h h' hμ

/-- `|τ| ≥ q/2` -/
lemma half_le_norm {q : ℕ} (hq : 4 ≤ q) {τ : ℂ} (h : ‖τ - q‖ < (q : ℝ) ^ (1 / 4 : ℝ)) :
    (q : ℝ) / 2 ≤ ‖τ‖ :=
  by
  have hq' : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (q : ℝ) ^ (1 / 4 : ℝ) ≤ √q := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h2 : √(q : ℝ) ≤ q / 2 := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have h3 : (q : ℝ) ≤ ‖τ‖ + ‖τ - q‖ :=
    by
    have := norm_sub_le τ (τ - q)
    rwa [sub_sub_cancel, Complex.norm_natCast] at this
  linarith

/-- **The change of `κ`**: the coordinate does not depend on the chart; `q₀` depends only on `κ`,
`κ'`. -/
theorem coord_transfer {T : TuningData} {κ κ' : ℝ}
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ q₀ : ℕ, ∀ (w : List T.P), (∀ j ∈ w, T.satellite j) → ∀ ψ ψ' : ℂ → ℂ, WordChart T κ w ψ →
        WordChart T κ' w ψ' →
      ∀ q : ℕ, q₀ ≤ q → ∀ τ : ℂ, ‖τ - q‖ < (q : ℝ) ^ (1/4 : ℝ) → Crossing.coord ψ τ =
          Crossing.coord ψ' τ := by
  have hm : 0 < min κ κ' := lt_min hκ.1 hκ'.1
  have hL : 0 < Real.log (1 + min κ κ') := Real.log_pos (by linarith)
  obtain ⟨q₁, hq₁⟩ := exists_nat_gt (4 * Real.pi / Real.log (1 + min κ κ'))
  refine ⟨max 4 q₁, fun w _ ψ ψ' h h' q hq τ hτ => chart_eqOn_big hκ.1 hκ'.1 h h'
      (mem_ball_zero_iff.2 ?_)⟩
  have hq4 : 4 ≤ q := (le_max_left _ _).trans hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h1 : (q₁ : ℝ) ≤ q := by exact_mod_cast (le_max_right _ _).trans hq
  have h2 := half_le_norm hq4 hτ
  have h3 : ‖2 * (Real.pi : ℂ) * Complex.I / τ‖ < Real.log (1 + min κ κ') := by
    have h4 : ‖2 * (Real.pi : ℂ) * Complex.I / τ‖ = 2 * Real.pi / ‖τ‖ := by simp [abs_of_pos
        Real.pi_pos]
    rw [h4, div_lt_iff₀ (by linarith)]
    rw [div_lt_iff₀ hL] at hq₁
    nlinarith [mul_le_mul_of_nonneg_right h1 hL.le, mul_le_mul_of_nonneg_left h2 hL.le]
  calc ‖Complex.exp (2 * Real.pi * Complex.I / τ)‖ ≤ Real.exp ‖2 * (Real.pi : ℂ) * Complex.I / τ‖
      := Complex.norm_exp_le_exp_norm _
    _ < Real.exp (Real.log (1 + min κ κ')) := Real.exp_lt_exp.2 h3
    _ = 1 + min κ κ' := Real.exp_log (by linarith)

end MLC.SibRay

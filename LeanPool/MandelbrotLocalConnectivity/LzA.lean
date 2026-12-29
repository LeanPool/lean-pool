/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Normed.Group.Tannery
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.GCongr
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Positivity
meta import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Analytic.Uniqueness

/-! # Bounded pointwise limits of analytic functions on a ball of a Banach space

`F n → F₀` pointwise on a ball of a complex normed space `E`, `F n : E → ℂ` analytic and `‖F n‖ ≤
C`. Then `F₀` is analytic (`analytic_lim`).
* `cauchy_iter`, `cauchy_coef`: Cauchy estimates for the iterated derivatives, from the Schwarz
  lemma for the first derivative: `‖D^k f(y)‖ / k! ≤ C K^k`, `K = 4e/δ`, if `‖f‖ ≤ C` on the ball
  of radius `δ`;
* `taylor`: so the Taylor series of `f` at `y` has sum `f` on the ball of radius `1/K`, which does
  not depend on `f`;
* `mlim`: a bounded sequence of continuous multilinear maps to `ℂ` has a pointwise limit along an
  ultrafilter;
* `analytic_lim`: the limits of the Taylor coefficients of `F n` are the coefficients of `F₀`, by
  dominated convergence. -/

@[expose] public section

open Set Filter Topology Metric
open scoped Nat

noncomputable section
namespace MLC.Ly

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup G]
  [NormedSpace ℂ G] {y : E} {δ C : ℝ}

/-- Cauchy estimates with a fixed loss `ε` of radius for each derivative -/
lemma cauchy_iter {f : E → G} (hf : AnalyticOnNhd ℂ f (ball y δ)) (hC : ∀ z ∈ ball y δ, ‖f z‖ ≤ C)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∀ z, dist z y + k * ε < δ → ‖iteratedFDeriv ℂ k f z‖ ≤ C * (2 / ε) ^ k := by
  induction k with
  | zero => intro z hz; rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]; exact hC z (by simpa
      using hz)
  | succ k ih =>
    intro z hz
    push_cast at hz
    have h1 : ∀ w ∈ ball z ε, dist w y + k * ε < δ := fun w hw => by
      have := dist_triangle w z y; rw [mem_ball] at hw; linarith
    have h2 : ball z ε ⊆ ball y δ := fun w hw => by
      have h3 := h1 w hw
      have : 0 ≤ (k : ℝ) * ε := by positivity
      rw [mem_ball]; linarith
    have h4 := Complex.norm_fderiv_le_div_of_mapsTo_ball (R₂ := 2 * (C * (2 / ε) ^ k))
        (((hf.iteratedFDeriv_of_isOpen isOpen_ball k).mono h2).differentiableOn) (fun w hw => by
      rw [mem_closedBall, dist_eq_norm]
      have := norm_sub_le (iteratedFDeriv ℂ k f w) (iteratedFDeriv ℂ k f z)
      linarith [ih w (h1 w hw), ih z (h1 z (mem_ball_self hε))]) hε
    rw [norm_fderiv_iteratedFDeriv] at h4
    refine h4.trans (le_of_eq ?_)
    rw [pow_succ]; ring

/-- the constant of the Cauchy estimates on a ball of radius `δ` -/
def KC (δ : ℝ) : ℝ := 4 * Real.exp 1 / δ

lemma KC_pos (hδ : 0 < δ) : 0 < KC δ := by unfold KC; positivity

/-- **Cauchy estimates for the Taylor coefficients** -/
lemma cauchy_coef {f : E → G} (hδ : 0 < δ) (hf : AnalyticOnNhd ℂ f (ball y δ))
    (hC : ∀ z ∈ ball y δ, ‖f z‖ ≤ C) (k : ℕ) :
    ‖((k ! : ℂ)⁻¹) • iteratedFDeriv ℂ k f y‖ ≤ C * KC δ ^ k :=
  by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC y (mem_ball_self hδ))
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hC y (mem_ball_self hδ)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := cauchy_iter hf hC (ε := δ / (2 * k)) (by positivity) k y (by
    rw [dist_self, zero_add, show (k : ℝ) * (δ / (2 * k)) = δ / 2 by field_simp];
        linarith)
  have h2 := Real.pow_div_factorial_le_exp (k : ℝ) hk'.le k
  have h3 : (0 : ℝ) < k ! := by exact_mod_cast k.factorial_pos
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc
    (k ! : ℝ)⁻¹ * ‖iteratedFDeriv ℂ k f y‖ ≤ (k ! : ℝ)⁻¹ * (C * (2 / (δ / (2 * k))) ^ k) :=
      by gcongr
    _ = C * (4 / δ) ^ k * ((k : ℝ) ^ k / k !) := by
      rw [show (2 : ℝ) / (δ / (2 * k)) = 4 / δ * k by field_simp; ring, mul_pow]; ring
    _ ≤ C * (4 / δ) ^ k * Real.exp k := by gcongr
    _ = C * KC δ ^ k := by
      rw [KC, show 4 * Real.exp 1 / δ = 4 / δ * Real.exp 1 by ring, mul_pow, ←
        Real.exp_natCast_mul, mul_one];
      ring

variable [CompleteSpace G]

/-- **The Taylor series has the sum `f` on a ball that depends on `δ` only.** -/
lemma taylor {f : E → G} (hδ : 0 < δ) (hf : AnalyticOnNhd ℂ f (ball y δ))
    (hC : ∀ z ∈ ball y δ, ‖f z‖ ≤ C) {h : E} (hh : ‖h‖ < (KC δ)⁻¹) :
    HasSum (fun k : ℕ => ((k ! : ℂ)⁻¹ • iteratedFDeriv ℂ k f y) fun _ => h) (f (y + h)) :=
  by
  have hK := KC_pos hδ
  have hKδ : (KC δ)⁻¹ ≤ δ :=
    by
    rw [KC, inv_div, div_le_iff₀ (by positivity)]
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  let q : FormalMultilinearSeries ℂ E G := fun k => (k ! : ℂ)⁻¹ • iteratedFDeriv ℂ k f y
  obtain ⟨ρ, hρ⟩ : ∃ ρ : NNReal, (ρ : ℝ) = (KC δ)⁻¹ := ⟨⟨(KC δ)⁻¹, by positivity⟩, rfl⟩
  have hρ0 : 0 < ρ := by rw [← NNReal.coe_pos, hρ]; exact inv_pos.2 hK
  have hrad : (ρ : ENNReal) ≤ q.radius :=
    by
    refine q.le_radius_of_bound C fun k => ?_
    have h1 :=
      mul_le_mul_of_nonneg_right (cauchy_coef hδ hf hC k)
        (show (0 : ℝ) ≤ (KC δ)⁻¹ ^ k by positivity)
    rw [hρ]; rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ hK.ne', one_pow, mul_one] at h1
  have hpos : 0 < q.radius := lt_of_lt_of_le (ENNReal.coe_pos.2 hρ0) hrad
  have hS := q.hasFPowerSeriesOnBall hpos
  have hsub : ball (0 : E) (KC δ)⁻¹ ⊆ eball 0 q.radius := fun z hz =>
    by
    rw [mem_eball_zero_iff]
    refine lt_of_lt_of_le ?_ hrad
    rw [mem_ball_zero_iff] at hz
    rw [eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, hρ]; exact hz
  have hz0 : (0 : E) ∈ ball (0 : E) (KC δ)⁻¹ := mem_ball_self (by positivity)
  have hE : EqOn q.sum (fun h => f (y + h)) (ball 0 (KC δ)⁻¹) :=
    by
    refine
      AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hS.analyticOnNhd.mono hsub)
        (fun z hz => ?_) (convex_ball _ _).isPreconnected hz0 ?_
    · have h1 : y + z ∈ ball y δ :=
        by
        rw [mem_ball_zero_iff] at hz
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hz.trans_le hKδ
      exact
        AnalyticAt.comp (g := f) (f := fun h => y + h) (hf _ h1)
          (analyticAt_const.add analyticAt_id)
    · obtain ⟨p, r, hp⟩ := hf y (mem_ball_self hδ)
      filter_upwards [ball_mem_nhds (0 : E) (inv_pos.2 hK),
        eball_mem_nhds (0 : E) hp.r_pos] with z h1 h2
      have h3 := hS.hasSum (hsub h1)
      rw [zero_add] at h3
      refine h3.unique ?_
      have h4 := hp.hasSum_iteratedFDeriv h2
      simpa [q] using h4
  have h1 : h ∈ ball (0 : E) (KC δ)⁻¹ := mem_ball_zero_iff.2 hh
  have h2 := hS.hasSum (hsub h1)
  rw [zero_add, hE h1] at h2
  exact h2

omit [CompleteSpace G] [NormedAddCommGroup G] [NormedSpace ℂ G] in
/-- a bounded sequence of multilinear forms converges pointwise along an ultrafilter -/
lemma mlim (U : Ultrafilter ℕ) {k : ℕ} (a : ℕ → E [×k]→L[ℂ] ℂ) {B : ℝ}
    (hB : ∀ n, ‖a n‖ ≤ B) :
    ∃ b : E [×k]→L[ℂ] ℂ, ‖b‖ ≤ B ∧ ∀ v, Tendsto (fun n => a n v) U (𝓝 (b v)) :=
  by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hb : ∀ n v, ‖a n v‖ ≤ B * ∏ i, ‖v i‖ := fun n v =>
    ((a n).le_opNorm v).trans (by gcongr; exact hB n)
  have hex : ∀ v, ∃ z : ℂ, ‖z‖ ≤ B * ∏ i, ‖v i‖ ∧ Tendsto (fun n => a n v) U (𝓝 z) :=
    fun v =>
    by
    obtain ⟨z, h1, h2⟩ :=
      (isCompact_closedBall (0 : ℂ) (B * ∏ i, ‖v i‖)).ultrafilter_le_nhds
        (U.map fun n => a n v)
        (le_principal_iff.2
          (show ∀ᶠ n in (U : Filter ℕ), a n v ∈ closedBall (0 : ℂ) (B * ∏ i, ‖v i‖) from
            Eventually.of_forall fun n => mem_closedBall_zero_iff.2 (hb n v)))
    exact ⟨z, mem_closedBall_zero_iff.1 h1, h2⟩
  choose g g1 g2 using hex
  let b : MultilinearMap (RingHom.id ℂ) (fun _ : Fin k => E) ℂ :=
    { toFun := g
      map_update_add' := fun v i x x' =>
        tendsto_nhds_unique (g2 _)
          (((g2 _).add (g2 _)).congr fun n => ((a n).map_update_add v i x x').symm)
      map_update_smul' := fun v i c x =>
        tendsto_nhds_unique (g2 _)
          (((g2 _).const_smul c).congr fun n => ((a n).map_update_smul v i c x).symm) }
  exact ⟨b.mkContinuous B g1, b.mkContinuous_norm_le hB0 g1, g2⟩

/--
**Bounded pointwise limits of analytic functions on a ball of a Banach space are analytic.**
-/
theorem analytic_lim {x : E} {r : ℝ} {F : ℕ → E → ℂ} {F₀ : E → ℂ}
    (hF : ∀ n, AnalyticOnNhd ℂ (F n) (ball x r)) (hC : ∀ n, ∀ h ∈ ball x r, ‖F n h‖ ≤ C)
    (hl : ∀ h ∈ ball x r, Tendsto (fun n => F n h) atTop (𝓝 (F₀ h))) :
    AnalyticOnNhd ℂ F₀ (ball x r) := fun y hy =>
  by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 isOpen_ball y hy
  have hF' := fun n => (hF n).mono hsub
  have hC' := fun n z hz => hC n z (hsub hz)
  have hK := KC_pos hδ
  have hKδ : (KC δ)⁻¹ ≤ δ :=
    by
    rw [KC, inv_div, div_le_iff₀ (by positivity)]
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hU : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  choose p p1 p2 using fun k =>
    mlim (hyperfilter ℕ) (fun n => (k ! : ℂ)⁻¹ • iteratedFDeriv ℂ k (F n) y) fun n =>
      cauchy_coef hδ (hF' n) (hC' n) k
  obtain ⟨ρ, hρ⟩ : ∃ ρ : NNReal, (ρ : ℝ) = (KC δ)⁻¹ := ⟨⟨(KC δ)⁻¹, by positivity⟩, rfl⟩
  have hρ0 : 0 < ρ := by rw [← NNReal.coe_pos, hρ]; exact inv_pos.2 hK
  have hrad : (ρ : ENNReal) ≤ FormalMultilinearSeries.radius p :=
    by
    refine FormalMultilinearSeries.le_radius_of_bound p C fun k => ?_
    have h1 := mul_le_mul_of_nonneg_right (p1 k) (show (0 : ℝ) ≤ (KC δ)⁻¹ ^ k by positivity)
    rw [hρ]; rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ hK.ne', one_pow, mul_one] at h1
  refine ⟨p, _, hrad, ENNReal.coe_pos.2 hρ0, fun {h} hh => ?_⟩
  have hh : ‖h‖ < (KC δ)⁻¹ := by
    rw [mem_eball_zero_iff, eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
      hρ] at hh;
    exact hh
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC' 0 y (mem_ball_self hδ))
  have hlt : KC δ * ‖h‖ < 1 := by
    calc
      KC δ * ‖h‖ < KC δ * (KC δ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hK.ne'
  have hsum : Summable fun k : ℕ => C * (KC δ * ‖h‖) ^ k :=
    (summable_geometric_of_lt_one (by positivity) hlt).mul_left C
  have hle :
    ∀ (k : ℕ) (a : E [×k]→L[ℂ] ℂ),
      ‖a‖ ≤ C * KC δ ^ k → ‖a fun _ => h‖ ≤ C * (KC δ * ‖h‖) ^ k :=
    fun k a ha => by
    refine (a.le_opNorm _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← mul_assoc]; gcongr
  have h1 :=
    tendsto_tsum_of_dominated_convergence (𝓕 :=
      ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)) hsum (fun k => p2 k fun _ => h)
      (Eventually.of_forall fun n k => hle k _ (cauchy_coef hδ (hF' n) (hC' n) k))
  have h2 :
    ∀ n, ∑' k : ℕ, ((k ! : ℂ)⁻¹ • iteratedFDeriv ℂ k (F n) y) (fun _ => h) = F n (y + h) :=
    fun n => (taylor hδ (hF' n) (hC' n) hh).tsum_eq
  simp only [h2] at h1
  have h3 : y + h ∈ ball x r :=
    hsub (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hh.trans_le hKδ)
  rw [tendsto_nhds_unique ((hl _ h3).mono_left hU) h1]
  exact (Summable.of_norm_bounded hsum fun k => hle k _ (p1 k)).hasSum

end MLC.Ly

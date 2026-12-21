/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Branching.WindowEvents
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Horizon

import LeanPool.KPZDirectedLandscape.Identification.DZ.Glue.HorizonAgree
import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.TailStepHorizon

/-!
# The two-type stationary horizon in the window coordinates

* `horizonLaw_map_pair`: the pair `(R_i, R_j)`, `i < j`, of a stationary horizon is the two-type
  horizon `(B₁ - B₁(0), tilde(B)₂ - tilde(B)₂(0))`, `tilde(B)₂(x) = B₁(x) + sup_{y ≤ x} (B₂(y) -
B₁(y))`
  (DZ's "without loss of generality `i = 1`, `j = 2`");
* `ae_bddAbove_runSup`: the suprema in `tilde(B)₂` are almost surely finite.
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace KPZIdentification.DZ.Branching

open KPZDirectedLandscape.Brownian

/-- The two-type horizon of `(B₁, B₂)`. -/
@[expose] noncomputable def horizonPair (p : C(ℝ, ℝ) × C(ℝ, ℝ)) : C(ℝ, ℝ) × C(ℝ, ℝ) :=
  (horizon ![p.1, p.2] 0, horizon ![p.1, p.2] 1)

theorem measurable_vecPair : Measurable fun p : C(ℝ, ℝ) × C(ℝ, ℝ) => ![p.1, p.2] := by
  refine measurable_pi_iff.2 fun i => ?_
  fin_cases i
  · exact measurable_fst
  · exact measurable_snd

theorem measurable_horizonPair : Measurable horizonPair :=
  ((measurable_pi_apply 0).comp ((measurable_horizon 2).comp measurable_vecPair)).prodMk
    ((measurable_pi_apply 1).comp ((measurable_horizon 2).comp measurable_vecPair))

theorem horizonPair_fst (p : C(ℝ, ℝ) × C(ℝ, ℝ)) (x : ℝ) :
    (horizonPair p).1 x = p.1 x + -p.1 0 := by
  change p.1 x - p.1 0 = _
  ring

theorem horizonPair_snd (p : C(ℝ, ℝ) × C(ℝ, ℝ)) (x : ℝ) :
    (horizonPair p).2 x = p.1 x + (⨆ y : Iic x, (p.2 y - p.1 y)) +
      -(p.1 0 + ⨆ y : Iic (0 : ℝ), (p.2 y - p.1 y)) := by
  change p.1 x + (⨆ y : Iic x, (p.2 y - p.1 y)) -
    (p.1 0 + ⨆ y : Iic (0 : ℝ), (p.2 y - p.1 y)) = _
  ring

/-- **Pair projection of the stationary horizon.** -/
theorem horizonLaw_map_pair {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) {i j : Fin k}
    (hij : i < j) :
    (horizonLaw a).map (fun R => (R i, R j)) =
      ((brownianLaw 2 (a i) : Measure C(ℝ, ℝ)).prod (brownianLaw 2 (a j) : Measure C(ℝ, ℝ))).map
        horizonPair := by
  have hφ : StrictMono ![i, j] := by
    rw [Fin.strictMono_iff_lt_succ]
    intro l
    fin_cases l
    exact hij
  have hread : Measurable fun R : Fin 2 → C(ℝ, ℝ) => (R 0, R 1) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hsel : Measurable fun (R : Fin k → C(ℝ, ℝ)) l => R (![i, j] l) :=
    measurable_pi_iff.2 fun l => measurable_pi_apply _
  have h1 : (horizonLaw a).map (fun R => (R i, R j)) =
      (horizonLaw (a ∘ ![i, j])).map fun R => (R 0, R 1) := by
    rw [← horizonLaw_map_comp ha hφ, Measure.map_map hread hsel]
    rfl
  have hfam : brownianFamilyLaw (a ∘ ![i, j]) =
      ((brownianLaw 2 (a i) : Measure C(ℝ, ℝ)).prod (brownianLaw 2 (a j) : Measure C(ℝ, ℝ))).map
        fun p => ![p.1, p.2] := by
    unfold brownianFamilyLaw
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply measurable_vecPair (MeasurableSet.univ_pi hs)]
    have e : (fun p : C(ℝ, ℝ) × C(ℝ, ℝ) => ![p.1, p.2]) ⁻¹' univ.pi s = s 0 ×ˢ s 1 := by
      ext p
      simp [Fin.forall_fin_two]
    rw [e, Measure.prod_prod, Fin.prod_univ_two]
    rfl
  rw [h1, horizonLaw, Measure.map_map hread (measurable_horizon 2), hfam,
    Measure.map_map (hread.comp (measurable_horizon 2)) measurable_vecPair]
  rfl

/-- A Brownian path with drift `a` is eventually within any linear envelope. -/
private theorem ae_linear_growth (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ f ∂(brownianLaw 2 a : Measure C(ℝ, ℝ)), ∃ Λ : ℝ, ∀ x,
      |f x - f 0 - a * x| ≤ ε * |x| + Λ := by
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (4 * Real.exp (-(ε * ((n : ℝ) + 1)))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ε * ((n : ℝ) + 1)) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop hε
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul 4
    simpa using ENNReal.tendsto_ofReal h2
  refine le_antisymm (ge_of_tendsto' hlim fun n => (measure_mono fun f hf => ?_).trans
    (tailStep_brownian_tail a hε (by positivity : (0 : ℝ) < n + 1))) bot_le
  by_contra hcon
  exact hf ⟨n + 1, fun x => not_lt.1 fun hx => hcon ⟨x, hx⟩⟩

/-- The running suprema in the two-type horizon are almost surely finite. -/
theorem ae_bddAbove_runSup {a₁ a₂ : ℝ} (h : a₁ < a₂) :
    ∀ᵐ p ∂((brownianLaw 2 a₁ : Measure C(ℝ, ℝ)).prod (brownianLaw 2 a₂ : Measure C(ℝ, ℝ))),
      ∀ x : ℝ, BddAbove (range fun y : Iic x => p.2 y - p.1 y) := by
  have hε : 0 < (a₂ - a₁) / 2 := by linarith
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_linear_growth a₁ hε),
    Measure.quasiMeasurePreserving_snd.ae (ae_linear_growth a₂ hε)] with p h1 h2 x
  obtain ⟨Λ₁, h1⟩ := h1
  obtain ⟨Λ₂, h2⟩ := h2
  refine ⟨p.2 0 - p.1 0 + Λ₁ + Λ₂ + (a₂ - a₁) * (2 * |x|), ?_⟩
  rintro _ ⟨⟨y, hy⟩, rfl⟩
  have k1 := (abs_le.1 (h1 y)).1
  have k2 := (abs_le.1 (h2 y)).2
  have hy' : y + |y| ≤ 2 * |x| := by
    rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg h0]
      have := hy.trans (le_abs_self x)
      linarith
    · rw [abs_of_nonpos h0]
      have := abs_nonneg x
      linarith
  have := mul_le_mul_of_nonneg_left hy' (by linarith : 0 ≤ a₂ - a₁)
  dsimp only
  linarith

end KPZIdentification.DZ.Branching

end

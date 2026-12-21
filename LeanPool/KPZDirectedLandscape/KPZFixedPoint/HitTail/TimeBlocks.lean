/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitTail.StartingHeights
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitTail.HitPushforward
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitLimit.PackedWindows
import Mathlib.MeasureTheory.Integral.Prod

/-! Uniform summation of the exponentially weighted packed hit envelope. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- An exponential weight in the absolute values of all three hitting-point coordinates. -/
noncomputable def hitTailWeight (p : HitPoint) : ℝ :=
  Real.exp (|p.1| + |p.2.1| + |p.2.2|)

theorem hitTailWeight_measurable : Measurable hitTailWeight :=
  Real.continuous_exp.measurable.comp
    ((continuous_fst.abs.add (continuous_fst.comp continuous_snd).abs).add
      (continuous_snd.comp continuous_snd).abs).measurable

theorem hitTailWeight_one_le (p : HitPoint) : 1 ≤ hitTailWeight p :=
  Real.one_le_exp (by positivity)

/-- The packed hitting envelope depending on starting height, hitting time, and hitting height. -/
noncomputable def packedHitTailEnvelope (a b : ℝ) (p : HitPoint) : ℝ :=
  Real.exp (a * min p.1 0 + 2 * a * max p.1 0) *
    Real.exp (b / 2 * p.2.2 - b ^ 2 * p.2.1)

theorem packedHitTail_envelope_measurable (a b : ℝ) : Measurable (packedHitTailEnvelope a b) := by
  apply Measurable.mul
  · exact Real.continuous_exp.measurable.comp
      (((measurable_fst.min measurable_const).const_mul a).add
        ((measurable_fst.max measurable_const).const_mul (2 * a)))
  · exact Real.continuous_exp.measurable.comp
      ((((measurable_snd.comp measurable_snd).const_mul (b / 2))).sub
        ((measurable_fst.comp measurable_snd).const_mul (b ^ 2)))

private theorem packedHitTail_weight_block {a b B z S β : ℝ} (hb : 2 < b)
    (hB : 0 ≤ B) (hβ : β ≤ B) {N : ℕ} (hN : (N : ℝ) ≤ S) :
    hitTailWeight (z, S, β) * packedHitTailEnvelope a b (z, S, β) ≤
      Real.exp ((b / 2 + 1) * B - (b ^ 2 - 1) * N) * packedHitTailAnchor a z := by
  have hb2 : 0 ≤ b ^ 2 - 1 := by nlinarith only [hb, sq_nonneg (b - 2)]
  have hS : 0 ≤ S := (Nat.cast_nonneg N).trans hN
  have hh := packedHitTail_height_weight (show 1 ≤ b / 2 by linarith) hB hβ
  unfold hitTailWeight packedHitTailEnvelope packedHitTailAnchor
  dsimp only
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, abs_of_nonneg hS]
  exact Real.exp_le_exp.mpr (by linarith only [hh, mul_le_mul_of_nonneg_left hN hb2])

theorem packedHitTail_weighted_envelope {k : ℕ} (h : TASEP.PackedWedge k)
    {B a : ℝ} (hB : 0 ≤ B) (ha : 1 < a)
    (hbar : ∀ᶠ ε in positiveAtZero, ∀ d : Fin (TASEP.packedSites h ε).card,
      Real.sqrt ε.val *
        ((packedAnchor h ε - (TASEP.configOfSites (TASEP.packedSites h ε)).val d -
          2 * (d.val : ℤ) : ℤ) : ℝ) ≤ B) :
    ∃ b : ℝ, 2 < b ∧ ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ ε in positiveAtZero,
      (∫⁻ p, ENNReal.ofReal (hitTailWeight p * packedHitTailEnvelope a b p)
        ∂packedHitMeasure h ε) ≤ C := by
  obtain ⟨c, hc, htail⟩ := geometricWindow_max_tail
  let θ := 2 * a + 1
  let l := 2 * θ
  let D := l ^ 2 / (4 * c)
  let b := D + 3
  let q := b ^ 2 - 1 - D
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hl : 0 < l := by dsimp [l]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hb : 2 < b := by dsimp [b]; linarith
  have hq : 0 < q := by dsimp [q, b]; nlinarith only [hD, sq_nonneg D]
  let A := ENNReal.ofReal ((a - 1)⁻¹ + Real.exp (θ * (B + 1)) / θ)
  let J := ∑' N : ℕ, ENNReal.ofReal (Real.exp (-θ * N))
  let C₀ := A * (ENNReal.ofReal (2 * Real.exp θ) * J)
  let C₁ := ENNReal.ofReal (Real.exp ((b / 2 + 1) * B + 2 * D))
  refine ⟨b, hb, C₀ * C₁ * ∑' N : ℕ, ENNReal.ofReal (Real.exp (-q * N)), ?_, ?_⟩
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (packedHitTail_geometric_sum hθ)))
      ENNReal.ofReal_lt_top) (packedHitTail_geometric_sum hq)
  filter_upwards [hbar, packedHit_mesh_tendsto_zero.eventually_lt_const
    (show (0 : ℝ) < 1 by norm_num), packedHit_sqrt_mesh_tendsto_zero.eventually_lt_const
    (show (0 : ℝ) < 1 by norm_num), packedHit_sqrt_mesh_tendsto_zero.eventually_lt_const
    (div_pos hc hl)] with ε hbar hε hδ hsmall
  let Ω := Fin (TASEP.packedSites h ε).card → ℕ
  let ν := geometricSteps (TASEP.packedSites h ε).card
  let M (N : ℕ) := packedHitTailWindow (n := (TASEP.packedSites h ε).card) ε N
  let Q (N : ℕ) := ENNReal.ofReal (Real.exp ((b / 2 + 1) * B - (b ^ 2 - 1) * N))
  let F (N : ℕ) := {p : ℝ × Ω | p.1 ≤ B + 1 + M N p.2}.indicator
    (fun p => Q N * ENNReal.ofReal (packedHitTailAnchor a p.1))
  have hm (N : ℕ) : Measurable (M N) := measurable_of_countable _
  have hf (N : ℕ) : Measurable (F N) :=
    ((measurable_const (a := Q N)).mul
      ((packedHitTail_anchor_measurable a).comp measurable_fst).ennreal_ofReal).indicator
      (measurableSet_le measurable_fst (((hm N).comp measurable_snd).const_add _))
  apply packedHitTail_bound_hitPoint ν (packedFirstHit h ε) (measurable_packedFirstHit_output h ε)
    (hitTailWeight_measurable.mul (packedHitTail_envelope_measurable a b))
    (G := fun p => ∑' N, F N p)
  · rw [lintegral_tsum (fun N => (hf N).aemeasurable), ← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro N
    have hWin : (∫⁻ w, ENNReal.ofReal (Real.exp (θ * M N w)) ∂ν) ≤
        ENNReal.ofReal (2 * Real.exp θ) * ENNReal.ofReal (Real.exp (D * ((N : ℝ) + 2))) * J := by
      apply packedHitTail_exponential_shells ν (hm N) (packedHitTail_window_nonneg ε N) hθ
      intro t ht
      have ht' := packedHitTail_scaled_window_tail hc (fun e u hu => htail e u hu) ε hε.le
        (le_of_lt (by simpa only [mul_comm l] using (lt_div_iff₀ hl).mp hsmall))
        (TASEP.packedSites h ε).card N ht
      simpa only [l, D, div_mul_eq_mul_div] using ht'
    calc
      _ ≤ Q N * A * (∫⁻ w, ENNReal.ofReal (Real.exp (θ * M N w)) ∂ν) :=
        packedHitTail_anchor_prod ν (hm N) (packedHitTail_window_nonneg ε N) ha (B + 1)
      _ ≤ Q N * A *
          (ENNReal.ofReal (2 * Real.exp θ) * ENNReal.ofReal (Real.exp (D * ((N : ℝ) + 2))) * J) :=
        mul_le_mul_right hWin _
      _ = _ := by
        have hprod : Q N * ENNReal.ofReal (Real.exp (D * ((N : ℝ) + 2))) =
            C₁ * ENNReal.ofReal (Real.exp (-q * N)) := by
          dsimp only [Q, C₁]
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
            ← Real.exp_add, ← Real.exp_add]
          congr 2
          dsimp [q]
          ring
        dsimp only [C₀]
        calc
          _ = (A * (ENNReal.ofReal (2 * Real.exp θ) * J)) *
              (Q N * ENNReal.ofReal (Real.exp (D * ((N : ℝ) + 2)))) := by ac_rfl
          _ = _ := by rw [hprod]; ac_rfl
  · rintro z w ⟨S, β⟩ hh
    obtain ⟨d, hS, _, hbarr⟩ := packedHitTail_success h ε z w hh
    have hβ : β ≤ B := hbarr.le.trans (hbar d)
    have hS0 : 0 ≤ S := hS ▸ mul_nonneg ε.property.le (Nat.cast_nonneg d.val)
    let N := ⌊S⌋₊
    have hN := Nat.floor_le hS0
    have hN' := Nat.lt_floor_add_one S
    have hw := packedHitTail_block_anchor h ε hδ.le z w N hh hβ hN'
    refine le_trans ?_ (le_tsum _ N)
    rw [show F N (z, w) = _ from indicator_of_mem (show (z, w) ∈ _ from hw) _,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (packedHitTail_weight_block hb hB hβ hN)

end KPZDirectedLandscape.KPZFixedPoint

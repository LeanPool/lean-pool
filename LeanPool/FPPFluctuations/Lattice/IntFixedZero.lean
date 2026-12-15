/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntChain.Event
public import LeanPool.FPPFluctuations.Lattice.IntEpiProps
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import LeanPool.FPPFluctuations.Lattice.IntFixedZero.ChainBound
import LeanPool.FPPFluctuations.Lattice.IntZeroLocal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A deterministic zero displacement follows from the independent closed-cell chain estimate
in intrinsic.tex, lines 487–509. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem fixed_zero_of_one_pair (P : Measure intEpiSpace) (γ x y : ℝ)
    (hstat : ∀ d : ℝ, P.map (intTranslateEpi d) = P)
    (hxy : ∀ᵐ E ∂P, intEpiReach E x y (γ * (y - x))) :
    ∃ v : ℝ, ∀ᵐ E ∂P, ∀ u : ℝ, intEpiReach E u (u + v) (γ * v) := by
  let v := y - x
  have hrat (q : ℚ) : ∀ᵐ E ∂P, intEpiReach E (q : ℝ) ((q : ℝ) + v) (γ * v) := by
    let d := (q : ℝ) - x
    have hc : IsClosed {E : intEpiSpace |
        intEpiReach E (q : ℝ) ((q : ℝ) + v) (γ * v)} :=
      int_isClosed_epiIncidence.preimage
        (continuous_id.prodMk (continuous_const (y :=
          (↑(((q : ℝ), (q : ℝ) + v, γ * v) : ℝ × ℝ × ℝ) : OnePoint (ℝ × ℝ × ℝ)))))
    rw [← hstat d, ae_map_iff (int_continuous_translateEpi d).measurable.aemeasurable
      hc.measurableSet]
    filter_upwards [hxy] with E hE
    have hx : x + d = (q : ℝ) := by dsimp [d]; ring
    have hy : y + d = (q : ℝ) + v := by dsimp [d, v]; ring
    simpa only [hx, hy] using int_fixed_translate_reach E x y _ d hE
  refine ⟨v, ?_⟩
  filter_upwards [ae_all_iff.mpr hrat] with E hE
  intro u
  let f (t : ℝ) : intEpiSpace × OnePoint (ℝ × ℝ × ℝ) :=
    (E, ↑((t, t + v, γ * v) : ℝ × ℝ × ℝ))
  have hf : Continuous f := continuous_const.prodMk
    (OnePoint.continuous_coe.comp (continuous_id.prodMk
      ((continuous_id.add continuous_const).prodMk continuous_const)))
  exact (Rat.denseRange_cast (𝕜 := ℝ)).induction_on u
    (int_isClosed_epiIncidence.preimage hf) hE

private theorem eventually_fixed_chain_cost (A δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, A * Real.sqrt ((2 * n) * 2 : ℕ) ≤ δ * n / 3 := by
  have hlim : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_ge_atTop (6 * A / δ))] with n hn
  have hmul : 6 * A ≤ δ * Real.sqrt n := by
    simpa only [mul_comm δ] using (div_le_iff₀ hδ).mp hn
  have hcast : (((2 * n) * 2 : ℕ) : ℝ) = 4 * (n : ℝ) := by push_cast; ring
  have hfour : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hcast, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hfour]
  calc
    _ = (6 * A) * Real.sqrt n / 3 := by ring
    _ ≤ (δ * Real.sqrt n) * Real.sqrt n / 3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg _)) (by
        norm_num)
    _ = _ := by rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- A uniformly probable family of low-cost closed-cell chains forces an almost sure
zero at one common displacement, simultaneously at all starting points. The chain event
already requires its tilted cost witnesses to be nonnegative. -/
theorem int_fixed_zero_of_chains
    (L : ProbabilityMeasure intEpiSpace) (γ : ℝ)
    (_hsupport : ∀ᵐ E ∂(L : Measure intEpiSpace),
      ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z)
    (hstat : ∀ d : ℝ, (L : Measure intEpiSpace).map (intTranslateEpi d) = L)
    (hrev : (L : Measure intEpiSpace).map intReverseEpi = L)
    (hpos : ∀ U V : Set (ℝ × ℝ × ℝ), IsCompact U → IsCompact V →
      (L : Measure intEpiSpace) (intMiss U) * (L : Measure intEpiSpace) (intMiss V) ≤
        (L : Measure intEpiSpace) (intMiss (U ∪ V)))
    (hind : ∀ a b c d e f : ℝ, a ≤ b → b < c → c ≤ d → e ≤ f →
      let A := {E : intEpiSpace | intEpiHit E (Icc a b) (Icc e f) γ 0}
      let B := {E : intEpiSpace | intEpiHit E (Icc c d) (Icc e f) γ 0}
      (L : Measure intEpiSpace) (A ∩ B) = (L : Measure intEpiSpace) A * (L : Measure intEpiSpace) B)
    (hchain : ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → Even k →
      ENNReal.ofReal (1 / 2 : ℝ) ≤
        Measure.pi (fun _ : Fin k => (L : Measure intEpiSpace)) (intEpiChainEvent k γ A D)) :
    ∃ v : ℝ, ∀ᵐ E ∂(L : Measure intEpiSpace), ∀ x : ℝ, intEpiReach E x (x + v) (γ * v) := by
  by_cases hdet : ∃ x y : ℝ, ∀ᵐ E ∂(L : Measure intEpiSpace), intEpiReach E x y (γ * (y - x))
  · obtain ⟨x, y, hxy⟩ := hdet
    exact fixed_zero_of_one_pair L γ x y hstat hxy
  exfalso
  have hno := int_zero_layers_no_match L γ hstat hrev hpos hind hdet
  obtain ⟨A, D, _hA, hD, k₀, hk₀⟩ := hchain
  let M := ⌈D⌉₊
  let B := ⌈12 * D⌉₊
  have hM : 1 ≤ M := Nat.one_le_ceil_iff.mpr hD
  have hDM : D ≤ (M : ℝ) := Nat.le_ceil D
  have hB₀ : 0 < 12 * D := mul_pos (by norm_num) hD
  have hB₁ : 12 * D ≤ (B : ℝ) := Nat.le_ceil _
  have hB : 0 < (B : ℝ) := hB₀.trans_le hB₁
  have hBD : 6 * D ≤ (B : ℝ) := by linarith only [hD, hB₁]
  let C : ℝ := 2 ^ ((M + 3) * 4)
  have hc : 0 < C := by dsimp [C]; positivity
  have hc₁ : 1 ≤ C := one_le_pow₀ (by norm_num)
  let η := ENNReal.ofReal ((1 / 2 : ℝ) / C)
  have hη : 0 < η := ENNReal.ofReal_pos.mpr (div_pos (by norm_num) hc)
  have hη₁ : η ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (div_le_one_of_le₀ (by linarith only [hc₁]) hc.le)
  have hfactor : (2 : ℝ≥0∞) ^ ((M + 3) * 4) * η = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul]
    · change ENNReal.ofReal (C * ((1 / 2 : ℝ) / C)) = _
      congr 1
      field_simp
    · positivity
  obtain ⟨δ, hδ, hsmall⟩ := int_fixed_pairEvent_uniform
    (L : Measure intEpiSpace) γ hstat hno B hη
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  have hhalfpos : 0 < ENNReal.ofReal (1 / 2 : ℝ) := ENNReal.ofReal_pos.mpr (by norm_num)
  have hdecay := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hhalf).eventually_lt_const hhalfpos
  have hex : ∀ᶠ n : ℕ in atTop, 0 < n ∧ k₀ ≤ (2 * n) * 2 ∧
      A * Real.sqrt ((2 * n) * 2 : ℕ) ≤ δ * n / 3 ∧
      ENNReal.ofReal (1 / 2 : ℝ) ^ n < ENNReal.ofReal (1 / 2 : ℝ) := by
    filter_upwards [eventually_ge_atTop (max 1 k₀), eventually_fixed_chain_cost A δ hδ, hdecay]
      with n hn hcost hdec
    exact ⟨by omega, by omega, hcost, hdec⟩
  obtain ⟨n, hn, hnk, hcost, hdec⟩ := hex.exists
  have hu := int_fixed_measure_chain_le (L : Measure intEpiSpace) hn hM hDM hB hBD hδ
    hcost hη₁ hsmall
  rw [hfactor] at hu
  exact hdec.not_ge ((hk₀ _ hnk (even_two.mul_left (2 * n))).trans hu)

end FPPLattice

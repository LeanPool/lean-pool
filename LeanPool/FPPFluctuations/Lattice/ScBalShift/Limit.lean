/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScBalShift.Integration

/-! Removing the start cutoff and changing back to the scaled lag. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory Filter Set
open scoped ENNReal Topology

theorem sc_shift_integrated_of_cutoff (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (a b : ℝ) (ν : Measure ℝ) (hν : ν = volume.restrict (Ioc a b))
    (V D : ℕ → ℝ → Config 1 → ℝ) (U G : ℝ → Config 1 → ℝ)
    (hV : ∀ n, Measurable (Function.uncurry (V n))) (hD : ∀ n, Measurable (Function.uncurry (D n)))
    (hU : Measurable (Function.uncurry U)) (B : Config 1 → ℝ) (hB : Integrable B P)
    (K : ℝ)
    (hbV : ∀ᵐ l ∂ν, ∀ n, ∀ᵐ ω ∂P, ‖V n l ω‖ ≤ B ω)
    (hbU : ∀ᵐ l ∂ν, ∀ᵐ ω ∂P, ‖U l ω‖ ≤ B ω)
    (hbD : ∀ n l ω, ‖D n l ω‖ ≤ K)
    (hlim : ∀ᵐ l ∂ν, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, V n l ω = U l ω ∧ D n l ω = G l ω)
    (charge : ℕ → ℝ → Config 1 → ℝ≥0∞)
    (hch : ∀ n, Measurable (Function.uncurry (charge n))) (C : ℝ) (hC : 0 ≤ C)
    (hbudget : ∀ n, (∫⁻ l, ∫⁻ ω, charge n l ω ∂P) ≤ ENNReal.ofReal C)
    (β E : ℝ)
    (hcomp : ∀ n, ∀ᵐ l ∂ν,
      (∫ ω, U l ω ∂P) ≤ (∫ ω, V n l ω ∂P) +
        ((β * (∫ ω, D n l ω ∂P) + E) + ∫ ω, (charge n l ω).toReal ∂P)) :
    0 ≤ β * (∫ l, ∫ ω, G l ω ∂P ∂ν) + E * max (b - a) 0 + C := by
  let : IsFiniteMeasure ν :=
    ⟨by rw [hν, Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hU₀ := sc_shift_integrable_mean P ν U hU B hB hbU
  have hV₀ (n : ℕ) := sc_shift_integrable_mean P ν (V n) (hV n) B hB
    (hbV.mono fun _ hl => hl n)
  have hD₀ (n : ℕ) := sc_shift_integrable_mean P ν (D n) (hD n) (fun _ => K)
    (integrable_const _) (ae_of_all _ fun l => ae_of_all _ fun ω => hbD n l ω)
  have hVlim := sc_shift_tendsto_mean_integral P ν V U hV B hB hbV
    (hlim.mono fun _ hl => hl.mono fun _ hw => hw.mono fun _ hn => hn.1)
  have hDlim := sc_shift_tendsto_mean_integral P ν D G hD (fun _ => K)
    (integrable_const _) (ae_of_all _ fun l n => ae_of_all _ fun ω => hbD n l ω)
    (hlim.mono fun _ hl => hl.mono fun _ hw => hw.mono fun _ hn => hn.2)
  have hstep (n : ℕ) :
      (∫ l, ∫ ω, U l ω ∂P ∂ν) ≤ (∫ l, ∫ ω, V n l ω ∂P ∂ν) +
      (β * (∫ l, ∫ ω, D n l ω ∂P ∂ν) + E * max (b - a) 0 + C) := by
    obtain ⟨_, hInt, hle⟩ := sc_shift_charge_integral_le P (charge n) (hch n) C hC (hbudget n)
    have hInt' : Integrable (fun l => ∫ ω, (charge n l ω).toReal ∂P) ν :=
      hν.symm ▸ hInt.integrableOn
    have hc : (∫ l, ∫ ω, (charge n l ω).toReal ∂P ∂ν) ≤ C :=
      hν.symm ▸ (setIntegral_le_integral hInt (ae_of_all _ fun _ => integral_nonneg
        fun _ => ENNReal.toReal_nonneg)).trans hle
    have hD' := (hD₀ n).const_mul β
    have hE : Integrable (fun _ : ℝ => E) ν := integrable_const _
    have hh := integral_mono_ae hU₀ ((hV₀ n).add ((hD'.add hE).add hInt')) (hcomp n)
    change (∫ l, ∫ ω, U l ω ∂P ∂ν) ≤ ∫ l, ((∫ ω, V n l ω ∂P) +
      ((β * (∫ ω, D n l ω ∂P) + E) + ∫ ω, (charge n l ω).toReal ∂P)) ∂ν at hh
    have e₁ := integral_add (hV₀ n) ((hD'.add hE).add hInt')
    have e₂ := integral_add (hD'.add hE) hInt'
    have e₃ := integral_add hD' hE
    simp only [Pi.add_apply] at e₁ e₂
    rw [e₁, e₂, e₃, integral_const_mul, integral_const, smul_eq_mul] at hh
    have hv : ν.real univ = max (b - a) 0 := by
      rw [hν]
      unfold Measure.real
      rw [Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofReal']
    rw [hv, mul_comm (max (b - a) 0) E] at hh
    linarith only [hh, hc]
  have h := ge_of_tendsto (hVlim.add (((hDlim.const_mul β).add tendsto_const_nhds).add
    tendsto_const_nhds)) (Eventually.of_forall hstep)
  linarith only [h]

theorem sc_shift_rescale_bound (P : Measure (Config 1)) (W : ℝ → Config 1 → ℝ)
    {ξ Q w L D C : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hw : 0 < w) (hL : 1 ≤ L)
    (hD : 0 ≤ D) (hC : 0 ≤ C)
    : let s := 2 * ξ * Q
    let A := L + 1
    let J := ∫ l in Ioc ((-A) * s) (A * s), ∫ ω, W (l / s) ω ∂P
    (∀ β ∈ ({Q / w, -(Q / w)} : Set ℝ),
      0 ≤ β * J + (2 * D * Q / w ^ 2) * max (A * s - (-A) * s) 0 + C) →
    |∫ r in (-A)..A, ∫ ω, W r ω ∂P| ≤
      (4 * D * A + C / 2 + 1) * (1 / w + w / (ξ * Q ^ 2)) := by
  intro s A J h
  have hs : 0 < s := by dsimp only [s]; positivity
  have hA : 0 < A := by dsimp only [A]; linarith only [hL]
  have hA' : -A ≤ A := by linarith only [hA]
  have hI : (-A) * s ≤ A * s := mul_le_mul_of_nonneg_right hA' hs.le
  let K := ∫ r in (-A)..A, ∫ ω, W r ω ∂P
  have he : J = s * K := by
    dsimp only [J, K]
    rw [← intervalIntegral.integral_of_le hI, ← intervalIntegral.smul_integral_comp_mul_right]
    simp only [smul_eq_mul, mul_div_cancel_right₀ _ hs.ne']
  have hp := h (Q / w) (mem_insert _ _)
  have hm := h (-(Q / w)) (mem_insert_of_mem _ (mem_singleton _))
  have hlen : max (A * s - (-A) * s) 0 = 2 * A * s := by
    rw [max_eq_left (sub_nonneg.mpr hI)]
    ring
  rw [he, hlen] at hp hm
  have hpos : 0 < (Q / w) * s := mul_pos (div_pos hQ hw) hs
  have hb : |K| ≤ 4 * D * A / w + (C / 2) * (w / (ξ * Q ^ 2)) := by
    apply abs_le.mpr
    have hh : (Q / w * s) * (4 * D * A / w + C / 2 * (w / (ξ * Q ^ 2))) =
        (2 * D * Q / w ^ 2) * (2 * A * s) + C := by
      dsimp only [s]
      field_simp [hw.ne', hξ.ne', hQ.ne']
      ring
    constructor
    · apply (mul_le_mul_iff_right₀ hpos).mp
      rw [mul_neg, hh]
      linarith only [hp, mul_assoc (Q / w) s K]
    · apply (mul_le_mul_iff_right₀ hpos).mp
      rw [hh]
      linarith only [hm, mul_assoc (Q / w) s K]
  refine hb.trans ?_
  let M := 4 * D * A + C / 2 + 1
  change _ ≤ M * (1 / w + w / (ξ * Q ^ 2))
  calc
    _ = (4 * D * A) * (1 / w) + C / 2 * (w / (ξ * Q ^ 2)) := by
      rw [div_eq_mul_one_div (4 * D * A)]
    _ ≤ M * (1 / w) + M * (w / (ξ * Q ^ 2)) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith only [hC]) (by positivity)
      · exact mul_le_mul_of_nonneg_right (by
          dsimp only [M]
          linarith only [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hD) hA.le])
          (by positivity)
    _ = _ := (mul_add _ _ _).symm

end FPPLattice

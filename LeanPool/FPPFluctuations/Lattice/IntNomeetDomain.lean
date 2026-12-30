/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntNomeetFrame
public import LeanPool.FPPFluctuations.Lattice.IntNomeetDomain.Minima
import LeanPool.FPPFluctuations.Lattice.IntNomeetDomain.Averaging
import LeanPool.FPPFluctuations.Lattice.IntNomeetDomain.Geometry
import LeanPool.FPPFluctuations.Lattice.IntNomeetDomain.Localization
import LeanPool.FPPFluctuations.Lattice.IntNomeetDomain.Moments
import LeanPool.FPPFluctuations.Lattice.ThmD

/-! Domain comparison for the physical minima in intrinsic.tex, lines 313–317. -/

public section

open MeasureTheory ProbabilityTheory Set Filter CurvatureVariance CurvatureVariance.Infra.FPP
open scoped ENNReal NNReal Topology

namespace FPPLattice

theorem int_nomeet_domain_comparison_of_atom_lt_half_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_strictConvex : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_assumptionW : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F), AssumptionW 1 F)
    (h_isC1HolderOnCircle_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2), IsC1HolderOnCircle μ (1 / 2 - ε))
    (h_int_nomeet_ordered_offers_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ κ : ℝ, 0 < κ ∧ ∀ η : ℝ, 0 < η →
        ∀ (h M : ℝ), 0 < h → 10 ≤ M →
        ∀ᶠ n : ℕ+ in atTop, ∀ (t γ ξ : ℝ), |t| ≤ 1 → |γ| ≤ 1 →
        ∀ (Y : Set ℝ) (a b d e : ℝ), a ≤ b → b < d → d ≤ e →
          let N := intNomeetLength n h
          let p := intNomeetTilt μ n t γ
          let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) Y
          2 ≤ N ∧ |p| ≤ μ.val (pt2 0 1) - 4 * κ ∧
          |p - deriv (slopeCost μ) t| ≤ η ∧
          (∀ i j : ℤ, |(K.F i + p * i) - (K.F j + p * j)| ≤ η * |(i : ℝ) - j|) ∧
          PowOrderedOffers μ κ K.I₁ K.I₂ K.G₁ K.G₂ K.F)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (C ξ : ℝ) (hC : 0 < C) (hξ : 0 < ξ) (hξ' : ξ ≤ 1 / 6)
    (hupper : ∀ n : ℕ+, ∀ t : ℝ, |t| ≤ 1 →
      scaleR μ (n : ℕ) t ≤ C * ((n : ℕ) : ℝ) ^ (1 / 2 - ξ))
    (h M a b d e u v : ℝ) (hh : 0 < h) (hM : 10 ≤ M)
    (hab : a ≤ b) (hbd : b < d) (hde : d ≤ e) (huv : u ≤ v)
    (m k : ℕ) :
    ∀ᶠ n : ℕ+ in atTop, ∀ (t γ δ : ℝ), |t| ≤ 1 → |γ| ≤ 1 → 0 < δ → δ ≤ 1 →
      let q := scaleR μ (n : ℕ) t
      let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) (Icc u v)
      let K' := intNomeetCompetition μ n t γ h ξ M m (Icc a b) (Icc d e) (Icc u v)
      ∀ c ∈ intNomeetLagWindow q δ,
        |intNomeetMean P K' c - intNomeetMean P K c| ≤ (((n : ℕ) : ℝ) ^ k)⁻¹ := by
  obtain ⟨κ, hκ, htlt⟩ := h_int_nomeet_ordered_offers_of_atom_lt_half F hexp hatom P hP μ hμ
  have hc1 : IsC1HolderOnCircle μ (1 / 4) := by
    rw [← show (1 / 2 - 1 / 4 : ℝ) = 1 / 4 by norm_num]
    exact h_isC1HolderOnCircle_of_atom_lt_half F hexp hatom P hP μ hμ (1 / 4)
      (by norm_num) (by norm_num)
  have hW := h_assumptionW F hexp hatom
  have hS := h_strictConvex F hexp hatom P hP μ hμ
  have hM₀ : 0 ≤ M := by linarith
  let p : ℝ := 2 * ((k : ℝ) + 2)
  have heq := int_nomeet_domain_eventually_eq F hW P hP μ hμ hS hc1 hC hξ hξ' hκ hupper
    h M a b d e u v p hh hM hab hde huv m
  obtain ⟨A, hA, htail⟩ := int_nomeet_domain_eventually_moment_tail F hW P hP μ hμ
    hC hξ hκ hupper h M a b d e u v hh hM₀ hab huv m
  obtain ⟨B, hB, hmean⟩ := int_nomeet_expectation_of_rare_difference P
  filter_upwards [htlt 1 one_pos h M hh hM, heq, htail,
    int_nomeet_domain_cast_tendsto.eventually_ge_atTop (B * A * Real.sqrt 3)]
    with n hn heq' htail' hnlarge t γ δ ht hγ _hδ hδ q K K' c hc
  obtain ⟨hN, htilt, _⟩ := hn t γ ξ ht hγ (Icc u v) a b d e hab hbd hde
  have hb : |intNomeetTilt μ n t γ| < μ.val (pt2 0 1) := by linarith only [htilt, hκ]
  obtain ⟨E, hE, hprob, hpoint⟩ := heq' t γ ht hγ htilt
  obtain ⟨_, hi, hi', _⟩ := int_nomeet_minima_integrable (Adm := Adm) h_assumptionW F hexp hatom P
    hP μ hμ n t γ h ξ M
    m (Icc a b) (Icc d e) (Icc u v) hN hM₀ hb c
  let s : ℝ := (n : ℕ)
  have hs : 1 ≤ s := by change (1 : ℝ) ≤ (n : ℕ); exact_mod_cast n.pos
  have hs' := zero_lt_one.trans_le hs
  have hcmp := hmean (measurable_int_nomeet_mean_integrand K' c)
    (measurable_int_nomeet_mean_integrand K c) hi' hi hE
    (fun ω hω => congrArg EReal.toReal (hpoint ω hω δ hδ c hc))
    (show 0 < A * s by positivity) (show 0 ≤ 3 * s ^ (-p) by positivity)
    hprob (htail' t γ ht htilt δ hδ c hc)
  refine hcmp.trans ?_
  have hroot : Real.sqrt (3 * s ^ (-p)) = Real.sqrt 3 * (s ^ k * s ^ 2)⁻¹ := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_eq_rpow (s ^ (-p)),
      ← Real.rpow_mul hs'.le, show -p * (1 / 2 : ℝ) = -((k : ℝ) + 2) by dsimp [p]; ring,
      Real.rpow_neg hs'.le, Real.rpow_add hs', Real.rpow_natCast, Real.rpow_two]
  rw [hroot]
  have hsk : 0 < s ^ k := by positivity
  have hlarge : B * A * Real.sqrt 3 ≤ s := hnlarge
  calc
    B * (A * s) * (Real.sqrt 3 * (s ^ k * s ^ 2)⁻¹) =
        (B * A * Real.sqrt 3) / s * (s ^ k)⁻¹ := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (inv_nonneg.mpr hsk.le) ((div_le_one hs').mpr hlarge)

end FPPLattice

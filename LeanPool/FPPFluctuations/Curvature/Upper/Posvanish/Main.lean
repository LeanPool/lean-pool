/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Upper.Record.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Upper.Posvanish.Asymm
import LeanPool.FPPFluctuations.Curvature.Upper.Posvanish.Symm
import LeanPool.FPPFluctuations.Curvature.Upper.Shape.Estimates
import LeanPool.FPPFluctuations.Lattice.ScWidth.Bounds
import LeanPool.FPPFluctuations.Lattice.ScUpper.Probability
import LeanPool.FPPFluctuations.Lattice.Symm
import Mathlib.Topology.MetricSpace.Sequences

/-! The subsequence argument for positive deviations (pl:1197–1208). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

private theorem upper_posvanish_select_chart (μ : PtNorm 1)
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b)))
    (t u : ℕ → ℝ) (hu : ∀ j, 0 < u j) :
    ∃ (σ : ℤ) (f : ℕ → ℕ), Tendsto f atTop atTop ∧
      ((σ = 0 ∧ ∀ j, |symmSecant μ (t (f j)) (u (f j))| ≤ 7 / 8 * μ.val (pt2 0 1)) ∨
        (∀ j, 7 / 8 * μ.val (pt2 0 1) < |symmSecant μ (t (f j)) (u (f j))| ∧
          (σ : ℝ) = SignType.sign (t (f j)))) := by
  by_cases h : ∃ᶠ j in atTop, |symmSecant μ (t j) (u j)| ≤ 7 / 8 * μ.val (pt2 0 1)
  · obtain ⟨f, hf, hp⟩ := exists_seq_forall_of_frequently h
    exact ⟨0, f, hf, Or.inl ⟨rfl, hp⟩⟩
  · have hh : ∀ᶠ j in atTop, 7 / 8 * μ.val (pt2 0 1) < |symmSecant μ (t j) (u j)| :=
      (not_frequently.mp h).mono fun _ hj => lt_of_not_ge hj
    have ht : ∀ᶠ j in atTop, t j < 0 ∨ 0 < t j := by
      filter_upwards [hh] with j hj
      have hne : t j ≠ 0 := by
        intro hz
        have hsz := (symmSecant_mul_nonneg μ hrefl (t j) (u j) (hu j)).2 hz
        rw [hsz, abs_zero] at hj
        exact hj.not_ge (by positivity)
      exact hne.lt_or_gt
    have hf : (∃ᶠ j in atTop, t j < 0) ∨ (∃ᶠ j in atTop, 0 < t j) :=
      frequently_or_distrib.mp ht.frequently
    rcases hf with hl | hr
    · obtain ⟨f, hf, hprop⟩ := exists_seq_forall_of_frequently (hh.and_frequently hl)
      refine ⟨-1, f, hf, Or.inr fun j => ⟨(hprop j).1, ?_⟩⟩
      rw [sign_neg (hprop j).2, SignType.coe_neg_one, Int.cast_neg, Int.cast_one]
    · obtain ⟨f, hf, hprop⟩ := exists_seq_forall_of_frequently (hh.and_frequently hr)
      refine ⟨1, f, hf, Or.inr fun j => ⟨(hprop j).1, ?_⟩⟩
      rw [sign_pos (hprop j).2, SignType.coe_one, Int.cast_one]

/-- The probability of a positive deviation on the scale of a bounded-record failure
tends to zero (u:posvanish, pl:1199–1201). -/
theorem upper_posPart_tendsto_zero (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (X₀ : ℝ) (n : ℕ → ℕ) (A x : ℕ → ℝ) (y : ℕ → ℤ)
    (hA : Tendsto A atTop atTop) (hn : ∀ j, 1 ≤ n j) (hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
    (hy : ∀ j, |(y j : ℝ)| ≤ n j) (hreg : ∀ j, UpperRecordTail P μ ρ (n j) (A j))
    (hfail : ∀ j, ENNReal.ofReal (Real.exp (-x j)) <
      P {ω | envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / 4 <
        |(passageTime ω 0 (vtx (n j) (y j)) : ℝ) - n j * slopeCost μ ((y j : ℝ) / n j)|}) :
    ∀ η : ℝ, 0 < η → Tendsto (fun j => P {ω | η * envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)
    <
        (passageTime ω 0 (vtx (n j) (y j)) : ℝ) - n j * slopeCost μ ((y j : ℝ) / n j)})
      atTop (𝓝 0) := by
  intro η hη
  refine sc_upper_tendsto_zero fun ε hε => ?_
  by_contra hb
  obtain ⟨f, hf, hbad⟩ := exists_seq_forall_of_frequently
    ((hA.eventually_ge_atTop (1 : ℝ)).and_frequently
      ((Filter.not_eventually.mp hb).mono fun _ hj => lt_of_not_ge hj))
  let t (j : ℕ) := (y (f j) : ℝ) / n (f j)
  let Z (j : ℕ) := A (f j) * x (f j)
  let Q (j : ℕ) := envelopeB μ ρ (Z j) (n (f j)) (t j)
  let w (j : ℕ) := upperWidth μ ρ (Z j) (n (f j)) (t j)
  let m := μ.val (pt2 0 1)
  have hnR (j : ℕ) : 0 < (n (f j) : ℝ) := by exact_mod_cast zero_lt_one.trans_le (hn (f j))
  obtain ⟨c, hc, hsc⟩ := scWidth_bounds μ hρ hρ'.le
  have hsc' (j : ℕ) : 0 < w j ∧ Q j / w j ∈ Icc 0 m := by
    have ht : |t j| ≤ 1 := by
      dsimp only [t]
      rw [abs_div, abs_of_pos (hnR j)]
      exact (div_le_one₀ (hnR j)).mpr (hy (f j))
    have hZ := one_le_mul_of_one_le_of_one_le (hbad j).1 (hx (f j)).1
    obtain ⟨hQ, hw, _, hd⟩ := hsc (n (f j)) (Z j) (t j) (hn (f j)) hZ (ht.trans (by norm_num))
    have hQp : 0 < Q j := (mul_pos (mul_pos hc (pow_pos (zero_lt_one.trans_le hZ) _))
      (Real.rpow_pos_of_pos (hnR j) _)).trans_le hQ
    have hwp := (mul_pos hc hQp).trans_le hw
    exact ⟨hwp, (div_nonneg hQp.le hwp.le), (le_add_of_nonneg_left (abs_nonneg _)).trans hd⟩
  obtain ⟨d, hd, g, hg, hdlim⟩ := isCompact_Icc.isSeqCompact (fun j => (hsc' j).2)
  have hgTop := hg.tendsto_atTop
  have hpass {k : ℕ → ℕ}
      (htend : Tendsto (fun j => P {ω |
        η * Q (k j) < (passageTime ω 0 (vtx (n (f (k j))) (y (f (k j)))) : ℝ) -
          n (f (k j)) * slopeCost μ (t (k j))}) atTop (𝓝 0)) : False := by
    obtain ⟨j, hj⟩ := (htend.eventually_lt_const (ENNReal.ofReal_pos.mpr hε)).exists
    exact (hbad (k j)).2.not_gt hj
  rcases hd.1.eq_or_lt with h0 | hdpos
  · subst d
    obtain ⟨σ, k, hk, hσ⟩ := upper_posvanish_select_chart μ (timeConstant_refl F P hP μ hμ)
      (t ∘ g) (fun j => w (g j) / n (f (g j)))
      (fun j => div_pos (hsc' (g j)).1 (hnR (g j)))
    let l := f ∘ g ∘ k
    have hl := hf.comp (hgTop.comp hk)
    exact hpass (k := g ∘ k) (upper_posvanish_symm F hF P hP μ hμ ρ hρ hρ'
      X₀ (n ∘ l) (A ∘ l) (x ∘ l) (y ∘ l) σ (hA.comp hl) (fun j => hn (l j))
      (fun j => hx (l j)) (fun j => hy (l j)) (fun j => hreg (l j)) (fun j => hfail (l j))
      (hdlim.comp hk) hσ η hη)
  · let l := f ∘ g
    exact hpass (k := g) (upper_posvanish_asymm F hF P hP μ hμ ρ hρ hρ'
      X₀ (n ∘ l) (A ∘ l) (x ∘ l) (y ∘ l) d (hA.comp (hf.comp hgTop))
      (fun j => hn (l j)) (fun j => hx (l j)) (fun j => hy (l j)) (fun j => hreg (l j))
      (fun j => hfail (l j)) hdlim hdpos hd.2 η hη)

end FPPCurvature

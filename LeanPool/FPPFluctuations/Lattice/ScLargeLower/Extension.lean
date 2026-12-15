/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.ScLargeLower.Cells
public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
public import LeanPool.FPPFluctuations.Lattice.Convex.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.ScExtend
public import LeanPool.FPPFluctuations.Lattice.ScPair.Defs
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import Mathlib.Tactic.Linarith

/-! The two SC-EXTEND estimates in the same grid coordinates. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory Set
open scoped NNReal ENNReal

/-- A cheap pair with its displacement-dependent threshold in units of the fluctuation scale. -/
@[expose] def scLargeLowerBadPair (μ : PtNorm 1) (t b Q : ℝ)
    (S T : Set (Vertex 1)) (D : Vertex 1 → Vertex 1 → ℝ) : Set (Config 1) :=
  {ω | ∃ u ∈ S, ∃ v ∈ T,
    ((passageTime ω u v : ℝ) - scLinear μ t b (v - u)) / Q < D u v}

/-- Extension bound with common constants for both choices of tilt. -/
theorem scLargeLower_extension (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) :
    ∃ C θ₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ ∀ θ a₀ : ℝ, 0 < θ → θ ≤ θ₀ → 0 < a₀ → a₀ ≤ 1 →
      ∃ (n₁ : ℕ) (ε₁ : ℝ), 2 ≤ n₁ ∧ 0 < ε₁ ∧ ∀ (n : ℕ) (A x t a : ℝ),
        n₁ ≤ n → a₀ ≤ a → a ≤ 1 → 1 ≤ A → 1 ≤ x → |t| ≤ 2 →
        ScRecordTail P μ ρ n A →
        let Q := envelopeB μ ρ (A * x) n t
        let w := scWidth μ n t Q
        w ≤ ε₁ * n → ∀ (cap : Bool) (b : ℝ),
        (if cap then b = symmSecant μ t (w / n)
          else ∀ s : ℝ, slopeCost μ t + b * (s - t) ≤ slopeCost μ s) →
        ∀ {B : ℤ} (i j : ScLargeLowerCell B),
          let r := (scLargeLowerCellCenter (θ * a₀) j).1 - (scLargeLowerCellCenter (θ * a₀) i).1
            + 2 * a
          let y := (scLargeLowerCellCenter (θ * a₀) j).2 - (scLargeLowerCellCenter (θ * a₀) i).2
          a / 2 ≤ r → |t + w / n * (y / r)| ≤ 5 / 2 → ∀ v : ℝ, 1 ≤ v →
          P (scLargeLowerBadPair μ t b Q
            (scLargeLowerCell n t w (θ * a₀) i) (scLargeLowerCell n t w (θ * a₀) j)
            (fun _ _ =>
              (if cap then r * reducedSlopeCost μ t (w / n) (y / r) else 0) -
                C * θ * a - C * max (v / x) ((v / x) ^ 2) * (a ^ ρ + scPairWeight ρ r y) -
                C / Q)) ≤ ENNReal.ofReal (C * Real.exp (-v)) := by
  obtain ⟨C₁, θ₁, hC₁, hθ₁, hsec⟩ :=
    sc_extend_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ' (1 / 2) (by norm_num)
  obtain ⟨C₂, θ₂, hC₂, hθ₂, hsup⟩ :=
    sc_extend_subgradient_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ' (1 / 2) (by norm_num)
  refine ⟨max C₁ C₂, min θ₁ θ₂, hC₁.trans_le (le_max_left _ _), lt_min hθ₁ hθ₂, ?_⟩
  intro θ a₀ hθ hθ' ha₀ ha₀'
  obtain ⟨n₁, ε₁, hn₁, hε₁, hs⟩ := hsec θ a₀ hθ (hθ'.trans (min_le_left _ _)) ha₀ ha₀'
  obtain ⟨n₂, ε₂, hn₂, hε₂, hp⟩ := hsup θ a₀ hθ (hθ'.trans (min_le_right _ _)) ha₀ ha₀'
  refine ⟨max n₁ n₂, min ε₁ ε₂, hn₁.trans (le_max_left _ _), lt_min hε₁ hε₂, ?_⟩
  intro n A x t a hn ha ha' hA hx ht hreg Q w hw cap b hb B i j r y hr hτ v hv
  have ha_pos := ha₀.trans_le ha
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨c, _, hc, _, henv⟩ := envelopeB_bounds μ hρ hρ'.le
  have hQ : 0 ≤ Q := (show 0 ≤ c * (A * x) ^ 2 * (n : ℝ) ^ ρ by positivity).trans
    (henv t (ht.trans (by norm_num)) (A * x) n (one_le_mul_of_one_le_of_one_le hA hx) hn').1
  have hwidth : θ * a₀ ≤ θ * a := mul_le_mul_of_nonneg_left ha hθ.le
  let C := max C₁ C₂
  let E := max (v / x) ((v / x) ^ 2) * (a ^ ρ + scPairWeight ρ r y)
  have hr₀ : 0 ≤ r := (half_pos ha_pos).le.trans hr
  have hE : 0 ≤ E := by
    apply mul_nonneg ((sq_nonneg _).trans (le_max_right _ _))
    exact add_nonneg (Real.rpow_nonneg ha_pos.le _) (by
      unfold scPairWeight scTimeFactor
      split <;> exact add_nonneg (Real.rpow_nonneg hr₀ _) (mul_nonneg
        (zero_le_one.trans (le_max_left _ _)) (Real.sqrt_nonneg _)))
  have hthreshold (D : ℝ) (hD : D ≤ C) (base : ℝ) :
      base - C * θ * a - C * max (v / x) ((v / x) ^ 2) * (a ^ ρ + scPairWeight ρ r y) - C / Q ≤
      base - D * θ * a - D * max (v / x) ((v / x) ^ 2) * (a ^ ρ + scPairWeight ρ r y) - D / Q := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hθ.le) ha_pos.le
    have h₂ : D * max (v / x) ((v / x) ^ 2) * (a ^ ρ + scPairWeight ρ r y) ≤
        C * max (v / x) ((v / x) ^ 2) * (a ^ ρ + scPairWeight ρ r y) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hD hE
    have h₃ := div_le_div_of_nonneg_right hD hQ
    linarith only [h₁, h₂, h₃]
  have hw₁ : w ≤ ε₁ * n := hw.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg
    _))
  have hw₂ : w ≤ ε₂ * n := hw.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg
    _))
  have hr' : 1 / 2 * a ≤ r := by linarith only [hr]
  cases cap
  · have hb' : ∀ s, slopeCost μ t + b * (s - t) ≤ slopeCost μ s := hb
    refine (measure_mono ?_).trans ((hp n A x t a ((le_max_right _ _).trans hn) ha ha' hA hx ht
      hreg hw₂ b hb' 0 _ _ _ _ hr' hτ v hv).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))))
    rintro ω ⟨u, ⟨hur, huy⟩, z, ⟨hzr, hzy⟩, hc⟩
    simp only [sub_zero]
    have hh := hthreshold C₂ (le_max_right C₁ C₂) 0
    simp only [zero_sub] at hh
    simp only [Bool.false_eq_true, ite_false, zero_sub] at hc
    exact ⟨u, z, hur.trans hwidth, huy.trans hwidth, hzr.trans hwidth, hzy.trans hwidth,
      hc.trans_le (by simpa only [neg_mul] using hh)⟩
  · have hb' : b = symmSecant μ t (w / n) := hb
    subst b
    refine (measure_mono ?_).trans ((hs n A x t a ((le_max_left _ _).trans hn) ha ha' hA hx ht
      hreg hw₁ 0 _ _ _ _ hr' hτ v hv).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))))
    rintro ω ⟨u, ⟨hur, huy⟩, z, ⟨hzr, hzy⟩, hc⟩
    simp only [sub_zero]
    exact ⟨u, z, hur.trans hwidth, huy.trans hwidth, hzr.trans hwidth, hzy.trans hwidth,
      (hc.trans_le (hthreshold C₁ (le_max_left _ _) (r * reducedSlopeCost μ t (w / n) (y / r))))⟩

end FPPLattice

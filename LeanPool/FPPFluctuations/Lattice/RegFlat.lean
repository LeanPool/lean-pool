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
public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.RegFlat.Confinement
import LeanPool.FPPFluctuations.Lattice.RegFlat.LowerTail
import LeanPool.FPPFluctuations.Lattice.RegFlat.Moments
import LeanPool.FPPFluctuations.Lattice.RegFlat.Selection
import LeanPool.FPPFluctuations.Lattice.Convex.Strict
import LeanPool.FPPFluctuations.Lattice.ThmD

/-!
# Attainment and integrability of the reduced strip minimum

A coercive lower bound and a prescribed competitor confine the minimizer at
each scale. The terminal choice depends measurably on the strip field alone.
This is the attainment and moment assertion at regularity.tex, line 188.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem reg_measure_union_exp_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E₁ E₂ : Set Ω) {A₁ A₂ δ₁ δ₂ u : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hu : 0 ≤ u)
    (h₁ : P E₁ ≤ ENNReal.ofReal (A₁ * Real.exp (-δ₁ * u)))
    (h₂ : P E₂ ≤ ENNReal.ofReal (A₂ * Real.exp (-δ₂ * u))) :
    P (E₁ ∪ E₂) ≤ ENNReal.ofReal ((A₁ + A₂) * Real.exp (-min δ₁ δ₂ * u)) := by
  have hexp {d : ℝ} (hd : min δ₁ δ₂ ≤ d) :
      Real.exp (-d * u) ≤ Real.exp (-min δ₁ δ₂ * u) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) hu)
  refine (measure_union_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  exact ENNReal.ofReal_le_ofReal (add_le_add
    (mul_le_mul_of_nonneg_left (hexp (min_le_left _ _)) hA₁)
    (mul_le_mul_of_nonneg_left (hexp (min_le_right _ _)) hA₂))

theorem regFlat_attained_integrable_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t b : ℝ) (ht : |t| ≤ 2)
    (hb : ∀ u : ℝ, slopeCost μ t + b * (u - t) ≤ slopeCost μ u)
    (a a' x : ℤ) (ha : 2 ≤ |a' - a|) :
    (∀ k : ℕ, Integrable (fun ω => |(regFlat μ t b a a' x ω).toReal| ^ k) P) ∧
    ∃ ζ : (stripEdgeSet (min a a') (max a a') → ℝ≥0) → ℤ, Measurable ζ ∧
      (∀ k : ℕ, Integrable (fun ω =>
        |(ζ (stripRestrict (min a a') (max a a') ω) : ℝ) - x| ^ k) P) ∧
      (∀ᵐ ω ∂P, ⊥ < regFlat μ t b a a' x ω ∧ regFlat μ t b a a' x ω < ⊤ ∧
        regFlat μ t b a a' x ω =
          regStripCost μ t b a a' x (ζ (stripRestrict (min a a') (max a a') ω)) ω) := by
  have hW := assumptionW_of_atom_lt_half F hexp hatom
  have hS := strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨κ, hκ, hgap⟩ := exists_abs_subgradient_le_of_strictConvex μ hS 2
  obtain ⟨B₁, A₁, δ₁, hB₁, hA₁, hδ₁, hlower⟩ :=
    reg_measure_exists_stripCost_lt_coercive F hW P hP μ hμ t b κ hκ (hgap t ht b hb) a a' x ha
  obtain ⟨B₂, A₂, δ₂, _, hA₂, hδ₂, hupper⟩ :=
    reg_measure_stripCost_same_height_gt F hexp P hP μ t b a a' x ha
  let c := κ / 2
  have hc : 0 < c := half_pos hκ
  let B := max B₁ B₂
  have hB : 0 ≤ B := hB₁.trans (le_max_left _ _)
  let E₁ (n : ℕ) : Set (Config 1) := {ω | ∃ y : ℤ,
    regStripCost μ t b a a' x y ω < ((c * |(y : ℝ) - x| - (B₁ + n) : ℝ) : EReal)}
  let E₂ (n : ℕ) : Set (Config 1) := {ω |
    ((B₂ + n : ℝ) : EReal) < regStripCost μ t b a a' x x ω}
  let E (n : ℕ) := E₁ n ∪ E₂ n
  have hmE (n : ℕ) : MeasurableSet (E n) := by
    refine MeasurableSet.union ?_ (measurableSet_lt measurable_const (regStripCost_measurable _ _ _
      _ _ _ _))
    change MeasurableSet {ω | ∃ y : ℤ, _}
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun y =>
      measurableSet_lt (regStripCost_measurable μ t b a a' x y) measurable_const
  have htE (n : ℕ) : P (E n) ≤ ENNReal.ofReal ((A₁ + A₂) * Real.exp (-min δ₁ δ₂ * n)) :=
    reg_measure_union_exp_le P (E₁ n) (E₂ n) hA₁.le hA₂.le (Nat.cast_nonneg _)
      (hlower n (Nat.cast_nonneg _)) (hupper n (Nat.cast_nonneg _))
  have hA : 0 ≤ A₁ + A₂ := add_nonneg hA₁.le hA₂.le
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  choose f hmf hf using exists_regStripCost_measurable_eq_comp μ t b a a' x
  let ζ := regHeightSelector f x
  let ρ := stripRestrict (min a a') (max a a')
  have hmζ : Measurable ζ := regHeightSelector_measurable hmf x
  have hmρ : Measurable ρ := measurable_pi_iff.mpr fun e => measurable_pi_apply e.val
  have hgood (n : ℕ) (ω : Config 1) (hn : ω ∉ E n) :
      (∀ y : ℤ, ((c * |(y : ℝ) - x| - (B + n) : ℝ) : EReal) ≤
        regStripCost μ t b a a' x y ω) ∧
      regStripCost μ t b a a' x x ω ≤ ((B + n : ℝ) : EReal) := by
    refine ⟨fun y => le_trans (EReal.coe_le_coe_iff.mpr ?_) (le_of_not_gt fun h => hn (Or.inl ⟨y,
      h⟩)),
      le_trans (le_of_not_gt fun h => hn (Or.inr h)) (EReal.coe_le_coe_iff.mpr ?_)⟩
    · exact sub_le_sub le_rfl (add_le_add (le_max_left B₁ B₂) le_rfl)
    · exact add_le_add (le_max_right B₁ B₂) le_rfl
  have hselect (n : ℕ) (ω : Config 1) (hn : ω ∉ E n) :
      regFlat μ t b a a' x ω = regStripCost μ t b a a' x (ζ (ρ ω)) ω := by
    obtain ⟨hl, hu⟩ := hgood n ω hn
    obtain ⟨y, hy⟩ := regFlat_attains_on_coercive μ t b a a' x ω hc hl hu
    have he : regFlat μ t b a a' x ω = ⨅ z : ℤ, f z (ρ ω) := by
      unfold regFlat
      exact congrArg iInf (funext fun z => hf z ω)
    have hs := (regHeightSelector_spec f x (ρ ω)
      ⟨y, (hf y ω).symm.trans (hy.symm.trans he)⟩).1
    rw [he, hf]
    exact hs.symm
  have hbounds (n : ℕ) (ω : Config 1) (hn : ω ∉ E n) :=
    regFlat_bounds_on_coercive μ t b a a' x ω hc (hgood n ω hn).1 (hgood n ω hn).2
  refine ⟨fun k => ?_, ζ, hmζ, fun k => ?_, ?_⟩
  · have hm := continuous_abs.measurable.comp (regFlat_measurable μ t b a a' x).ereal_toReal
    exact reg_integrable_pow_of_exp_exception P hm (fun _ => abs_nonneg _) hmE hA hδ
      hB zero_le_one htE (fun n ω hn => by simpa only [Function.comp_apply, one_mul] using (hbounds
        n ω hn).2.1) k
  · have hm := continuous_abs.measurable.comp
      (((measurable_of_countable (fun j : ℤ => (j : ℝ))).comp (hmζ.comp hmρ)).sub_const (x : ℝ))
    have hM : 0 ≤ 2 * B / c := by positivity
    have hL : 0 ≤ 2 / c := by positivity
    refine reg_integrable_pow_of_exp_exception P hm (fun _ => abs_nonneg _) hmE hA hδ hM hL htE
      (fun n ω hn => ((hbounds n ω hn).2.2 _ (hselect n ω hn)).trans_eq ?_) k
    ring
  · filter_upwards [reg_ae_exists_notMem_of_exp_bound P hA hδ htE] with ω hω
    obtain ⟨n, hn⟩ := hω
    exact ⟨(hbounds n ω hn).1.1, (hbounds n ω hn).1.2, hselect n ω hn⟩

end FPPLattice

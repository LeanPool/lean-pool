/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegHistory.Fields
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import LeanPool.FPPFluctuations.Lattice.RegCollision.Posterior
import LeanPool.FPPFluctuations.Lattice.RegCollision.Rate
import LeanPool.FPPFluctuations.Lattice.RegCollision.Reference
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Collision of first-hit posteriors

The truncated bound uses the localization and small-history estimates of
REG-CANCEL. The full bound follows from summability over all heights
(regularity.tex, lines 131–137 and 448–467).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem regCollision_window_exponential_inequality (P : Measure (Config 1))
    [IsProbabilityMeasure P] (μ : PtNorm 1) {η t lam : ℝ} {n : ℕ} (hn : 6 ≤ n)
    (γ : Config 1 → (latticeGraph 1).Walk 0 (regTarget n t))
    (hγ : ∀ w, MeasurableSet {ω | γ ω = w}) {H : ℤ → ℤ → Config 1 → ℝ}
    (hH : ∀ i ∈ regMiddle n, ∀ y : ℤ, StronglyMeasurable[regPast i] (H i y))
    (hi : ∀ i ∈ regMiddle n, ∀ y : ℤ, Integrable (H i y) P)
    (he : ∀ i ∈ regMiddle n, ∀ y : ℤ, Integrable (fun ω => Real.exp (-lam * H i y ω)) P)
    (ha : 0 < (∑ i ∈ regMiddle n, ∑ y ∈ regHeights μ η n t i,
      ∫ ω, regPosterior P γ i y ω ∂P) / (regMiddle n).card) :
    let a := (∑ i ∈ regMiddle n, ∑ y ∈ regHeights μ η n t i,
      ∫ ω, regPosterior P γ i y ω ∂P) / (regMiddle n).card
    let m := (∑ i ∈ regMiddle n, ∑ y ∈ regHeights μ η n t i,
      ∫ ω, regPosterior P γ i y ω * H i y ω ∂P) / (regMiddle n).card
    let s := (∑ i ∈ regMiddle n, ∑ y ∈ regHeights μ η n t i,
      ∫ ω, regPosterior P γ i y ω ^ 2 ∂P) / (regMiddle n).card
    let e := (∑ i ∈ regMiddle n, ∑ y ∈ regHeights μ η n t i,
      ∫ ω, Real.exp (-lam * H i y ω) ∂P) / (regMiddle n).card
    a ^ 2 * Real.exp (-lam * m / a) ≤ s * e := by
  classical
  let S : Finset (Σ _ : ℤ, ℤ) := (regMiddle n).sigma (regHeights μ η n t)
  let p (z : S) := regPosterior P γ z.val.1 z.val.2
  let Hw (z : S) := H z.val.1 z.val.2
  have hmid (z : S) : z.val.1 ∈ regMiddle n := (Finset.mem_sigma.mp z.property).1
  have hc : 0 < ((regMiddle n).card : ℝ) := by
    exact_mod_cast regCollision_middle_card_pos hn
  have hsum (f : (Σ _ : ℤ, ℤ) → ℝ) :
      (∑ z : S, f z.val) = ∑ i ∈ regMiddle n, ∑ y ∈ regHeights μ η n t i, f ⟨i, y⟩ :=
    (Finset.sum_coe_sort S f).trans (Finset.sum_sigma _ _ f)
  have hmass := hsum (fun z => ∫ ω, regPosterior P γ z.1 z.2 ω ∂P)
  have ha' : 0 < (∑ z : S, ∫ ω, p z ω ∂P) / (regMiddle n).card := by
    change 0 < (∑ z : S, ∫ ω, regPosterior P γ z.val.1 z.val.2 ω ∂P) / (regMiddle n).card
    rwa [hmass]
  have h := regCollision_sum_exponential_inequality (lam := lam) P hc
    (p := p) (H := Hw) (fun z => regCollision_posterior_measurable P γ _ _)
    (fun z => (regPosterior_properties P γ hγ _ _).2.1)
    (fun z => ((hH _ (hmid z) _).mono (regPast_le _)).measurable)
    (fun z => hi _ (hmid z) _) (fun z => he _ (hmid z) _) ha'
  dsimp only [p, Hw] at h
  rw [hmass, hsum (fun z => ∫ ω, regPosterior P γ z.1 z.2 ω * H z.1 z.2 ω ∂P),
    hsum (fun z => ∫ ω, regPosterior P γ z.1 z.2 ω ^ 2 ∂P),
    hsum (fun z => ∫ ω, Real.exp (-lam * H z.1 z.2 ω) ∂P)] at h
  exact h

private theorem regCollision_window_exp_moment_le (P : Measure (Config 1))
    (μ : PtNorm 1) {η t lam g k B : ℝ} {n : ℕ} (hn : 6 ≤ n) {H : ℤ → ℤ → Config 1 → ℝ}
    (hB : ∀ i, ((regHeights μ η n t i).card : ℝ) ≤ B * (n : ℝ) ^ η * scaleR μ n t ^ 2)
    (h : ∀ i ∈ regMiddle n, ∀ y : ℤ,
      (∫ ω, Real.exp (-lam * H i y ω) ∂P) ≤ Real.exp (-g * k)) :
    (∑ i ∈ regMiddle n, ∑ y ∈ regHeights μ η n t i,
      ∫ ω, Real.exp (-lam * H i y ω) ∂P) / (regMiddle n).card ≤
        B * (n : ℝ) ^ η * scaleR μ n t ^ 2 * Real.exp (-g * k) := by
  have hc : 0 < ((regMiddle n).card : ℝ) := by
    exact_mod_cast regCollision_middle_card_pos hn
  apply (div_le_iff₀ hc).2
  let bound := B * (n : ℝ) ^ η * scaleR μ n t ^ 2 * Real.exp (-g * k)
  calc
    (∑ i ∈ regMiddle n, ∑ y ∈ regHeights μ η n t i,
        ∫ ω, Real.exp (-lam * H i y ω) ∂P) ≤ ∑ _i ∈ regMiddle n, bound := by
      refine Finset.sum_le_sum fun i hi => ?_
      calc
        (∑ y ∈ regHeights μ η n t i, ∫ ω, Real.exp (-lam * H i y ω) ∂P) ≤
            ∑ _y ∈ regHeights μ η n t i, Real.exp (-g * k) :=
          Finset.sum_le_sum fun y _ => h i hi y
        _ ≤ bound := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hB i) (Real.exp_pos _).le
    _ = bound * (regMiddle n).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- REG-8, the collision bound in the window used for the variance test, conditional
on the two REG-CANCEL estimates. -/
theorem exists_reg_truncated_collision_of_atom_lt_half_of_inputs
    (h_reg_measure_firstHit_outside_window_le_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ η : ℝ, 0 < η → ∀ p : ℝ, 0 < p → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 6 ≤ N ∧
          ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, N ≤ n →
          ∀ (γ : Config 1 → (latticeGraph 1).Walk 0 (regTarget n t)),
          (∀ w, MeasurableSet {ω | γ ω = w}) →
          (∀ᵐ ω ∂P, (γ ω).IsPath ∧ walkCost ω (γ ω) = passageTime ω 0 (regTarget n t)) →
            P {ω | ∃ i ∈ regMiddle n, ∃ y : ℤ, regFirstHit i (γ ω) = some (vtx i y) ∧
              y ∉ regHeights μ η n t i} ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-p)))
    (h_reg_small_history_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ (L : ℕ) (M a₀ ε lam γ c C : ℝ) (hL : 2 ≤ L),
          0 < a₀ ∧ 2 * a₀ + 1 < M ∧ 0 < ε ∧ 0 < lam ∧ 0 < γ ∧ 0 < c ∧ 0 < C ∧
          ∀ η : ℝ, 0 < η → ∀ δ : ℝ, 0 < δ → ∃ (N : ℕ) (_hN : 6 ≤ N),
          ∀ (n : ℕ) (_hn : N ≤ n), ∀ t : ℝ, |t| ≤ 1 →
          ∀ (γpath : Config 1 → (latticeGraph 1).Walk 0 (regTarget n t)),
          (∀ w, MeasurableSet {ω | γpath ω = w}) →
          (∀ᵐ ω ∂P, (γpath ω).IsPath ∧ walkCost ω (γpath ω) = passageTime ω 0 (regTarget n t)) →
            let J := regHistoryIndices L n
            let H := fun i y => regHistory μ t (deriv (slopeCost μ) t) M a₀ ε L n hL (by omega) i y
            c * Real.log n ≤ J.card ∧
            (∀ i ∈ regMiddle n, ∀ y : ℤ, StronglyMeasurable[regPast i] (H i y) ∧
              Integrable (H i y) P ∧ Integrable (fun ω => Real.exp (-lam * H i y ω)) P ∧
              (∫ ω, Real.exp (-lam * H i y ω) ∂P) ≤ Real.exp (-γ * J.card)) ∧
            (∑ i ∈ regMiddle n, ∑ y ∈ regHeights μ η n t i,
               ∫ ω in {ω | regFirstHit i (γpath ω) = some (vtx i y)}, H i y ω ∂P) /
                 (regMiddle n).card ≤ δ * J.card)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ η θ c : ℝ, 0 < η ∧ 0 < θ ∧ 0 < c ∧ ∃ N : ℕ, 6 ≤ N ∧
      ∀ (t : ℝ), |t| ≤ 1 → ∀ (n : ℕ), N ≤ n →
      ∀ (γ : Config 1 → (latticeGraph 1).Walk 0 (regTarget n t)),
      (∀ p, MeasurableSet {ω | γ ω = p}) →
      (∀ᵐ ω ∂P, (γ ω).IsPath ∧ walkCost ω (γ ω) = passageTime ω 0 (regTarget n t)) →
      c * (n : ℝ) ^ θ / scaleR μ n t ^ 2 ≤
        (∑ i ∈ regMiddle n, ∑ y ∈ regHeights μ η n t i,
           ∫ ω, (regPosterior P γ i y ω) ^ 2 ∂P) / (regMiddle n).card := by
  obtain ⟨L, M, a₀, ε, lam, g, κ, C, hL, ha₀, hM, hε, hlam, hg, hκ, hC, hhistory⟩ :=
    h_reg_small_history_of_atom_lt_half F hexp hatom P hP μ hμ
  let η := g * κ / 4
  let δ := g / (4 * lam)
  have hη : 0 < η := by dsimp [η]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨NH, hNH, hhist⟩ := hhistory η hη δ hδ
  obtain ⟨D, hD, NW, hNW, hwindow⟩ :=
    h_reg_measure_firstHit_outside_window_le_of_atom_lt_half F hexp hatom P hP μ hμ
      η hη 1 zero_lt_one
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 * D)
  obtain ⟨B, hB, hcount⟩ := regCollision_exists_height_card_le μ
  refine ⟨η, η, 1 / (4 * B), hη, hη, by positivity, max NH (max NW N₀), by omega, ?_⟩
  intro t ht n hn γ hm hopt
  have hn₆ : 6 ≤ n := by omega
  have hn₁ : 1 ≤ n := by omega
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hDle : 2 * D ≤ (n : ℝ) := hN₀.trans (by exact_mod_cast (show N₀ ≤ n by omega))
  have hbad := hwindow t ht n (by omega) γ hm hopt
  have hbadHalf : P {ω | ∃ i ∈ regMiddle n, ∃ y : ℤ, regFirstHit i (γ ω) = some (vtx i y) ∧
      y ∉ regHeights μ η n t i} ≤ ENNReal.ofReal (1 / 2) := by
    apply hbad.trans
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    exact (div_le_iff₀ hnpos).2 (by linarith only [hDle])
  have ha := regCollision_window_mass P μ hn₆ γ hm hbadHalf
  let H := fun i y => regHistory μ t (deriv (slopeCost μ) t) M a₀ ε L n hL (by omega) i y
  let k : ℝ := (regHistoryIndices L n).card
  obtain ⟨hk, hfield, hcancel⟩ := hhist n (by omega) t ht γ hm hopt
  change κ * Real.log n ≤ k at hk
  have hH (i : ℤ) (hi : i ∈ regMiddle n) (y : ℤ) :
      StronglyMeasurable[regPast i] (H i y) ∧ Integrable (H i y) P ∧
      Integrable (fun ω => Real.exp (-lam * H i y ω)) P ∧
      (∫ ω, Real.exp (-lam * H i y ω) ∂P) ≤ Real.exp (-g * k) := hfield i hi y
  have hmean : (∑ i ∈ regMiddle n, ∑ y ∈ regHeights μ η n t i,
      ∫ ω, regPosterior P γ i y ω * H i y ω ∂P) / (regMiddle n).card ≤ δ * k := by
    refine le_trans (le_of_eq ?_) hcancel
    congr 1
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun y _ => ?_
    exact ((regPosterior_properties P γ hm i y).2.2 _ (hH i hi y).1 (hH i hi y).2.1).2
  have he := regCollision_window_exp_moment_le P μ hn₆ (hcount hη.le hn₁ t)
    (fun i hi y => (hH i hi y).2.2.2)
  have hJ := regCollision_window_exponential_inequality (lam := lam) P μ hn₆ γ hm
    (fun i hi y => (hH i hi y).1) (fun i hi y => (hH i hi y).2.1)
    (fun i hi y => (hH i hi y).2.2.1) (lt_of_lt_of_le (by norm_num) ha)
  have hs : 0 ≤ (∑ i ∈ regMiddle n, ∑ y ∈ regHeights μ η n t i,
      ∫ ω, regPosterior P γ i y ω ^ 2 ∂P) / (regMiddle n).card :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => sq_nonneg _) (Nat.cast_nonneg _)
  exact regCollision_rate hnpos hg hlam hk (Nat.cast_nonneg _) (sq_pos_of_pos (scaleR_spec μ hnpos
  t).1)
    hB ha hmean hs he hJ

/-- REG-8, the full collision bound conditional on the two REG-CANCEL estimates. -/
theorem exists_reg_collision_of_atom_lt_half_of_inputs
    (h_reg_measure_firstHit_outside_window_le_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ η : ℝ, 0 < η → ∀ p : ℝ, 0 < p → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 6 ≤ N ∧
          ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, N ≤ n →
          ∀ (γ : Config 1 → (latticeGraph 1).Walk 0 (regTarget n t)),
          (∀ w, MeasurableSet {ω | γ ω = w}) →
          (∀ᵐ ω ∂P, (γ ω).IsPath ∧ walkCost ω (γ ω) = passageTime ω 0 (regTarget n t)) →
            P {ω | ∃ i ∈ regMiddle n, ∃ y : ℤ, regFirstHit i (γ ω) = some (vtx i y) ∧
              y ∉ regHeights μ η n t i} ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-p)))
    (h_reg_small_history_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ (L : ℕ) (M a₀ ε lam γ c C : ℝ) (hL : 2 ≤ L),
          0 < a₀ ∧ 2 * a₀ + 1 < M ∧ 0 < ε ∧ 0 < lam ∧ 0 < γ ∧ 0 < c ∧ 0 < C ∧
          ∀ η : ℝ, 0 < η → ∀ δ : ℝ, 0 < δ → ∃ (N : ℕ) (_hN : 6 ≤ N),
          ∀ (n : ℕ) (_hn : N ≤ n), ∀ t : ℝ, |t| ≤ 1 →
          ∀ (γpath : Config 1 → (latticeGraph 1).Walk 0 (regTarget n t)),
          (∀ w, MeasurableSet {ω | γpath ω = w}) →
          (∀ᵐ ω ∂P, (γpath ω).IsPath ∧ walkCost ω (γpath ω) = passageTime ω 0 (regTarget n t)) →
            let J := regHistoryIndices L n
            let H := fun i y => regHistory μ t (deriv (slopeCost μ) t) M a₀ ε L n hL (by omega) i y
            c * Real.log n ≤ J.card ∧
            (∀ i ∈ regMiddle n, ∀ y : ℤ, StronglyMeasurable[regPast i] (H i y) ∧
              Integrable (H i y) P ∧ Integrable (fun ω => Real.exp (-lam * H i y ω)) P ∧
              (∫ ω, Real.exp (-lam * H i y ω) ∂P) ≤ Real.exp (-γ * J.card)) ∧
            (∑ i ∈ regMiddle n, ∑ y ∈ regHeights μ η n t i,
               ∫ ω in {ω | regFirstHit i (γpath ω) = some (vtx i y)}, H i y ω ∂P) /
                 (regMiddle n).card ≤ δ * J.card)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ θ c : ℝ, 0 < θ ∧ 0 < c ∧ ∃ N : ℕ, 6 ≤ N ∧
      ∀ (t : ℝ), |t| ≤ 1 → ∀ (n : ℕ), N ≤ n →
      ∀ (γ : Config 1 → (latticeGraph 1).Walk 0 (regTarget n t)),
      (∀ p, MeasurableSet {ω | γ ω = p}) →
      (∀ᵐ ω ∂P, (γ ω).IsPath ∧ walkCost ω (γ ω) = passageTime ω 0 (regTarget n t)) →
      c * (n : ℝ) ^ θ / scaleR μ n t ^ 2 ≤
        (∑ i ∈ regMiddle n, ∑' y : ℤ,
           ∫ ω, (regPosterior P γ i y ω) ^ 2 ∂P) / (regMiddle n).card := by
  obtain ⟨η, θ, c, _hη, hθ, hc, N, hN, htrunc⟩ :=
    exists_reg_truncated_collision_of_atom_lt_half_of_inputs
      h_reg_measure_firstHit_outside_window_le_of_atom_lt_half h_reg_small_history_of_atom_lt_half
      F hexp hatom P hP μ hμ
  refine ⟨θ, c, hθ, hc, N, hN, fun t ht n hn γ hγ hopt => (htrunc t ht n hn γ hγ hopt).trans ?_⟩
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun i _ => ?_
  exact (regCollision_summable_integral_posterior_sq P γ hγ i).sum_le_tsum _
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _)

end FPPLattice

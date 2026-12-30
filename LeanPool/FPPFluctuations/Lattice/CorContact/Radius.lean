/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorContact.Coercivity
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.CorContact.Measurable
import LeanPool.FPPFluctuations.Lattice.CorChart.Geodesic
import LeanPool.FPPFluctuations.Lattice.CorChart.Rectangle
import LeanPool.FPPFluctuations.Lattice.Crude.LowerTail
import LeanPool.FPPFluctuations.Lattice.Crude.Threshold
import LeanPool.FPPFluctuations.Lattice.RegFlat.Moments
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantNorm
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! An exponential radius for signed terminal offers and its power moments. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem cor_contact_reference_walk {k N : ℤ} (hk : |k| ≤ 1) (hN : 2 ≤ N)
    {p : Vertex 1} (hp : corInStrip k 0 N p) :
    ∃ γ : (latticeGraph 1).Walk p (corVtx k N (p.2 0)),
      corWalkIn (corStripEdges k 0 N) γ ∧ γ.IsPath ∧ (γ.length : ℝ) ≤ 2 * N := by
  let r := max 1 N.natAbs
  have hr : 1 ≤ r := le_max_left _ _
  have hN₀ : 0 ≤ N := by omega
  have hrN : N ≤ (r : ℤ) := by
    rw [← abs_of_nonneg hN₀, ← Int.natCast_natAbs]
    exact_mod_cast le_max_right 1 N.natAbs
  have hp' : p ∈ corBox k p r := by
    rw [mem_corBox_iff]
    omega
  have hv : corVtx k N (p.2 0) ∈ corBox k p r := by
    rw [mem_corBox_iff, corVtx_height, corColumn_corVtx]
    obtain ⟨hl, hu⟩ := hp
    omega
  obtain ⟨γ, hpath, hs, hlen⟩ := exists_corWalkIn_box_isPath hk (by simpa using hN)
    hr hp hp' hv hp (cor_contact_inStrip_right hN₀ _)
  simp only [corColumn_corVtx, corVtx_height, sub_self, abs_zero, mul_zero, add_zero,
    abs_of_nonpos (sub_nonpos.mpr hp.2), neg_sub] at hlen
  refine ⟨γ, hs.mono Set.inter_subset_left, hpath, ?_⟩
  have hl := hp.1
  exact_mod_cast (show (γ.length : ℤ) ≤ 2 * N by omega)

theorem cor_contact_exists_radius (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) (k : ℤ) (hk : |k| ≤ 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (N : ℤ), 2 ≤ N → ∀ p : Vertex 1, corInStrip k 0 N p →
      ∃ Y : Config 1 → ℝ, Measurable Y ∧ (∀ ω, 1 ≤ Y ω) ∧
        (∀ u : ℝ, 1 ≤ u → P {ω | u < Y ω} ≤ ENNReal.ofReal (C * Real.exp (-c * u))) ∧
        (∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P) ≤ ENNReal.ofReal C ∧
        ∀ᵐ ω ∂P, ∀ f : ℤ → ℝ,
          (∀ j t : ℤ, |f j - f t| ≤ (corVertical μ k - κ) * |(j : ℝ) - t|) →
          (∃ j : ℤ, ∃ γ : (latticeGraph 1).Walk p (corVtx k N j), γ.IsPath ∧
            corWalkIn (corStripEdges k 0 N) γ ∧
            corExit k N f ω p = (((walkCost ω γ : ℝ) + f j : ℝ) : EReal)) ∧
          (∃ V : ℝ, corExit k N f ω p = (V : EReal) ∧ |V - f (p.2 0)| ≤ C * (N + Y ω)) ∧
          ∀ h : ℝ, 1 ≤ h → ∀ j : ℤ, ∀ γ : (latticeGraph 1).Walk p (corVtx k N j),
            corWalkIn (corStripEdges k 0 N) γ →
            (((walkCost ω γ : ℝ) + f j : ℝ) : EReal) ≤ corExit k N f ω p + (h : EReal) →
            (walkCost ω γ : ℝ) ≤ C * (N + h + Y ω) ∧
              ∀ z ∈ γ.support, ‖point z - point p‖ ≤ C * (N + h + Y ω) := by
  classical
  have hW := (⟨hexp, hzero⟩ : AssumptionW 1 F)
  obtain ⟨l, B, hl, hB, hμb⟩ := PtNorm.exists_bounds μ
  let ε := min κ l / 3
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεκ : 2 * ε < κ := by dsimp [ε]; linarith [min_le_left κ l]
  have hεl : ε < l := by dsimp [ε]; linarith [min_le_right κ l]
  obtain ⟨D, a, hD, ha, hr⟩ := crude_measure_bad_annulus F hW hε
  obtain ⟨H, b, hH, hb, hw⟩ := measure_walkCost_gt_le F hexp
  obtain ⟨A, c, hA, hc, hthreshold⟩ :=
    crude_exists_threshold P (B := D + H) (a := min a b) (by positivity) (lt_min ha hb)
  obtain ⟨R, hR, hroute⟩ := cor_exists_route_bound hk μ hε.le hεκ hεl hB
    (H := 2 * H) (by positivity) (fun z => (hμb z).1)
  let C := max A R
  refine ⟨C, c, hA.trans_le (le_max_left _ _), hc, ?_⟩
  intro N hN p hp
  obtain ⟨γ, hs, hpath, hlen⟩ := cor_contact_reference_walk hk hN hp
  let E (n : ℕ) : Set (Config 1) :=
    {ω | ∃ x : Vertex 1, (n : ℝ) ≤ ‖point x - point p‖ ∧
      ‖point x - point p‖ ≤ n + 1 ∧
      (passageTime ω p x : ℝ) < μ.val (point x - point p) - ε * ‖point x - point p‖}
  let U (n : ℕ) : Set (Config 1) := {ω | 2 * H * N + n < (walkCost ω γ : ℝ)}
  have hmE (n : ℕ) : MeasurableSet (E n) := by
    change MeasurableSet {ω | ∃ x : Vertex 1, (n : ℝ) ≤ ‖point x - point p‖ ∧
      ‖point x - point p‖ ≤ n + 1 ∧
      (passageTime ω p x : ℝ) < μ.val (point x - point p) - ε * ‖point x - point p‖}
    rw [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun x => (measurable_const.and (measurable_const.and ?_)).setOf
    exact measurableSet_setOfPred.mp (measurableSet_lt (measurable_passageTime_real p x)
      measurable_const)
  have hmU (n : ℕ) : MeasurableSet (U n) :=
    measurableSet_lt measurable_const (measurable_walkCost γ).coe_nnreal_real
  have hU (n : ℕ) : P (U n) ≤ ENNReal.ofReal (H * Real.exp (-min a b * n)) := by
    refine ((measure_mono ?_).trans (hw P hP γ hpath.isTrail n (Nat.cast_nonneg _))).trans ?_
    · intro ω hω
      change 2 * H * N + n < (walkCost ω γ : ℝ) at hω
      exact lt_of_le_of_lt (by nlinarith only [mul_le_mul_of_nonneg_left hlen hH.le]) hω
    · apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hH.le
      nlinarith only [mul_le_mul_of_nonneg_right (min_le_right a b) (Nat.cast_nonneg (α := ℝ) n),
        mul_nonneg hb.le (Nat.cast_nonneg (α := ℝ) γ.length)]
  have hE (n : ℕ) : P (E n) ≤ ENNReal.ofReal (D * Real.exp (-min a b * n)) := by
    refine (hr P hP μ hμ p n).trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hD.le
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left a b)) (Nat.cast_nonneg _)
  obtain ⟨Y, hYm, hY₁, htail, hmom, hbad⟩ := hthreshold (fun n => E n ∪ U n)
    (fun n => (hmE n).union (hmU n)) (fun n => by
      refine (measure_union_le _ _).trans ((add_le_add (hE n) (hU n)).trans_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul])
  refine ⟨Y, hYm, hY₁, fun u hu => (htail u hu).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)),
    hmom.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)), ?_⟩
  filter_upwards [hbad, ae_cor_cost_ball_finite_and_timeIn_attained F hW.2 P hP]
    with ω hbad hg
  have hupper : (walkCost ω γ : ℝ) ≤ 2 * H * N + Y ω := by
    by_contra! hh
    let n := ⌊Y ω⌋₊
    have hn : (n : ℝ) ≤ Y ω := Nat.floor_le (zero_le_one.trans (hY₁ ω))
    have hn' : Y ω < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    exact hn'.not_ge (hbad n (Or.inr (by
      change 2 * H * N + n < (walkCost ω γ : ℝ)
      linarith only [hn, hh])))
  have hlower (x : Vertex 1) :
      μ.val (point x - point p) - ε * ‖point x - point p‖ - B * Y ω ≤
        (passageTime ω p x : ℝ) := by
    let r := ‖point x - point p‖
    by_cases hx : r ≤ Y ω
    · have hm := (hμb (point x - point p)).2
      nlinarith only [hm, mul_le_mul_of_nonneg_left hx hB.le, mul_nonneg hε.le (norm_nonneg (point
        x - point p)),
        NNReal.coe_nonneg (passageTime ω p x)]
    · have hn : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le (norm_nonneg _)
      have hn' : r < (⌊r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hgood : μ.val (point x - point p) - ε * r ≤ (passageTime ω p x : ℝ) := by
        by_contra! h
        exact hx (hn'.le.trans (hbad _ (Or.inl ⟨x, hn, hn'.le, h⟩)))
      exact (sub_le_self _ (mul_nonneg hB.le (zero_le_one.trans (hY₁ ω)))).trans hgood
  intro f hf
  obtain ⟨hj, ⟨V, hV, hVr⟩, hnear⟩ := hroute hN hp (hY₁ ω) hlower
    (fun j => by
      obtain ⟨δ, hd, hs, he⟩ := hg.2 _ _ _ (corTime_lt_top hk (by simpa using hN) ω hp
        (cor_contact_inStrip_right (by omega) j))
      exact ⟨δ, hs, hd, he⟩)
    f hf ((cor_contact_exit_le_walkCost k N ω f γ hs).trans
      (EReal.coe_le_coe_iff.mpr (add_le_add_left hupper _)))
  have hN₀ : 0 ≤ (N : ℝ) := by exact_mod_cast (show 0 ≤ N by omega)
  have hY₀ := zero_le_one.trans (hY₁ ω)
  obtain ⟨j, δ, hsδ, hpδ, heδ⟩ := hj
  refine ⟨⟨j, δ, hpδ, hsδ, heδ⟩, ⟨V, hV, hVr.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (add_nonneg hN₀ hY₀))⟩, ?_⟩
  intro h hh j δ hd hcost
  obtain ⟨hk, hz⟩ := hnear h hh j δ hd hcost
  have hle := mul_le_mul_of_nonneg_right (le_max_right A R)
    (add_nonneg (add_nonneg hN₀ (zero_le_one.trans hh)) hY₀)
  exact ⟨hk.trans hle, fun z hz' => (hz z hz').trans hle⟩

theorem ae_corExit_eq_min_and_integrable_pow (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) (k N : ℤ) (hk : |k| ≤ 1) (hN : 2 ≤ N)
    (f : ℤ → ℝ) (hf : ∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|)
    (p : Vertex 1) (hp : corInStrip k 0 N p) :
    (∀ᵐ ω ∂P, ∃ (j : ℤ) (γ : (latticeGraph 1).Walk p (corVtx k N j)), γ.IsPath ∧
      corWalkIn (corStripEdges k 0 N) γ ∧
      corExit k N f ω p = (((walkCost ω γ : ℝ) + f j : ℝ) : EReal)) ∧
    ∀ m : ℕ, Integrable (fun ω => |(corExit k N f ω p).toReal| ^ m) P := by
  obtain ⟨C, a, hC, ha, hr⟩ := cor_contact_exists_radius F hexp hzero P hP μ hμ κ hκ k hk
  obtain ⟨Y, hYm, hYone, htail, _, hYae⟩ := hr N hN p hp
  refine ⟨hYae.mono (fun ω hω => (hω f hf).1), fun m => ?_⟩
  let X (ω : Config 1) := |f (p.2 0)| + C * ((N : ℝ) + Y ω)
  have hN₀ : 0 ≤ (N : ℝ) := by exact_mod_cast (show 0 ≤ N by omega)
  have hXm : Measurable X :=
    measurable_const.add (measurable_const.mul (measurable_const.add hYm))
  have hX₀ (ω : Config 1) : 0 ≤ X ω :=
    add_nonneg (abs_nonneg _) (mul_nonneg hC.le (add_nonneg hN₀ (zero_le_one.trans (hYone ω))))
  let E (n : ℕ) : Set (Config 1) := {ω | (n : ℝ) + 1 < Y ω}
  have hEn (n : ℕ) : 1 ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hInt : Integrable (fun ω => X ω ^ m) P := by
    apply reg_integrable_pow_of_exp_exception P hXm hX₀
      (E := E) (fun n => measurableSet_lt measurable_const hYm) hC.le ha
      (M := |f (p.2 0)| + C * ((N : ℝ) + 1)) (by positivity) hC.le
    · intro n
      refine (htail _ (hEn n)).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC.le
    · intro n ω hω
      have hy : Y ω ≤ (n : ℝ) + 1 := le_of_not_gt hω
      dsimp [X]
      linarith only [mul_le_mul_of_nonneg_left hy hC.le]
  refine hInt.mono' (((continuous_abs.measurable.comp (measurable_corExit k N f
    p).ereal_toReal).pow_const m).aestronglyMeasurable) ?_
  filter_upwards [hYae] with ω hω
  obtain ⟨V, hV, hbound⟩ := (hω f hf).2.1
  rw [hV, EReal.toReal_coe, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  apply pow_le_pow_left₀ (abs_nonneg _) _ m
  have htri := abs_add_le (V - f (p.2 0)) (f (p.2 0))
  rw [sub_add_cancel] at htri
  exact htri.trans (by dsimp [X]; linarith only [hbound])

end FPPLattice

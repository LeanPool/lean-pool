/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.Contact.Defs
public import LeanPool.FPPFluctuations.Lattice.Planar.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.Crude.Minima
import LeanPool.FPPFluctuations.Lattice.Crude.RouteBounds
import LeanPool.FPPFluctuations.Lattice.Crude.LowerTail
import LeanPool.FPPFluctuations.Lattice.Crude.Threshold
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.Strip.Geodesic
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantNorm
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! A uniform random budget for terminal offers with a strict vertical gap. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem crude_reference_walk {N : ℤ} (hN : 2 ≤ N) {p : Vertex 1}
    (hp : InStrip 0 N p) :
    ∃ γ : (latticeGraph 1).Walk p (vtx N (vtxY p)),
      IsStripWalk 0 N γ ∧ γ.IsPath ∧ (γ.length : ℝ) ≤ 2 * N := by
  obtain ⟨γ, hs, hpath, hlen⟩ := exists_isStripWalk_isPath_length_le
    (by simpa using hN) hp (crude_inStrip_vtx_right (by omega) (vtxY p))
  refine ⟨γ, hs, hpath, ?_⟩
  have he : (l1Norm (vtx N (vtxY p) - p) : ℤ) = N - p.1 := by
    simp [l1Norm, vtx, vtxY, abs_of_nonneg (sub_nonneg.mpr hp.2)]
  have hh : (γ.length : ℤ) ≤ 2 * N := by
    have := (Int.ofNat_le.mpr hlen)
    rw [Nat.cast_add, he] at this
    have hp₀ := hp.1
    omega
  exact_mod_cast hh

theorem crude_exists_radius (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (N : ℤ), 2 ≤ N → ∀ p : Vertex 1, InStrip 0 N p →
      ∃ Y : Config 1 → ℝ, Measurable Y ∧ (∀ ω, 1 ≤ Y ω) ∧
        (∀ u : ℝ, 1 ≤ u → P {ω | u < Y ω} ≤ ENNReal.ofReal (C * Real.exp (-c * u))) ∧
        (∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P) ≤ ENNReal.ofReal C ∧
        ∀ᵐ ω ∂P, ∀ f : ℤ → ℝ,
          (∀ j k : ℤ, |f j - f k| ≤ (μ.val (pt2 0 1) - κ) * |(j : ℝ) - k|) →
          (∃ j : ℤ, ∃ γ : (latticeGraph 1).Walk p (vtx N j), IsStripWalk 0 N γ ∧ γ.IsPath ∧
            termCost N ω f p = (((walkCost ω γ : ℝ) + f j : ℝ) : EReal)) ∧
          (∃ V : ℝ, termCost N ω f p = (V : EReal) ∧ |V - f (vtxY p)| ≤ C * (N + Y ω)) ∧
          ∀ h : ℝ, 1 ≤ h → ∀ j : ℤ, ∀ γ : (latticeGraph 1).Walk p (vtx N j),
            IsStripWalk 0 N γ →
            (((walkCost ω γ : ℝ) + f j : ℝ) : EReal) ≤ termCost N ω f p + (h : EReal) →
            (walkCost ω γ : ℝ) ≤ C * (N + h + Y ω) ∧
              ∀ z ∈ γ.support, ‖point z - point p‖ ≤ C * (N + h + Y ω) := by
  classical
  have hW := (⟨hexp, hzero⟩ : AssumptionW 1 F)
  obtain ⟨l, B, hl, hB, hμb⟩ := PtNorm.exists_bounds μ
  let ε := min κ l / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεκ : ε < κ := by dsimp [ε]; linarith [min_le_left κ l]
  have hεl : ε < l := by dsimp [ε]; linarith [min_le_right κ l]
  obtain ⟨D, a, hD, ha, hr⟩ := crude_measure_bad_annulus F hW hε
  obtain ⟨H, b, hH, hb, hw⟩ := measure_walkCost_gt_le F hexp
  obtain ⟨A, c, hA, hc, hthreshold⟩ :=
    crude_exists_threshold P (B := D + H) (a := min a b) (by positivity) (lt_min ha hb)
  obtain ⟨R, hR, hroute⟩ := crude_exists_route_bound μ hε.le hεκ hεl hB
    (H := 2 * H) (by positivity) (fun z => (hμb z).1)
  let C := max A R
  refine ⟨C, c, hA.trans_le (le_max_left _ _), hc, ?_⟩
  intro N hN p hp
  obtain ⟨γ, hs, hpath, hlen⟩ := crude_reference_walk hN hp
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
  filter_upwards [hbad, ae_exists_isStripWalk_isPath_walkCost_eq_stripTime F hW.2 P hP]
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
    (fun j => hg 0 N (by simpa using hN) p (vtx N j) hp (crude_inStrip_vtx_right (by omega) j))
    f hf ((crude_termCost_le_walkCost N ω f γ hs).trans
      (EReal.coe_le_coe_iff.mpr (add_le_add_left hupper _)))
  have hN₀ : 0 ≤ (N : ℝ) := by exact_mod_cast (show 0 ≤ N by omega)
  have hY₀ := zero_le_one.trans (hY₁ ω)
  refine ⟨hj, ⟨V, hV, hVr.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (add_nonneg hN₀ hY₀))⟩, ?_⟩
  intro h hh j δ hd hcost
  obtain ⟨hk, hz⟩ := hnear h hh j δ hd hcost
  have hle := mul_le_mul_of_nonneg_right (le_max_right A R)
    (add_nonneg (add_nonneg hN₀ (zero_le_one.trans hh)) hY₀)
  exact ⟨hk.trans hle, fun z hz' => (hz z hz').trans hle⟩

/-- Almost-sure attainment for terminal offers with a strict vertical Lipschitz gap. -/
theorem ae_exists_termCost_eq_of_vertical_gap (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) :
    ∀ᵐ ω ∂P, ∀ (N : ℤ), 2 ≤ N → ∀ f : ℤ → ℝ,
      (∀ j k : ℤ, |f j - f k| ≤ (μ.val (pt2 0 1) - κ) * |(j : ℝ) - k|) →
      ∀ p : Vertex 1, InStrip 0 N p → ∃ j : ℤ, ∃ γ : (latticeGraph 1).Walk p (vtx N j),
        IsStripWalk 0 N γ ∧ γ.IsPath ∧
          termCost N ω f p = (((walkCost ω γ : ℝ) + f j : ℝ) : EReal) := by
  obtain ⟨_, _, _, _, hY⟩ := crude_exists_radius F hexp hzero P hP μ hμ κ hκ
  simp only [ae_all_iff]
  intro N hN
  have hall : ∀ᵐ ω ∂P, ∀ p : Vertex 1, InStrip 0 N p → ∀ f : ℤ → ℝ,
      (∀ j k : ℤ, |f j - f k| ≤ (μ.val (pt2 0 1) - κ) * |(j : ℝ) - k|) →
      ∃ j : ℤ, ∃ γ : (latticeGraph 1).Walk p (vtx N j), IsStripWalk 0 N γ ∧ γ.IsPath ∧
        termCost N ω f p = (((walkCost ω γ : ℝ) + f j : ℝ) : EReal) := by
    apply ae_all_iff.mpr
    intro p
    by_cases hp : InStrip 0 N p
    · obtain ⟨_, _, _, _, _, h⟩ := hY N hN p hp
      exact h.mono fun ω hω _ f hf => (hω f hf).1
    · exact ae_of_all _ fun _ h => (hp h).elim
  exact hall.mono fun ω hω f hf p hp => hω p hp f hf

/-- A single random radius controls the unpenalized budget and positions of all near-optimal
routes from a fixed starting site, uniformly in the vertical terminal offer. -/
theorem exists_crude_route_radius_of_vertical_gap (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
    [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (N : ℤ), 2 ≤ N → ∀ p : Vertex 1, InStrip 0 N p →
      ∃ Y : Config 1 → ℝ, Measurable Y ∧ (∀ ω, 1 ≤ Y ω) ∧
        (∀ u : ℝ, 1 ≤ u → P {ω | u < Y ω} ≤ ENNReal.ofReal (C * Real.exp (-c * u))) ∧
        ∀ᵐ ω ∂P, ∀ f : ℤ → ℝ,
          (∀ j k : ℤ, |f j - f k| ≤ (μ.val (pt2 0 1) - κ) * |(j : ℝ) - k|) →
          (∃ V : ℝ, termCost N ω f p = (V : EReal) ∧ |V - f (vtxY p)| ≤ C * (N + Y ω)) ∧
          ∀ h : ℝ, 1 ≤ h → ∀ j : ℤ, ∀ γ : (latticeGraph 1).Walk p (vtx N j),
            IsStripWalk 0 N γ →
            (((walkCost ω γ : ℝ) + f j : ℝ) : EReal) ≤ termCost N ω f p + (h : EReal) →
            (walkCost ω γ : ℝ) ≤ C * (N + h + Y ω) ∧
              ∀ z ∈ γ.support, ‖point z - point p‖ ≤ C * (N + h + Y ω) := by
  obtain ⟨C, c, hC, hc, h⟩ := crude_exists_radius F hexp hzero P hP μ hμ κ hκ
  refine ⟨C, c, hC, hc, fun N hN p hp => ?_⟩
  obtain ⟨Y, hm, hy, ht, _, hae⟩ := h N hN p hp
  exact ⟨Y, hm, hy, ht, hae.mono fun _ hω f hf => (hω f hf).2⟩

/-- Finiteness and a real-cost minimizing triple for one family. -/
theorem ae_exists_famMin_eq_of_vertical_gap (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
    [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) :
    ∀ᵐ ω ∂P, ∀ (N : ℤ), 2 ≤ N → ∀ (I : Finset ℤ), I.Nonempty → ∀ (G f : ℤ → ℝ),
      (∀ j k : ℤ, |f j - f k| ≤ (μ.val (pt2 0 1) - κ) * |(j : ℝ) - k|) →
      ∃ i ∈ I, ∃ j : ℤ, ∃ γ : (latticeGraph 1).Walk (vtx 0 i) (vtx N j),
        IsStripWalk 0 N γ ∧ γ.IsPath ∧
          famMin N ω I G f = ((G i + (walkCost ω γ : ℝ) + f j : ℝ) : EReal) := by
  filter_upwards [ae_exists_termCost_eq_of_vertical_gap F hexp hzero P hP μ hμ κ hκ]
    with ω hω N hN I hI G f hf
  exact crude_exists_famMin_eq ω hI G f
    (fun i _ => hω N hN f hf (vtx 0 i) (crude_inStrip_vtx_left (by omega) i))

end FPPLattice

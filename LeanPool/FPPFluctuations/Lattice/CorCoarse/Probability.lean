/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorCoarse.Certificate
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Bounds
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Geometry
import LeanPool.FPPFluctuations.Lattice.CorCoarse.PairTails
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.LocTest.FreeTest
import LeanPool.FPPFluctuations.Lattice.LocTest.Tail
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Uniform failure bounds for the local coarse certificate (corridors.tex, lines 311–315). -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem corCoarse_measure_box_union_le (P : Measure (Config 1)) (k : ℤ)
    (p : Vertex 1) (r : ℕ) (E : Vertex 1 → Set (Config 1)) {a : ℝ≥0∞}
    (h : ∀ x ∈ corBox k p r, P (E x) ≤ a) :
    P {ω | ∃ x ∈ corBox k p r, ω ∈ E x} ≤ ENNReal.ofReal ((2 * (r : ℝ) + 1)^2) * a := by
  let S := (corBox_finite k p r).toFinset
  have hS (x : Vertex 1) : x ∈ S ↔ x ∈ corBox k p r := Set.Finite.mem_toFinset _
  have hsub : {ω | ∃ x ∈ corBox k p r, ω ∈ E x} ⊆ ⋃ x ∈ S, E x := by
    rintro ω ⟨x, hx, hw⟩
    exact mem_iUnion₂.mpr ⟨x, (hS x).mpr hx, hw⟩
  have hcard : S.card ≤ (2 * r + 1)^2 := by
    rw [← Set.ncard_eq_toFinset_card _ (corBox_finite k p r)]
    exact corBox_ncard_le k p r
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ _x ∈ S, a := Finset.sum_le_sum fun x hx => h x ((hS x).mp hx)
    _ = (S.card : ℝ≥0∞) * a := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [← ENNReal.ofReal_natCast]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by exact_mod_cast hcard)) a

private theorem corCoarse_measure_box_pair_union_le (P : Measure (Config 1)) (k : ℤ)
    (p : Vertex 1) (r : ℕ) (E : Vertex 1 → Vertex 1 → Set (Config 1)) {a : ℝ≥0∞}
    (h : ∀ x ∈ corBox k p r, ∀ y ∈ corBox k p r, P (E x y) ≤ a) :
    P {ω | ∃ x ∈ corBox k p r, ∃ y ∈ corBox k p r, ω ∈ E x y} ≤
      ENNReal.ofReal ((2 * (r : ℝ) + 1)^4) * a := by
  have hu := corCoarse_measure_box_union_le P k p r
    (fun x => {ω | ∃ y ∈ corBox k p r, ω ∈ E x y})
    (fun x hx => corCoarse_measure_box_union_le P k p r (E x) (h x hx))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← pow_add] at hu
  exact hu

private theorem corCoarse_absorb_box_count {c R r a : ℝ}
    (hr : 1 ≤ r) (ha : 0 ≤ a) (hR : R ≤ r)
    (ht : ∀ x ≥ R, x ^ 4 * Real.exp (-(c * x)) ≤ 1) :
    ENNReal.ofReal ((2 * r + 1)^4) * ENNReal.ofReal (a * Real.exp (-(2 * c * r))) ≤
      ENNReal.ofReal (81 * a * Real.exp (-(c * r))) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (3 * r)^4 * (a * Real.exp (-(2 * c * r))) :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity)
    _ = (81 * a * Real.exp (-(c * r))) * (r^4 * Real.exp (-(c * r))) := by
      rw [show -(2 * c * r) = -(c * r) + -(c * r) by ring, Real.exp_add]
      ring
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (ht r hR) (by positivity :
      0 ≤ 81 * a * Real.exp (-(c * r)))

theorem corCoarse_measure_compl_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (C c C₀ : ℝ) (K r₀ : ℕ), 0 < C ∧ 0 < c ∧ 0 < C₀ ∧ 2 ≤ K ∧ 1 ≤ r₀ ∧
      ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N → ∀ p : Vertex 1, corInStrip k 0 N p →
      ∀ r : ℕ, r₀ ≤ r →
        MeasurableSet {ω | corCoarse μ k N ε C₀ K ω p r} ∧
        P {ω | ¬corCoarse μ k N ε C₀ K ω p r} ≤ ENNReal.ofReal (C * Real.exp (-(c * r))) := by
  have hW := (⟨hexp, hzero⟩ : AssumptionW 1 F)
  obtain ⟨dL, RL, hdL, hRL, hlower⟩ := corCoarse_measure_lower_pair_le F hW ε hε
  obtain ⟨C₀, DU, dU, hC₀, hDU, hdU, hupper⟩ := corCoarse_measure_upper_pair_le F hexp
  obtain ⟨a, dK, DK, ha, hdK, hDK, hkesten⟩ :=
    measure_exists_isPath_walkCost_le_mul_length_le F hW.2
  obtain ⟨B, hB, hnorm⟩ := locTest_timeConstant_le F hW
  let M := max 1 ⌈6 * B / a⌉₊
  let c := min dL (min dU dK) / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hM : 1 ≤ M := le_max_left _ _
  have hbudget : 6 * B ≤ a * (M : ℝ) := by
    have hm : 6 * B / a ≤ (M : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast (le_max_right 1 ⌈6 * B / a⌉₊))
    simpa only [mul_comm] using (div_le_iff₀ ha).mp hm
  have hrate : 2 * c ≤ dL ∧ 2 * c ≤ dU ∧ 2 * c ≤ dK := by
    have heq : 2 * c = min dL (min dU dK) := by dsimp [c]; ring
    rw [heq]
    exact ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨R, hR⟩ := eventually_atTop.mp (locTest_eventually_power_mul_exp_le
    (q := 1) zero_lt_one hc 4)
  let r₀ := max 1 ⌈max R RL⌉₊
  let K := M + 1
  refine ⟨81 * (1 + DK + DU), c, C₀, K, r₀, by positivity, hc, hC₀, by dsimp [K]; omega,
    le_max_left _ _, ?_⟩
  intro k N hk hN p hp r hr
  have hr₁ : 1 ≤ r := (le_max_left _ _).trans hr
  have hr₁' : (1 : ℝ) ≤ r := by exact_mod_cast hr₁
  have hcut : max R RL ≤ (r : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast ((le_max_right 1 ⌈max R RL⌉₊).trans hr))
  have hrR : R ≤ (r : ℝ) := (le_max_left _ _).trans hcut
  have hrL : RL ≤ (r : ℝ) := (le_max_right _ _).trans hcut
  have hrs : r ≤ K * r := Nat.le_mul_of_pos_left r (by dsimp [K]; omega)
  let A := corStripEdges k 0 N ∩ corInternalEdges (corBox k p (K * r))
  let L (x y : Vertex 1) : Set (Config 1) :=
    {ω | (corTimeIn A ω x y : EReal) < ((μ.val (point (y - x)) - ε * r : ℝ) : EReal)}
  let G (x : Vertex 1) : Set (Config 1) :=
    {ω | ∃ (y : Vertex 1) (γ : (latticeGraph 1).Walk x y), γ.IsPath ∧
      M * r ≤ γ.length ∧ (walkCost ω γ : ℝ) ≤ a * γ.length}
  let U (x y : Vertex 1) : Set (Config 1) :=
    {ω | corInStrip k 0 N x ∧ corInStrip k 0 N y ∧
      ENNReal.ofReal (C₀ * r) < corTimeIn A ω x y}
  let EL := {ω | ∃ x ∈ corBox k p r, ∃ y ∈ corBox k p r, ω ∈ L x y}
  let EG := {ω | ∃ x ∈ corBox k p r, ω ∈ G x}
  let EU := {ω | ∃ x ∈ corBox k p r, ∃ y ∈ corBox k p r, ω ∈ U x y}
  have hdecay {d s : ℝ} (hd : 2 * c ≤ d) (hs : (r : ℝ) ≤ s) :
      Real.exp (-(d * s)) ≤ Real.exp (-(2 * c * r)) := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul hd hs (Nat.cast_nonneg _) (by linarith))
  have habsorb {q : ℝ} (hq : 0 ≤ q) := corCoarse_absorb_box_count hr₁' hq hrR
    (fun x hx => by simpa only [Real.rpow_one] using hR x hx)
  have hL : P EL ≤ ENNReal.ofReal (81 * 1 * Real.exp (-(c * r))) := by
    refine (corCoarse_measure_box_pair_union_le P k p r L ?_).trans (habsorb zero_le_one)
    intro x hx y hy
    refine (hlower P hP μ hμ r hrL x y (corCoarse_chord_norm_le hk hx hy) A).trans
      (ENNReal.ofReal_le_ofReal ?_)
    simpa only [one_mul] using hdecay hrate.1 (le_refl (r : ℝ))
  have hU : P EU ≤ ENNReal.ofReal (81 * DU * Real.exp (-(c * r))) := by
    refine (corCoarse_measure_box_pair_union_le P k p r U ?_).trans (habsorb hDU.le)
    intro x hx y hy
    exact (hupper P hP hk hN hp hr₁ hrs x hx y hy).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hdecay hrate.2.1 (le_refl (r : ℝ))) hDU.le))
  have hG : P EG ≤ ENNReal.ofReal (81 * DK * Real.exp (-(c * r))) := by
    refine (corCoarse_measure_box_union_le P k p r G
      (a := ENNReal.ofReal (DK * Real.exp (-(2 * c * r)))) ?_).trans ?_
    · intro x _
      have hMr : (r : ℝ) ≤ ((M * r : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left r (by omega : 0 < M)
      exact (hkesten P hP x (M * r)).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hdecay hrate.2.2 hMr) hDK.le))
    · refine (mul_le_mul_left ?_ _).trans (habsorb hDK.le)
      exact ENNReal.ofReal_le_ofReal
        (pow_le_pow_right₀ (by linarith : 1 ≤ 2 * (r : ℝ) + 1) (by decide : 2 ≤ 4))
  have hsub : {ω | ¬ corCoarse μ k N ε C₀ K ω p r} ⊆ (EL ∪ EG) ∪ EU := by
    intro ω hbad
    by_contra hgood
    apply hbad
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx y hy
      exact le_of_not_gt fun h => hgood (Or.inl (Or.inl ⟨x, hx, y, hy, h⟩))
    · intro x hx y hy z hz w hw
      apply corCoarse_le_timeIn_of_forall_walkCost
      intro γ _
      have hlen : M * r ≤ γ.bypass.length := by
        have hlength := corCoarse_boundary_length_le hk hx hy γ.bypass
        simpa only [K, Nat.add_mul, one_mul, Nat.add_sub_cancel] using hlength
      have hchord : μ.val (point (w - z)) ≤ a * (γ.bypass.length : ℝ) := by
        rw [point_sub]
        calc
          _ ≤ B * ‖point w - point z‖ := hnorm P hP μ hμ z w
          _ ≤ B * (6 * (r : ℝ)) := mul_le_mul_of_nonneg_left
            (corCoarse_chord_norm_le hk hz hw) hB.le
          _ = (6 * B) * (r : ℝ) := by ring
          _ ≤ (a * M) * (r : ℝ) := mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg _)
          _ ≤ _ := by
            rw [mul_assoc, ← Nat.cast_mul]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlen) ha.le
      by_contra! hcheap
      have hloop : (walkCost ω γ.bypass : ℝ) ≤ (walkCost ω γ : ℝ) :=
        NNReal.coe_le_coe.mpr (walkCost_bypass_le ω γ)
      exact hgood (Or.inl (Or.inr ⟨x, hx, y, γ.bypass, γ.bypass_isPath, hlen,
        hloop.trans (hcheap.le.trans hchord)⟩))
    · intro x hx y hy hxs hys
      exact le_of_not_gt fun h => hgood (Or.inr ⟨x, hx, y, hy, hxs, hys, h⟩)
  refine ⟨measurableSet_corCoarse .., (measure_mono hsub).trans ?_⟩
  calc
    _ ≤ (P EL + P EG) + P EU :=
      (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ (ENNReal.ofReal (81 * 1 * Real.exp (-(c * r))) +
        ENNReal.ofReal (81 * DK * Real.exp (-(c * r)))) +
        ENNReal.ofReal (81 * DU * Real.exp (-(c * r))) := add_le_add (add_le_add hL hG) hU
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end FPPLattice

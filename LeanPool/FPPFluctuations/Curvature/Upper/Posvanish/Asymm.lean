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
public import LeanPool.FPPFluctuations.Curvature.Upper.Shape.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Upper.Posvanish.Origin
import LeanPool.FPPFluctuations.Curvature.Upper.Posvanish.Join
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Collapse
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Lower
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Regime
import LeanPool.FPPFluctuations.Curvature.Upper.Frame.Estimates
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Lattice.ScUpper.Join
import LeanPool.FPPFluctuations.Lattice.ScUpper.Vertical
import LeanPool.FPPFluctuations.Lattice.ScUpper.Probability
import LeanPool.FPPFluctuations.Lattice.ScTight.Minimum

/-! Vertical reconnection in the positive cost-to-width regime (pl:1204–1208). -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice MeasureTheory ProbabilityTheory
  Filter Set
open scoped NNReal ENNReal Topology

private theorem upper_posvanish_vertical_left (c : ScStripFrame) (μ : PtNorm 1)
    (ω : Config 1) (i : ℤ) (e : ℝ) (hw : 0 < c.width μ)
    (hcost : (passageTime ω 0 (vtx 0 i) : ℝ) ≤ μ.1 (pt2 0 1) * |(i : ℝ)| + e * c.Q) :
    c.reduced μ 0 (vtx 0 i) (passageTime ω 0 (vtx 0 i) : ℝ) ≤
      c.width μ / c.Q * (μ.1 (pt2 0 1) * |c.startHeight μ i| -
        c.secant μ * c.startHeight μ i) + e := by
  have hc : scLinear μ c.t (c.secant μ) (vtx 0 i) = c.secant μ * (i : ℝ) := by
    simp [scLinear, vtx]
  rw [ScStripFrame.reduced, sub_zero, hc, div_le_iff₀ c.hQ, ScStripFrame.startHeight,
    abs_div, abs_of_pos hw]
  calc
    _ ≤ μ.1 (pt2 0 1) * |(i : ℝ)| + e * c.Q - c.secant μ * (i : ℝ) :=
      sub_le_sub_right hcost _
    _ = _ := by field_simp [hw.ne', c.hQ.ne']; ring

private theorem upper_posvanish_vertical_right (c : ScStripFrame) (μ : PtNorm 1)
    (ω : Config 1) (y k : ℤ) (ht : c.t = (y : ℝ) / c.n) (e : ℝ) (hw : 0 < c.width μ)
    (hcost : (passageTime ω (vtx c.n k) (vtx c.n y) : ℝ) ≤
      μ.1 (pt2 0 1) * |((k - y : ℤ) : ℝ)| + e * c.Q) :
    c.reduced μ (vtx c.n k) (vtx c.n y) (passageTime ω (vtx c.n k) (vtx c.n y) : ℝ) ≤
      c.width μ / c.Q * (μ.1 (pt2 0 1) * |c.endHeight μ c.n k| +
        c.secant μ * c.endHeight μ c.n k) + e := by
  have hn : (c.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (zero_lt_one.trans_le c.hn))
  have hy : c.t * (c.n : ℝ) = y := by rw [ht, div_mul_cancel₀ _ hn]
  have hc : scLinear μ c.t (c.secant μ) (vtx c.n y - vtx c.n k) =
      -(c.secant μ * ((k - y : ℤ) : ℝ)) := by
    simp only [scLinear, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_self, Int.cast_zero,
      zero_mul, mul_zero, sub_zero, zero_add, Int.cast_sub]
    ring
  rw [ScStripFrame.reduced, hc, div_le_iff₀ c.hQ, ScStripFrame.endHeight, hy,
    abs_div, abs_of_pos hw, ← Int.cast_sub]
  calc
    _ ≤ μ.1 (pt2 0 1) * |((k - y : ℤ) : ℝ)| + e * c.Q - -(c.secant μ * ((k - y : ℤ) : ℝ)) :=
      sub_le_sub_right hcost _
    _ = _ := by field_simp [hw.ne', c.hQ.ne']; ring

private theorem upper_posvanish_asymm_parameters {d mv η B : ℝ} (hd₀ : 0 < d)
    (hdmv : d ≤ mv) (hη : 0 < η) (hB : 0 < B) :
    ∃ δ lam : ℝ, 0 < δ ∧ 4 * δ < d ∧ δ ≤ mv ∧ δ * (2 / d) * B ≤ η / 16 ∧
      0 < lam ∧ lam ≤ 1 ∧ 2 * ((mv - δ) * lam / d) + η / 8 ≤ η / 4 := by
  have hmv : 0 < mv := hd₀.trans_le hdmv
  let δ := min (d / 8) (η * d / (32 * B))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδd : 4 * δ < d := by
    have hh := min_le_left (d / 8) (η * d / (32 * B))
    linarith only [hh, hd₀]
  have hδmv : δ ≤ mv := by linarith only [hδd, hdmv, hδ]
  have hδerr : δ * (2 / d) * B ≤ η / 16 := by
    have hh := (le_div_iff₀ (show 0 < 32 * B by positivity)).1
      (min_le_right (d / 8) (η * d / (32 * B)))
    apply le_of_mul_le_mul_right _ hd₀
    calc
      (δ * (2 / d) * B) * d = δ * (32 * B) / 16 := by field_simp [hd₀.ne']; ring
      _ ≤ (η * d) / 16 := div_le_div_of_nonneg_right hh (by norm_num)
      _ = (η / 16) * d := by ring
  let lam := min 1 (η * d / (16 * (mv + 1)))
  have hlam : 0 < lam := lt_min zero_lt_one (by positivity)
  have hlam₁ : lam ≤ 1 := min_le_left _ _
  let U := 2 * ((mv - δ) * lam / d) + η / 8
  have hU : U ≤ η / 4 := by
    have hl := (le_div_iff₀ (show 0 < 16 * (mv + 1) by positivity)).1
      (min_le_right 1 (η * d / (16 * (mv + 1))))
    have hh : (mv - δ) * lam ≤ η / 16 * d := by
      have hh' := mul_le_mul_of_nonneg_right (show mv - δ ≤ mv + 1 by linarith only [hδ]) hlam.le
      linarith only [hh', hl]
    have hh' := (div_le_iff₀ hd₀).2 hh
    dsimp only [U]
    linarith only [hh']
  exact ⟨δ, lam, hδ, hδd, hδmv, hδerr, hlam, hlam₁, hU⟩

theorem upper_posvanish_asymm (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (X₀ : ℝ) (n : ℕ → ℕ) (A x : ℕ → ℝ) (y : ℕ → ℤ) (d : ℝ)
    (hA : Tendsto A atTop atTop) (hn : ∀ j, 1 ≤ n j) (hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
    (hy : ∀ j, |(y j : ℝ)| ≤ n j) (hreg : ∀ j, UpperRecordTail P μ ρ (n j) (A j))
    (hfail : ∀ j, ENNReal.ofReal (Real.exp (-x j)) <
      P {ω | envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / 4 <
        |(passageTime ω 0 (vtx (n j) (y j)) : ℝ) - n j * slopeCost μ ((y j : ℝ) / n j)|})
    (hd : Tendsto (fun j => envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
      upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) atTop (𝓝 d))
    (hd₀ : 0 < d) (hdmv : d ≤ μ.1 (pt2 0 1)) (η : ℝ) (hη : 0 < η) :
    Tendsto (fun j => P {ω | η * envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) <
        (passageTime ω 0 (vtx (n j) (y j)) : ℝ) - n j * slopeCost μ ((y j : ℝ) / n j)})
      atTop (𝓝 0) := by
  let t (j : ℕ) := (y j : ℝ) / n j
  let Q (j : ℕ) := envelopeB μ ρ (A j * x j) (n j) (t j)
  let w (j : ℕ) := upperWidth μ ρ (A j * x j) (n j) (t j)
  let p (j : ℕ) := upperSecant μ ρ (A j * x j) (n j) (t j)
  have hN : Tendsto (fun j => (n j : ℝ) / ((1 + (0 : ℤ) * t j) * n j)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun j => ?_
    simp only [Int.cast_zero, zero_mul, add_zero, one_mul]
    exact (div_self (Nat.cast_ne_zero.mpr (ne_of_gt (zero_lt_one.trans_le (hn j))))).symm
  have hσ : ((0 : ℤ) = 0 ∧ (0 < d ∨ ∀ j, |p j| ≤ 7 / 8 * μ.1 (pt2 0 1))) ∨
      (d = 0 ∧ ∀ j, 7 / 8 * μ.1 (pt2 0 1) < |p j| ∧
        ((0 : ℤ) : ℝ) = SignType.sign (t j)) := Or.inl ⟨rfl, Or.inl hd₀⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, hQTop, hwTop, hregime⟩ :=
    upper_tight_regime F hF P hP μ hμ ρ hρ hρ' X₀ n A x y 0 d
      hA hn hx hy hreg hfail hd hσ n 1 zero_lt_one hN
  obtain ⟨C, hC, hcollapse⟩ := upper_collapse_asymm F hF P hP μ hμ ρ hρ hρ'
    X₀ n A x y 0 d hA hn hx hy hreg hfail hd hσ n 1 zero_lt_one hN rfl hd₀
  refine sc_upper_tendsto_zero fun ε hε => ?_
  obtain ⟨Z, hwindow⟩ := hcollapse (ε / 8) (by positivity)
  obtain ⟨J, _, hJ⟩ := upper_tight_lower_bound F hF P hP μ hμ ρ hρ hρ'
    X₀ n A x y 0 d hA hn hx hy hreg hfail hd hσ n 1 zero_lt_one hN (ε / 8) (by positivity)
  let B := 4 * (2 * C + max 0 Z)
  have hB : 0 < B := by dsimp [B]; positivity
  let mv := μ.1 (pt2 0 1)
  obtain ⟨δ, lam, hδ, hδd, hδmv, hδerr, hlam, hlam₁, hU⟩ :=
    upper_posvanish_asymm_parameters hd₀ hdmv hη hB
  let U := 2 * ((mv - δ) * lam / d) + η / 8
  let mode := ScPenaltyChoice.asymm δ
  have hm : (0 : ℤ) = 0 ∧ 0 < δ ∧ 4 * δ < d := ⟨rfl, hδ, hδd⟩
  let φ (j : ℕ) := upperPenalty μ mode lam (p j) (w j / Q j)
  have hc := upper_posvanish_origin_tail F hF P hP μ hμ ρ hρ hρ'
    X₀ n A x y 0 d hA hn hx hy hreg hfail hd hσ n 1 zero_lt_one hN mode lam hlam hlam₁
    hm (η / 8) (by positivity)
  obtain ⟨_, _, hpen⟩ := upper_penalty_estimates F hF P hP μ hμ ρ hρ hρ'
    X₀ n A x y 0 d hA hn hx hy hreg hfail hd hσ mode lam hlam hlam₁ hm
  let B' := B * (2 / d)
  have hB' : 0 < B' := by dsimp [B']; positivity
  let e := η / 8
  have he : 0 < e := by dsimp [e]; positivity
  have hv₁ := sc_upper_vertical_tendsto F hF.assumptionW
    P hP μ hμ Q hQTop (fun _ => 0) (fun _ => 0) B' hB' e he
  have hv₂ := sc_upper_vertical_tendsto F hF.assumptionW
    P hP μ hμ Q hQTop (fun j => (n j : ℤ)) y B' hB' e he
  have hε₄ : 0 < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.mpr (by positivity)
  filter_upwards [hwindow δ lam hδ hδd hlam hlam₁, hJ, hc.eventually_lt_const hε₄, hpen, hregime,
    hv₁.eventually_lt_const hε₄, hv₂.eventually_lt_const hε₄, hwTop.eventually_ge_atTop 1,
    hd.eventually_const_lt (half_lt_self hd₀)] with j hwin hJj hcent hpenj hj hvleft hvright hw₁ hjd
  let b : ScStripFrame := ⟨n j, hn j, t j, Q j, hj.2.2.2.2.1⟩
  have hbW : b.width μ = w j := rfl
  have hbp : b.secant μ = p j := rfl
  have hwpos : 0 < b.width μ := by
    rw [hbW]
    simpa only [Int.cast_zero, zero_mul, add_zero, div_one] using hj.2.2.2.2.2.1
  let W := b.width μ
  have hwQ : W / b.Q ≤ 2 / d := by
    have hh := (lt_div_iff₀ hwpos).1 hjd
    apply (div_le_iff₀ b.hQ).2
    calc
      W ≤ (2 * b.Q) / d := (le_div_iff₀ hd₀).2 (by linarith only [hh])
      _ = (2 / d) * b.Q := by ring
  have hN₂ : 2 ≤ n j := hj.2.2.2.2.2.2.1
  let S (i k : ℤ) := |b.startHeight μ i| + |b.endHeight μ b.n k|
  let pen (i k : ℤ) := φ j 0 (b.startHeight μ i) + φ j 1 (b.endHeight μ b.n k)
  let cross (ω : Config 1) := upperPenalized μ 0 b.t (b.secant μ) b.Q W 0 b.n (φ j 0) (φ j 1) ω 0 0
  let ker (ω : Config 1) (i k : ℤ) := upperStripKernel μ 0 b.t (b.secant μ) b.Q 0 b.n ω i k
  let E := {ω | ∃ i k, ker ω i k + (pen i k : EReal) = cross ω ∧
    C * lam + C / W + Z < 1 / 4 * S i k}
  let G := {ω | ¬ ∀ i k, ((-J - S i k / 4 : ℝ) : EReal) ≤ ker ω i k}
  have hφ₀ : φ j 0 = scPenAsym mv δ lam (p j) (w j / Q j) 1 := by
    change scPenAsym mv δ lam (p j) (w j / Q j) (if (0 : Fin 2) = 0 then 1 else -1) = _
    rw [ite_eq_left rfl]
  have hφ₁ : φ j 1 = scPenAsym mv δ lam (p j) (w j / Q j) (-1) := by
    change scPenAsym mv δ lam (p j) (w j / Q j) (if (1 : Fin 2) = 0 then 1 else -1) = _
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  have hE : P E ≤ ENNReal.ofReal (ε / 8) := by
    simp only [E, ker, cross, pen, S, W, ScStripFrame.startHeight, ScStripFrame.endHeight, hbW, hbp,
      hφ₀, hφ₁]
    simpa only [Int.cast_zero, zero_mul, add_zero, div_one] using hwin
  have hG : P G ≤ ENNReal.ofReal (ε / 8) := by
    simp only [G, ker, S, ScStripFrame.startHeight, ScStripFrame.endHeight, hbW, hbp]
    simpa only [Int.cast_zero, zero_mul, add_zero, div_one] using hJj
  have hEG : P (E ∪ G) ≤ ENNReal.ofReal (ε / 4) := by
    refine (measure_union_le E G).trans ((add_le_add hE hG).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hcent' : P {ω | (U : EReal) < cross ω} ≤ ENNReal.ofReal (ε / 4) := hcent.le
  refine sc_upper_measure_four P ε hε.le ?_ hEG hcent' hvleft.le hvright.le
  apply Eventually.of_forall
  intro ω hbad
  by_contra hb
  obtain ⟨hEG', hrest⟩ := not_or.mp hb
  obtain ⟨hwinGood, hG'⟩ := not_or.mp hEG'
  obtain ⟨hcentGood, hrest⟩ := not_or.mp hrest
  obtain ⟨hleftGood, hrightGood⟩ := not_or.mp hrest
  have hlow i k := (not_not.mp hG') i k
  obtain ⟨i, k, hmin⟩ := upper_posvanish_attains μ 0 (by norm_num) b.t (b.secant μ) b.Q W
    (by simpa only [Int.cast_zero, zero_mul, add_zero, div_one] using hwpos)
    b.n hN₂ ω (φ j 0) (φ j 1) (fun s => (hpenj s).1) (fun s => (hpenj s).2.1) J
    (by simpa only [ker, S, W, ScStripFrame.startHeight, ScStripFrame.endHeight,
      Int.cast_zero, zero_mul, add_zero, div_one] using hlow)
  have hmin' : ker ω i k + (pen i k : EReal) = cross ω := by
    simpa only [ker, cross, pen, W, ScStripFrame.startHeight, ScStripFrame.endHeight,
      Int.cast_zero, zero_mul, add_zero, div_one] using hmin
  have hS : S i k ≤ B := by
    have hh := not_lt.mp (fun h => hwinGood ⟨i, k, hmin', h⟩)
    have hw₁' : 1 ≤ W := by
      change 1 ≤ b.width μ
      rw [hbW]
      simpa only [Int.cast_zero, zero_mul, add_zero, div_one] using hw₁
    have hCw : C / W ≤ C := div_le_self hC.le hw₁'
    have hCl : C * lam ≤ C := mul_le_of_le_one_right hC.le hlam₁
    change C * lam + C / W + Z ≥ 1 / 4 * S i k at hh
    dsimp only [B]
    linarith only [hh, hCw, hCl, le_max_right 0 Z]
  have hy : b.t * (b.n : ℝ) = y j := by
    rw [show b.t = (y j : ℝ) / b.n from rfl, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (ne_of_gt
      (zero_lt_one.trans_le b.hn)))]
  have hs₀ : |(i : ℝ)| = W * |b.startHeight μ i| := by
    rw [ScStripFrame.startHeight, abs_div, abs_of_pos hwpos]
    field_simp [hwpos.ne']
    rfl
  have hs₁ : |((k - y j : ℤ) : ℝ)| = W * |b.endHeight μ b.n k| := by
    rw [ScStripFrame.endHeight, hy, abs_div, abs_of_pos hwpos, Int.cast_sub]
    field_simp [hwpos.ne']
    rfl
  have hwidth : W ≤ (2 / d) * b.Q := (div_le_iff₀ b.hQ).1 hwQ
  have hphysical (u : ℝ) (hu : 0 ≤ u) (huB : u ≤ B) : W * u ≤ B' * b.Q := calc
    _ ≤ ((2 / d) * b.Q) * u := mul_le_mul_of_nonneg_right hwidth hu
    _ ≤ ((2 / d) * b.Q) * B := mul_le_mul_of_nonneg_left huB (mul_nonneg (by positivity) b.hQ.le)
    _ = _ := by dsimp [B']; ring
  have hl : (passageTime ω 0 (vtx 0 i) : ℝ) ≤ mv * |(i : ℝ)| + e * b.Q := by
    apply not_lt.mp
    intro h
    apply hleftGood
    refine ⟨i, ?_, ?_⟩
    · rw [hs₀]
      exact hphysical _ (abs_nonneg _) ((le_add_of_nonneg_right (abs_nonneg _)).trans hS)
    · simpa only [zero_add, show vtx 0 0 = 0 from rfl] using h
  have hr : (passageTime ω (vtx b.n k) (vtx b.n (y j)) : ℝ) ≤
      mv * |((k - y j : ℤ) : ℝ)| + e * b.Q := by
    apply not_lt.mp
    intro h
    apply hrightGood
    refine ⟨k - y j, ?_, ?_⟩
    · rw [hs₁]
      exact hphysical _ (abs_nonneg _) ((le_add_of_nonneg_left (abs_nonneg _)).trans hS)
    · rw [show y j + (k - y j) = k by omega, passageTime_symm]
      exact h
  have hp : ker ω i k + (pen i k : EReal) ≤ (U : EReal) :=
    hmin'.le.trans (le_of_not_gt hcentGood)
  have hlred := upper_posvanish_vertical_left b μ ω i e hwpos hl
  have hrred := upper_posvanish_vertical_right b μ ω (y j) k rfl e hwpos hr
  have hzero (l : ℤ) (m : ℤ) : corVtx 0 l m = vtx l m := by simp [corVtx, vtx]
  have htr : translate (0 : Vertex 1) ω = ω := translate_zero ω
  have hjoint := upper_posvanish_join μ 0 (by norm_num) b.t (b.secant μ) b.Q b.hQ b.n hN₂ ω
    0 (vtx b.n (y j)) i k _ _ (pen i k) U
    (by simpa only [hzero, zero_add, sub_zero, ScStripFrame.reduced] using
      (div_le_iff₀ b.hQ).mp hlred)
    (by simpa only [hzero, zero_add, ScStripFrame.reduced] using (div_le_iff₀ b.hQ).mp hrred)
    (by simpa only [htr] using hp)
  have hcorr := sc_upper_asymm_penalty_correction b μ hδmv (w := b.width μ) hwpos.le rfl lam
    (b.startHeight μ i) (b.endHeight μ b.n k)
  have hδS : δ * (b.width μ / b.Q) * S i k ≤ η / 16 := calc
    _ ≤ δ * (2 / d) * B :=
      mul_le_mul (mul_le_mul_of_nonneg_left hwQ hδ.le) hS (by dsimp [S]; positivity) (by positivity)
    _ ≤ _ := hδerr
  let L := b.width μ / b.Q * (mv * |b.startHeight μ i| - b.secant μ * b.startHeight μ i)
  let R := b.width μ / b.Q * (mv * |b.endHeight μ b.n k| + b.secant μ * b.endHeight μ b.n k)
  let correction := δ * (b.width μ / b.Q) * S i k
  have hc' : L + R - pen i k ≤ correction := by
    apply (sub_le_iff_le_add).2
    rw [add_comm correction (pen i k)]
    change _ ≤ φ j 0 (b.startHeight μ i) + φ j 1 (b.endHeight μ b.n k) + correction
    rw [hφ₀, hφ₁, ← hbp, ← hbW]
    exact hcorr
  have hjoint' : ((passageTime ω 0 (vtx b.n (y j)) : ℝ) - scLinear μ b.t (b.secant μ) (vtx b.n (y
    j))) / b.Q ≤ η := by
    change _ ≤ L + e + (R + e) + U - pen i k at hjoint
    calc
      _ ≤ _ := hjoint
      _ = (L + R - pen i k) + (e + e) + U := by ring
      _ ≤ η / 16 + (e + e) + η / 4 := add_le_add (add_le_add (hc'.trans hδS) le_rfl) hU
      _ ≤ η := by dsimp only [e]; linarith only [hη]
  rw [sc_upper_linear_full b μ (y j) rfl,
    div_le_iff₀ b.hQ] at hjoint'
  exact (not_lt_of_ge hjoint') hbad

end FPPCurvature

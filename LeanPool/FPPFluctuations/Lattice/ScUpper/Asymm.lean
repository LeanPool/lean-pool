/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
import LeanPool.FPPFluctuations.Lattice.ScUpper.Join
import LeanPool.FPPFluctuations.Lattice.ScUpper.Probability
import LeanPool.FPPFluctuations.Lattice.ScUpper.Vertical
import LeanPool.FPPFluctuations.Lattice.ScTight
import LeanPool.FPPFluctuations.Lattice.ScTight.Minimum
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Upper deviations when the cost-to-width ratio has a positive limit. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

private theorem sc_upper_vertical_reduced_left (c : ScStripFrame) (μ : PtNorm 1)
    (ω : Config 1) (i : ℤ) (e : ℝ) (hw : 0 < c.width μ)
    (hcost : (passageTime ω 0 (vtx 0 i) : ℝ) ≤ μ.val (pt2 0 1) * |(i : ℝ)| + e * c.Q) :
    c.reduced μ 0 (vtx 0 i) (passageTime ω 0 (vtx 0 i) : ℝ) ≤
      c.width μ / c.Q * (μ.val (pt2 0 1) * |c.startHeight μ i| -
        c.secant μ * c.startHeight μ i) + e := by
  have hc : scLinear μ c.t (c.secant μ) (vtx 0 i) = c.secant μ * (i : ℝ) := by
    simp [scLinear, vtx]
  rw [ScStripFrame.reduced, sub_zero, hc, div_le_iff₀ c.hQ, ScStripFrame.startHeight,
    abs_div, abs_of_pos hw]
  calc
    _ ≤ μ.val (pt2 0 1) * |(i : ℝ)| + e * c.Q - c.secant μ * (i : ℝ) :=
      sub_le_sub_right hcost _
    _ = _ := by field_simp [hw.ne', c.hQ.ne']; ring

private theorem sc_upper_vertical_reduced_right (c : ScStripFrame) (μ : PtNorm 1)
    (ω : Config 1) (y k : ℤ) (ht : c.t = (y : ℝ) / c.n) (e : ℝ) (hw : 0 < c.width μ)
    (hcost : (passageTime ω (vtx c.n k) (vtx c.n y) : ℝ) ≤
      μ.val (pt2 0 1) * |((k - y : ℤ) : ℝ)| + e * c.Q) :
    c.reduced μ (vtx c.n k) (vtx c.n y) (passageTime ω (vtx c.n k) (vtx c.n y) : ℝ) ≤
      c.width μ / c.Q * (μ.val (pt2 0 1) * |c.endHeight μ c.n k| +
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
    _ ≤ μ.val (pt2 0 1) * |((k - y : ℤ) : ℝ)| + e * c.Q - -(c.secant μ * ((k - y : ℤ) : ℝ)) :=
      sub_le_sub_right hcost _
    _ = _ := by field_simp [hw.ne', c.hQ.ne']; ring

theorem sc_upper_asymm_tendsto
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2)
    (X₀ : ℝ) (hX₀ : 1 ≤ X₀) (c : ℕ → ScStripFrame) (A x : ℕ → ℝ)
    (y : ℕ → ℤ) (hty : ∀ j, (c j).t = (y j : ℝ) / (c j).n)
    (ht : ∀ j, |(c j).t| ≤ 2) (hA : ∀ j, 1 ≤ A j) (hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
    (hreg : ∀ j, ScRecordTail P μ ρ (c j).n (A j))
    (hQ : ∀ j, (c j).Q = envelopeB μ ρ (A j * x j) (c j).n (c j).t)
    (hn : Tendsto (fun j => (c j).n) atTop atTop)
    (hw : Tendsto (fun j => (c j).width μ / (c j).n) atTop (𝓝 0))
    (hwTop : Tendsto (fun j => (c j).width μ) atTop atTop)
    (hQTop : Tendsto (fun j => (c j).Q) atTop atTop)
    (d : ℝ) (hd₀ : 0 < d) (hdmv : d ≤ μ.val (pt2 0 1))
    (hd : Tendsto (fun j => (c j).Q / (c j).width μ) atTop (𝓝 d))
    (hcentral : ∀ δ lam : ℝ, 0 < δ → 4 * δ < d → 0 < lam → lam ≤ 1 →
      ∀ e : ℝ, 0 < e → Tendsto (fun j => P {ω |
        ((2 * ((μ.val (pt2 0 1) - δ) * lam / d) + e : ℝ) : EReal) <
          (c j).penalized μ 0 (c j).n ((c j).penalty μ (.asymm δ) lam) ω 0}) atTop (𝓝 0))
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun j => P {ω | η * (c j).Q <
      (passageTime ω 0 (vtx (c j).n (y j)) : ℝ) - (c j).n * slopeCost μ (c j).t}) atTop (𝓝 0) := by
  let N (j : ℕ) := (c j).n
  have hN : Tendsto (fun j => (N j : ℝ) / (c j).n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun j => ?_
    exact (div_self (Nat.cast_ne_zero.mpr (ne_of_gt (zero_lt_one.trans_le (c j).hn)))).symm
  have hwpos (j : ℕ) : 0 < (c j).width μ := (c j).sc_tight_width_pos μ
  have hpar := sc_penalized_endpoint_collapse_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
    X₀ hX₀ c A x ht hA hx hreg hQ hn hw N 1 zero_lt_one hN d hd
  obtain ⟨C, hC, hcollapse⟩ := hpar
  refine sc_upper_tendsto_zero fun ε hε => ?_
  obtain ⟨Z, hZ, hwindow⟩ := hcollapse (ε / 4) (by positivity)
  let B := 4 * (2 * C + Z)
  have hB : 0 < B := by dsimp [B]; positivity
  let mv := μ.val (pt2 0 1)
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
  let mode := ScPenaltyChoice.asymm δ
  have hm : 0 < δ ∧ 4 * δ < d := ⟨hδ, hδd⟩
  let φ (j : ℕ) := (c j).penalty μ mode lam
  have hc := hcentral δ lam hδ hδd hlam hlam₁ (η / 8) (by positivity)
  obtain ⟨_, Urepr, _, hatt, _, _⟩ := sc_exists_penalized_tight_of_atom_lt_half
    F hexp hatom P hP μ hμ ρ hρ hρ' X₀ hX₀ c A x ht hA hx hreg hQ hn hw N 1 zero_lt_one hN
    d hd mode lam hlam hlam₁ hm
  let B' := B * (2 / d)
  have hB' : 0 < B' := by dsimp [B']; positivity
  let e := η / 8
  have he : 0 < e := by dsimp [e]; positivity
  have hv₁ := sc_upper_vertical_tendsto F (assumptionW_of_atom_lt_half F hexp hatom)
    P hP μ hμ (fun j => (c j).Q) hQTop (fun _ => 0) (fun _ => 0) B' hB' e he
  have hv₂ := sc_upper_vertical_tendsto F (assumptionW_of_atom_lt_half F hexp hatom)
    P hP μ hμ (fun j => (c j).Q) hQTop (fun j => (c j).n) y B' hB' e he
  have hε₄ : 0 < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.mpr (by positivity)
  filter_upwards [hwindow mode lam hlam hlam₁ hm, hc.eventually_lt_const hε₄, hatt,
    hv₁.eventually_lt_const hε₄, hv₂.eventually_lt_const hε₄, hwTop.eventually_ge_atTop 1,
    hd.eventually_const_lt (half_lt_self hd₀)] with j hwin hcent ha hvleft hvright hw₁ hjd
  let b := c j
  let w := b.width μ
  have hwQ : w / b.Q ≤ 2 / d := by
    have hh := (lt_div_iff₀ (hwpos j)).1 hjd
    apply (div_le_iff₀ b.hQ).2
    calc
      w ≤ (2 * b.Q) / d := (le_div_iff₀ hd₀).2 (by linarith only [hh])
      _ = (2 / d) * b.Q := by ring
  refine sc_upper_measure_four P ε hε.le ?_ hwin hcent.le hvleft.le hvright.le
  filter_upwards [ha.1] with ω hω hbad
  by_contra hgood
  obtain ⟨hwinGood, hrest⟩ := not_or.mp hgood
  obtain ⟨hcentGood, hrest⟩ := not_or.mp hrest
  obtain ⟨hleftGood, hrightGood⟩ := not_or.mp hrest
  obtain ⟨hrep, i, k, hk⟩ := hω 0
  have hmin : b.penaltyPair μ 0 b.n (φ j) ω 0 i k = b.penalized μ 0 b.n (φ j) ω 0 :=
    hk.trans hrep.symm
  let S := |b.startHeight μ i| + |b.endHeight μ b.n k|
  have hS : S ≤ B := by
    have hh := not_lt.mp (fun h => hwinGood ⟨i, k, hmin, h⟩)
    have hCw : C / w ≤ C := div_le_self hC.le hw₁
    have hCl : C * lam ≤ C := mul_le_of_le_one_right hC.le hlam₁
    change C * lam + C / w + Z ≥ S / 4 at hh
    dsimp only [B]
    linarith only [hh, hCw, hCl]
  have hy : b.t * (b.n : ℝ) = y j := by
    rw [hty j, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (ne_of_gt (zero_lt_one.trans_le b.hn)))]
  have hs₀ : |(i : ℝ)| = w * |b.startHeight μ i| := by
    rw [ScStripFrame.startHeight, abs_div, abs_of_pos (hwpos j)]
    field_simp [(hwpos j).ne']
    rfl
  have hs₁ : |((k - y j : ℤ) : ℝ)| = w * |b.endHeight μ b.n k| := by
    rw [ScStripFrame.endHeight, hy, abs_div, abs_of_pos (hwpos j), Int.cast_sub]
    field_simp [(hwpos j).ne']
    rfl
  have hwidth : w ≤ (2 / d) * b.Q := (div_le_iff₀ b.hQ).1 hwQ
  have hphysical (u : ℝ) (hu : 0 ≤ u) (huB : u ≤ B) : w * u ≤ B' * b.Q := calc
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
  have hp : b.penaltyPair μ 0 b.n (φ j) ω 0 i k ≤ (U : EReal) :=
    hmin.le.trans (le_of_not_gt hcentGood)
  have hlred := sc_upper_vertical_reduced_left b μ ω i e (hwpos j) hl
  have hrred := sc_upper_vertical_reduced_right b μ ω (y j) k (hty j) e (hwpos j) hr
  have hjoint := sc_upper_join_le b μ ω 0 (vtx b.n (y j)) b.n i k (φ j) 0
    (by simpa only [zero_add] using hlred) (by simpa only [zero_add] using hrred) hp
  have hcorr := sc_upper_asymm_penalty_correction b μ hδmv (w := b.width μ) (hwpos j).le rfl lam
    (b.startHeight μ i) (b.endHeight μ b.n k)
  have hδS : δ * (b.width μ / b.Q) * S ≤ η / 16 := calc
    _ ≤ δ * (2 / d) * B :=
      mul_le_mul (mul_le_mul_of_nonneg_left hwQ hδ.le) hS (by dsimp [S]; positivity) (by positivity)
    _ ≤ _ := hδerr
  let L := b.width μ / b.Q * (mv * |b.startHeight μ i| - b.secant μ * b.startHeight μ i)
  let R := b.width μ / b.Q * (mv * |b.endHeight μ b.n k| + b.secant μ * b.endHeight μ b.n k)
  let pen := (φ j) 0 (b.startHeight μ i) + (φ j) 1 (b.endHeight μ b.n k)
  let correction := δ * (b.width μ / b.Q) * S
  have hc' : L + R - pen ≤ correction :=
    (sub_le_iff_le_add).2 (by simpa only [add_comm correction pen] using hcorr)
  have hjoint' : b.reduced μ 0 (vtx b.n (y j)) (passageTime ω 0 (vtx b.n (y j)) : ℝ) ≤ η := by
    simp only [PiLp.zero_apply, sub_zero] at hjoint
    change _ ≤ L + e + (R + e) + U - pen at hjoint
    calc
      _ ≤ _ := hjoint
      _ = (L + R - pen) + (e + e) + U := by ring
      _ ≤ η / 16 + (e + e) + η / 4 := add_le_add (add_le_add (hc'.trans hδS) le_rfl) hU
      _ ≤ η := by dsimp only [e]; linarith only [hη]
  rw [ScStripFrame.reduced, sub_zero, sc_upper_linear_full b μ (y j) (hty j),
    div_le_iff₀ b.hQ] at hjoint'
  exact (not_lt_of_ge hjoint') hbad

end FPPLattice

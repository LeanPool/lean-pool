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
import LeanPool.FPPFluctuations.Curvature.Upper.Posvanish.Cut
import LeanPool.FPPFluctuations.Curvature.Upper.Cell.Connect
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Collapse
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Lower
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Penalty
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Regime
import LeanPool.FPPFluctuations.Curvature.Upper.Frame.Estimates
import LeanPool.FPPFluctuations.Curvature.Upper.Local.Geometry
import LeanPool.FPPFluctuations.Lattice.ScUpper.Join
import LeanPool.FPPFluctuations.Lattice.ScUpper.Probability
import LeanPool.FPPFluctuations.Lattice.ScTight.TestWalk
import LeanPool.FPPFluctuations.Lattice.ScCell.Estimate
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! Mid-strip cuts and connector estimates in the zero cost-to-width regime (pl:1197–1201). -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice MeasureTheory ProbabilityTheory
  Filter Set
open scoped NNReal ENNReal Topology

private theorem upper_posvanish_connector_parameters {C θ ρ η ε : ℝ} (hρ : 0 < ρ)
    (hη : 0 < η) (hε : 0 < ε) :
    ∃ v τ : ℝ, 1 ≤ v ∧ 0 < τ ∧ τ < 1 / 4 ∧ C * Real.exp (-v) ≤ ε / 4 ∧
      C * θ * τ + C * τ ^ ρ * v ^ 2 ≤ η / 4 := by
  have hp : Tendsto (fun v => C * Real.exp (-v)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := C)).mul Real.tendsto_exp_neg_atTop_nhds_zero
  have h := (eventually_ge_atTop (1 : ℝ)).and (hp.eventually_lt_const (show 0 < ε / 4 by
    positivity))
  obtain ⟨v, hv, hve⟩ := h.exists
  have hc : Continuous (fun r : ℝ => C * θ * r + C * r ^ ρ * v ^ 2) :=
    (continuous_const.mul continuous_id).add
      ((continuous_const.mul (Real.continuous_rpow_const hρ.le)).mul continuous_const)
  have ht : Tendsto (fun r : ℝ => C * θ * r + C * r ^ ρ * v ^ 2) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero, Real.zero_rpow hρ.ne', zero_mul, add_zero] using hc.tendsto 0
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually_lt_const (show 0 < η / 4 by positivity))
  let τ := min (r / 2) (1 / 8)
  have hτ : 0 < τ := lt_min (half_pos hr) (by norm_num)
  have hτr : τ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hτ' : τ < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  exact ⟨v, τ, hv, hτ, hτ', hve.le, (hr' (by rwa [Real.dist_eq, sub_zero, abs_of_pos hτ])).le⟩

private theorem upper_posvanish_connector_threshold {C θ ρ a τ v x : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (haτ : a ≤ τ) (hv : 1 ≤ v) (hx : 1 ≤ x) :
    C * θ * a + C * a ^ ρ * max (v / x) ((v / x) ^ 2) ≤
      C * θ * τ + C * τ ^ ρ * v ^ 2 := by
  have hvx := div_le_self (zero_le_one.trans hv) hx
  have hvx₀ : 0 ≤ v / x := div_nonneg (zero_le_one.trans hv) (zero_le_one.trans hx)
  have hvv : v ≤ v ^ 2 := by nlinarith only [hv]
  have hmax := max_le (hvx.trans hvv) (pow_le_pow_left₀ hvx₀ hvx 2)
  exact add_le_add (mul_le_mul_of_nonneg_left haτ (mul_nonneg hC hθ))
    (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha haτ hρ) hC) hmax
      ((sq_nonneg _).trans (le_max_right _ _)) (mul_nonneg hC (Real.rpow_nonneg (ha.trans haτ) _)))

private theorem upper_posvanish_symm_penalty_parameters {η R L : ℝ}
    (hη : 0 < η) (hR : 0 < R) :
    ∃ M lam : ℝ, 1 ≤ M ∧ 0 < lam ∧ lam ≤ 1 ∧ L ≤ (M - 1 / 4) * R / 3 ∧
      2 * (M * lam) ≤ η / 8 ∧ 2 * M * lam ≤ (M - 1 / 4) * R / 3 := by
  let B := max L 0
  let M := 1 + 3 * B / R
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have hMp : 0 < M := zero_lt_one.trans_le hM
  have hMsub : 0 < M - 1 / 4 := by linarith only [hM]
  have hMZ : L ≤ (M - 1 / 4) * R / 3 := by
    have hB : B ≤ (M - 1 / 4) * R / 3 := by
      dsimp only [M]
      rw [add_sub_right_comm, add_mul, div_mul_cancel₀ _ hR.ne']
      linarith only [hR]
    exact (le_max_left L 0).trans hB
  let lam := min 1 (min (η / (16 * M)) ((M - 1 / 4) * R / (6 * M)))
  have hlam : 0 < lam := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hlam₁ : lam ≤ 1 := min_le_left _ _
  have hlamCost : 2 * (M * lam) ≤ η / 8 := by
    have hl : lam ≤ η / (16 * M) := (min_le_right _ _).trans (min_le_left _ _)
    have hl' := (le_div_iff₀ (show 0 < 16 * M by positivity)).1 hl
    linarith only [hl']
  have hlamMass : 2 * M * lam ≤ (M - 1 / 4) * R / 3 := by
    have hl : lam ≤ (M - 1 / 4) * R / (6 * M) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hl' := (le_div_iff₀ (show 0 < 6 * M by positivity)).1 hl
    linarith only [hl']
  exact ⟨M, lam, hM, hlam, hlam₁, hMZ, hlamCost, hlamMass⟩

private theorem upper_posvanish_symm_connector_cell {θ a τ Cw W n R z e : ℝ}
    (hθ : 0 < θ) (hτ : 0 < τ) (ha : τ / 2 ≤ a) (hn : 0 < n)
    (hWn : W ≤ Cw * n) (hR : R = θ * τ / (8 * max 1 Cw))
    (hz : |z| ≤ R) (he : |e| ≤ R) : |z + e| ≤ θ * a ∧ (W / n) * |z + e| ≤ θ * a := by
  have hze := (abs_add_le z e).trans (add_le_add hz he)
  have hRa : max 1 Cw * (R + R) ≤ θ * a := by
    have hh := mul_le_mul_of_nonneg_left ha hθ.le
    have hR' : max 1 Cw * (R + R) = θ * τ / 4 := by
      rw [hR]
      field_simp [ne_of_gt (show 0 < max 1 Cw by positivity)]
      ring
    rw [hR']
    linarith only [hh, mul_pos hθ hτ]
  have hbound := ((div_le_iff₀ hn).mpr hWn).trans (le_max_right 1 Cw)
  exact ⟨(le_mul_of_one_le_left (abs_nonneg _) (le_max_left 1 Cw)).trans
      ((mul_le_mul_of_nonneg_left hze (by positivity)).trans hRa),
    (mul_le_mul hbound hze (abs_nonneg _) (by positivity)).trans hRa⟩

theorem upper_posvanish_symm (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (X₀ : ℝ) (n : ℕ → ℕ) (A x : ℕ → ℝ) (y : ℕ → ℤ) (σ : ℤ)
    (hA : Tendsto A atTop atTop) (hn : ∀ j, 1 ≤ n j) (hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
    (hy : ∀ j, |(y j : ℝ)| ≤ n j) (hreg : ∀ j, UpperRecordTail P μ ρ (n j) (A j))
    (hfail : ∀ j, ENNReal.ofReal (Real.exp (-x j)) <
      P {ω | envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / 4 <
        |(passageTime ω 0 (vtx (n j) (y j)) : ℝ) - n j * slopeCost μ ((y j : ℝ) / n j)|})
    (hd : Tendsto (fun j => envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
      upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) atTop (𝓝 0))
    (hσ : (σ = 0 ∧ (∀ j, |upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)| ≤
        7 / 8 * μ.1 (pt2 0 1))) ∨
      (∀ j, 7 / 8 * μ.1 (pt2 0 1) <
        |upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)| ∧
        (σ : ℝ) = SignType.sign ((y j : ℝ) / n j)))
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun j => P {ω | η * envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) <
        (passageTime ω 0 (vtx (n j) (y j)) : ℝ) - n j * slopeCost μ ((y j : ℝ) / n j)})
      atTop (𝓝 0) := by
  let t (j : ℕ) := (y j : ℝ) / n j
  let Z (j : ℕ) := A j * x j
  let Q (j : ℕ) := envelopeB μ ρ (Z j) (n j) (t j)
  let w (j : ℕ) := upperWidth μ ρ (Z j) (n j) (t j)
  let p (j : ℕ) := upperSecant μ ρ (Z j) (n j) (t j)
  let Λ (j : ℕ) := 1 + (σ : ℝ) * t j
  let W (j : ℕ) := w j / Λ j
  let r (j : ℕ) := vtx (n j) (y j)
  let ℓ (j : ℕ) := max 1 (corColumn σ (r j)).toNat
  have hσ' : (σ = 0 ∧ ((0 : ℝ) < 0 ∨ ∀ j, |p j| ≤ 7 / 8 * μ.1 (pt2 0 1))) ∨
      ((0 : ℝ) = 0 ∧ ∀ j, 7 / 8 * μ.1 (pt2 0 1) < |p j| ∧
        (σ : ℝ) = SignType.sign (t j)) :=
    hσ.imp (fun ⟨h, hp⟩ => ⟨h, Or.inr hp⟩) (fun hp => ⟨rfl, hp⟩)
  obtain ⟨_, _, Cw, _, _, hCw, _, hsc⟩ := upper_strict_eventually F hF P hP μ hμ ρ hρ hρ'
    X₀ n A x y σ 0 hA hn hx hy hreg hfail hd hσ'
  have hnR (j : ℕ) : 0 < (n j : ℝ) := by exact_mod_cast zero_lt_one.trans_le (hn j)
  have hy' (j : ℕ) : t j * n j = y j := div_mul_cancel₀ _ (hnR j).ne'
  have hℓ : ∀ᶠ j in atTop, 1 ≤ Λ j ∧ (ℓ j : ℤ) = corColumn σ (r j) ∧ (ℓ j : ℝ) = Λ j * n j := by
    filter_upwards [hsc] with j hj
    have hl : (corColumn σ (r j) : ℝ) = Λ j * n j := by
      simp only [r, Λ, vtx, corColumn, Int.cast_add, Int.cast_natCast, Int.cast_mul]
      rw [← hy' j]
      ring
    have hΛ : 1 ≤ Λ j := le_add_of_nonneg_right hj.1
    have hpos : 0 < corColumn σ (r j) := by
      exact_mod_cast (show 0 < (corColumn σ (r j) : ℝ) from hl ▸ mul_pos (zero_lt_one.trans_le hΛ)
        (hnR j))
    have hℓ₀ : (ℓ j : ℤ) = corColumn σ (r j) := by
      have hto := Int.toNat_of_nonneg hpos.le
      have hm : 1 ≤ (corColumn σ (r j)).toNat := by omega
      exact (congrArg (fun z : ℕ => (z : ℤ)) (max_eq_right hm)).trans hto
    exact ⟨hΛ, hℓ₀, by rw [← hl, ← Int.cast_natCast, hℓ₀]⟩
  have hN₀ : Tendsto (fun j => (ℓ j : ℝ) / (Λ j * n j)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hℓ] with j hj
    rw [hj.2.2, div_self (mul_pos (zero_lt_one.trans_le hj.1) (hnR j)).ne']
  obtain ⟨_, _, _, _, _, _, _, hσ₁, hnt, _, hWt, _⟩ :=
    upper_tight_regime F hF P hP μ hμ ρ hρ hρ' X₀ n A x y σ 0
      hA hn hx hy hreg hfail hd hσ' ℓ 1 zero_lt_one hN₀
  have hℓTop : Tendsto ℓ atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hnt
    filter_upwards [hℓ] with j hj
    exact_mod_cast (show (n j : ℝ) ≤ (ℓ j : ℝ) by
      rw [hj.2.2]; exact le_mul_of_one_le_left (hnR j).le hj.1)
  obtain ⟨C, θ, hC, hθ, hconnect⟩ := measure_exists_upperConnect_gt_le F hF P hP μ hμ ρ hρ hρ'
    1 Cw 1 zero_lt_one hCw le_rfl
  refine sc_upper_tendsto_zero fun ε hε => ?_
  obtain ⟨v₀, τ, hv, hτ, hτ', hve, hcost⟩ := upper_posvanish_connector_parameters
    (C := C) (θ := θ) hρ hη hε
  obtain ⟨n₁, _, hconn⟩ := hconnect θ (τ / 2) hθ le_rfl (half_pos hτ) (by linarith only [hτ'])
  let s (j : ℕ) := ⌊τ * ℓ j⌋₊
  let N (j : ℕ) := ℓ j - 2 * s j
  let h := 1 - 2 * τ
  have hh : 0 < h := by dsimp [h]; linarith only [hτ']
  obtain ⟨hsum, ha, hN'⟩ := upper_posvanish_cut_limits ℓ (fun _ => le_max_left ..) hℓTop hτ hτ'
  have hN : Tendsto (fun j => (N j : ℝ) / (Λ j * n j)) atTop (𝓝 h) := by
    apply hN'.congr'
    filter_upwards [hℓ] with j hj
    change (N j : ℝ) / (ℓ j : ℝ) = _
    rw [hj.2.2]
  obtain ⟨L, hwindow⟩ := upper_collapse_symm F hF P hP μ hμ ρ hρ hρ'
    X₀ n A x y σ 0 hA hn hx hy hreg hfail hd hσ' N h hh hN rfl (ε / 8) (by positivity)
  obtain ⟨J, _, hJ⟩ := upper_tight_lower_bound F hF P hP μ hμ ρ hρ hρ'
    X₀ n A x y σ 0 hA hn hx hy hreg hfail hd hσ' N h hh hN (ε / 8) (by positivity)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hregime⟩ :=
    upper_tight_regime F hF P hP μ hμ ρ hρ hρ' X₀ n A x y σ 0
      hA hn hx hy hreg hfail hd hσ' N h hh hN
  let R := θ * τ / (8 * max 1 Cw)
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨M, lam, hM, hlam, hlam₁, hMZ, hlamCost, hlamMass⟩ :=
    upper_posvanish_symm_penalty_parameters (L := L) hη hR
  have hMsub : 0 < M - 1 / 4 := by linarith only [hM]
  let U := 2 * (M * lam) + η / 8
  let φ := scPenSym M lam
  have hc := upper_posvanish_origin_tail F hF P hP μ hμ ρ hρ hρ'
    X₀ n A x y σ 0 hA hn hx hy hreg hfail hd hσ' N h hh hN
    (.symm M) lam hlam hlam₁ ⟨hM, rfl⟩ (η / 8) (by positivity)
  let W₀ := max (1 / R) (3 * M / ((M - 1 / 4) * R))
  have hε₄ : 0 < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.mpr (by positivity)
  filter_upwards [hwindow M lam hM hlam hlam₁, hJ, hc.eventually_lt_const hε₄,
    ha, hnt.eventually_ge_atTop n₁, hWt.eventually_ge_atTop W₀, hregime, hℓ, hsc]
    with j hwin hJj hcent hja hjn hwide hj hℓj hsj
  obtain ⟨hZ, ht, hΛ₁, _, hQ, hW, hNj, _, hsq, _, _, _, hprofile, _⟩ := hj
  have hwC : w j ≤ Cw * n j := hsj.2.2.2.2
  let a := (s j : ℝ) / (Λ j * n j)
  have ha' : τ / 2 ≤ a ∧ a ≤ τ := by simpa only [a, ← hℓj.2.2] using hja
  have ha₀ : 0 ≤ a := (half_pos hτ).le.trans ha'.1
  have ha₁ : a ≤ 1 := ha'.2.trans (by linarith only [hτ'])
  have hΛp : 0 < Λ j := zero_lt_one.trans_le hΛ₁
  have hw : 0 < w j := (div_pos_iff.mp hW).resolve_right (fun hs => hΛp.not_gt hs.2) |>.1
  let K := C * θ * a + C * a ^ ρ * max (v₀ / x j) ((v₀ / x j) ^ 2)
  have hK : K ≤ η / 4 :=
    (upper_posvanish_connector_threshold hC.le hθ.le hρ.le ha₀ ha'.2 hv (hx j).1).trans hcost
  have hconn' := hconn (n j) (Z j) (x j) (t j) a hjn ha'.1 ha₁ hZ (hx j).1 ht
    hprofile hsq hwC (p j) (Or.inl rfl)
  have hleft := hconn' 0 1 (Or.inl rfl) v₀ hv
  have hright := hconn' (r j) (-1) (Or.inr rfl) v₀ hv
  let m : ℤ := ⌊t j * (s j : ℝ) / Λ j⌋
  let o := corVtx σ (s j) m
  let T := translate o
  have hT := IsIIDWeights.measurePreserving_translate hP o
  let X (i : ℤ) := (i : ℝ) / W j
  let Y (k : ℤ) := ((k : ℝ) - t j * N j / Λ j) / W j
  let pen (i k : ℤ) := φ (X i) + φ (Y k)
  let cross (ω : Config 1) := upperPenalized μ σ (t j) (p j) (Q j) (w j) 0 (N j) φ φ ω 0 0
  let ker (ω : Config 1) (i k : ℤ) := upperStripKernel μ σ (t j) (p j) (Q j) 0 (N j) ω i k
  let E := {ω | ∃ i k, ker ω i k + (pen i k : EReal) = cross ω ∧
    2 * M * lam + M / W j + L < (M - 1 / 4) * (|X i| + |Y k|)}
  let G := {ω | ¬ ∀ i k, ((-J - (|X i| + |Y k|) / 4 : ℝ) : EReal) ≤ ker ω i k}
  have hE : P E ≤ ENNReal.ofReal (ε / 8) := hwin
  have hG : P G ≤ ENNReal.ofReal (ε / 8) := hJj
  have hEG : P (E ∪ G) ≤ ENNReal.ofReal (ε / 4) := by
    refine (measure_union_le E G).trans ((add_le_add hE hG).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  let E₂ := {ω | (U : EReal) < cross ω}
  have hcent' : P E₂ ≤ ENNReal.ofReal (ε / 4) := hcent.le
  refine sc_upper_measure_four P ε hε.le (E₁ := T ⁻¹' (E ∪ G)) (E₂ := T ⁻¹' E₂) ?_
    ((hT.measure_preimage_le _).trans hEG) ((hT.measure_preimage_le _).trans hcent')
    (hleft.trans (ENNReal.ofReal_le_ofReal hve)) (hright.trans (ENNReal.ofReal_le_ofReal hve))
  apply Eventually.of_forall
  intro ω hbad
  by_contra hb
  obtain ⟨hEG', hrest⟩ := not_or.mp hb
  obtain ⟨hwinGood, hG'⟩ := not_or.mp hEG'
  obtain ⟨hcentGood, hrest⟩ := not_or.mp hrest
  obtain ⟨hleftGood, hrightGood⟩ := not_or.mp hrest
  have hφ (s : ℝ) : |s| / 2 ≤ φ s := by
    have hf := upper_tight_symm_coercive (zero_le_one.trans hM) (lam := lam) s
    exact (by nlinarith only [hM, abs_nonneg s] : |s| / 2 ≤ M * |s|).trans hf
  obtain ⟨i, k, hk⟩ := upper_posvanish_attains μ σ hσ₁ (t j) (p j) (Q j) (w j) hW (N j)
    hNj (T ω) φ φ hφ hφ J (not_not.mp hG')
  have hmin : ker (T ω) i k + (pen i k : EReal) = cross (T ω) := hk
  have hWM : M / W j ≤ (M - 1 / 4) * R / 3 := by
    have ht' := (div_le_iff₀ (mul_pos hMsub hR)).mp ((le_max_right ..).trans hwide)
    exact (div_le_iff₀ hW).mpr (by linarith only [ht'])
  have hmass : |X i| + |Y k| ≤ R := by
    have hf := not_lt.mp (fun h => hwinGood ⟨i, k, hmin, h⟩)
    apply le_of_mul_le_mul_left ?_ hMsub
    linarith only [hf, hlamMass, hWM, hMZ]
  let e := ((m : ℝ) - t j * s j / Λ j) / W j
  have he : |e| ≤ R := by
    dsimp only [e]
    rw [abs_div, abs_of_pos hW]
    exact (div_le_div_of_nonneg_right (sc_tight_round_dist _) hW.le).trans
      ((div_le_iff₀ hW).mpr (by
        have hwr := (div_le_iff₀ hR).mp ((le_max_left ..).trans hwide)
        linarith only [hwr]))
  have hWraw : W j ≤ Cw * n j := (div_le_self hw.le hΛ₁).trans hwC
  have hcell (z : ℝ) (hz : |z| ≤ R) :=
    upper_posvanish_symm_connector_cell hθ hτ ha'.1 (hnR j) hWraw rfl hz he
  have hsum' : (s j : ℤ) + N j + s j = corColumn σ (r j) := by
    rw [← hℓj.2.1, ← Nat.cast_add, ← Nat.cast_add, hsum j]
  obtain ⟨huy, hvy, hur, hvr⟩ := upper_posvanish_cut_cells σ hσ₁ (n j) (s j) (N j)
    (y j) m i k (hnR j) hw hΛp (hy' j) hsum'
  let u := o + corVtx σ 0 i
  let v := o + corVtx σ (N j) k
  have huc := hcell (X i) ((le_add_of_nonneg_right (abs_nonneg _)).trans hmass)
  have hvc := hcell (Y k) ((le_add_of_nonneg_left (abs_nonneg _)).trans hmass)
  have hl : (passageTime ω 0 u : ℝ) - scLinear μ (t j) (p j) u ≤ K * Q j := by
    apply le_of_not_gt
    intro ht'
    apply hleftGood
    refine ⟨u, ?_, ?_, ?_⟩
    · simpa only [sub_zero, one_mul] using hur.trans huc.2
    · simp only [sub_zero, one_mul]
      change |scCoordY (t j) (w j) u| ≤ θ * a
      rw [huy]
      exact huc.1
    · simpa only [sub_zero, one_mul] using ht'
  have hr : (passageTime ω v (r j) : ℝ) - scLinear μ (t j) (p j) (r j - v) ≤ K * Q j := by
    apply le_of_not_gt
    intro ht'
    apply hrightGood
    refine ⟨v, hvr.trans hvc.2, ?_, ?_⟩
    · simp only [neg_one_mul, abs_neg]
      change |scCoordY (t j) (w j) (v - r j)| ≤ θ * a
      rw [hvy]
      exact hvc.1
    · rw [passageTime_symm ω (r j) v, neg_one_mul, scCell_linear_sub, neg_sub,
        ← scCell_linear_sub]
      exact ht'
  have hp : ker (T ω) i k + (pen i k : EReal) ≤ (U : EReal) :=
    hmin.le.trans (le_of_not_gt hcentGood)
  have hjoin := upper_posvanish_join μ σ hσ₁ (t j) (p j) (Q j) hQ (N j) hNj ω o (r j)
    i k K K (pen i k) U hl hr hp
  have hpen : 0 ≤ pen i k := add_nonneg
    ((div_nonneg (abs_nonneg _) (by norm_num)).trans (hφ _))
    ((div_nonneg (abs_nonneg _) (by norm_num)).trans (hφ _))
  have hfinal : ((passageTime ω 0 (r j) : ℝ) - scLinear μ (t j) (p j) (r j)) / Q j ≤ η := by
    dsimp only [U] at hjoin
    linarith only [hjoin, hpen, hK, hlamCost, hη]
  let b : ScStripFrame := ⟨n j, hn j, t j, Q j, hQ⟩
  have hlin : scLinear μ (t j) (p j) (r j) = n j * slopeCost μ (t j) :=
    sc_upper_linear_full b μ (y j) rfl
  rw [hlin, div_le_iff₀ hQ] at hfinal
  exact hfinal.not_gt hbad

end FPPCurvature

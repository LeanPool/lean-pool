/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Frame.Defs
public import LeanPool.FPPFluctuations.Curvature.Upper.Record.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Upper.Frame.Estimates
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Regime
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Origin
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Lower
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.PenaltyBounds
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Penalty
import LeanPool.FPPFluctuations.Lattice.ScTight.TestWalk

/-! Uniform bounds for all minimizing endpoints at zero (pl:1097–1101). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

private theorem upper_tight_union_half {P : Measure (Config 1)} {ε : ℝ} (hε : 0 < ε)
    {E G : Set (Config 1)} (hE : P E ≤ ENNReal.ofReal (ε / 2)) (hG : P G ≤ ENNReal.ofReal (ε / 2)) :
    P (E ∪ G) ≤ ENNReal.ofReal ε := by
  refine (measure_union_le E G).trans ((add_le_add hE hG).trans ?_)
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- (u:collapse) (pl:1097–1101), symmetric penalty: at centers `0`, every minimizer satisfies
`(M − 1/4)(|X| + |Y|) ≤ 2Mλ + M/w' + Z_n` with `Z_n` bounded in probability uniformly in `M, λ`
(`n → ∞` first). -/
theorem upper_collapse_symm (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (X₀ : ℝ) (n : ℕ → ℕ) (A x : ℕ → ℝ) (y : ℕ → ℤ) (σ : ℤ) (d : ℝ)
    (hA : Tendsto A atTop atTop) (hn : ∀ j, 1 ≤ n j) (hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
    (hy : ∀ j, |(y j : ℝ)| ≤ n j) (hreg : ∀ j, UpperRecordTail P μ ρ (n j) (A j))
    (hfail : ∀ j, ENNReal.ofReal (Real.exp (-x j)) <
      P {ω | envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / 4 <
        |(passageTime ω 0 (vtx (n j) (y j)) : ℝ) - n j * slopeCost μ ((y j : ℝ) / n j)|})
    (hd : Tendsto (fun j => envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
      upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) atTop (𝓝 d))
    (hσ : (σ = 0 ∧ (0 < d ∨ ∀ j, |upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)| ≤
        7 / 8 * μ.val (pt2 0 1))) ∨
      (d = 0 ∧ ∀ j, 7 / 8 * μ.val (pt2 0 1) <
        |upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)| ∧
        (σ : ℝ) = SignType.sign ((y j : ℝ) / n j)))
    (N : ℕ → ℕ) (h : ℝ) (hh : 0 < h)
    (hN : Tendsto (fun j => (N j : ℝ) / ((1 + σ * ((y j : ℝ) / n j)) * n j)) atTop (𝓝 h)) (hd0 : d =
    0) :
    ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, ∀ M lam : ℝ, 1 ≤ M → 0 < lam → lam ≤ 1 → ∀ᶠ j in atTop,
      P {ω | ∃ i k : ℤ,
          upperStripKernel μ σ ((y j : ℝ) / n j) (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n
          j)) (envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) 0 (N j) ω i k +
            ((scPenSym M lam ((i : ℝ) / (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / (1 + σ
            * ((y j : ℝ) / n j)))) +
              scPenSym M lam (((k : ℝ) - ((y j : ℝ) / n j) * N j / (1 + σ * ((y j : ℝ) / n j))) /
              (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / (1 + σ * ((y j : ℝ) / n j)))) :
              ℝ) : EReal) =
            upperPenalized μ σ ((y j : ℝ) / n j) (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n
            j)) (envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) (upperWidth μ ρ (A j * x j) (n
            j) ((y j : ℝ) / n j)) 0 (N j) (scPenSym M lam) (scPenSym M lam) ω 0 0 ∧
          2 * M * lam + M / (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / (1 + σ * ((y j :
          ℝ) / n j))) + L <
            (M - 1 / 4) * (|(i : ℝ) / (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / (1 + σ *
            ((y j : ℝ) / n j)))| + |((k : ℝ) - ((y j : ℝ) / n j) * N j / (1 + σ * ((y j : ℝ) / n
            j))) / (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / (1 + σ * ((y j : ℝ) / n
            j)))|)} ≤
        ENNReal.ofReal ε := by
  let t (j : ℕ) := (y j : ℝ) / n j
  let Q (j : ℕ) := envelopeB μ ρ (A j * x j) (n j) (t j)
  let w (j : ℕ) := upperWidth μ ρ (A j * x j) (n j) (t j)
  let p (j : ℕ) := upperSecant μ ρ (A j * x j) (n j) (t j)
  let Λ (j : ℕ) := 1 + (σ : ℝ) * t j
  let W (j : ℕ) := w j / Λ j
  intro ε hε
  obtain ⟨J, _, hJ⟩ := upper_tight_lower_bound F hF P hP μ hμ ρ hρ hρ'
    X₀ n A x y σ d hA hn hx hy hreg hfail hd hσ N h hh hN (ε / 2) (half_pos hε)
  obtain ⟨B, _, hB⟩ := upper_tight_origin_bound F hF P hP μ hμ ρ hρ hρ'
    X₀ n A x y σ d hA hn hx hy hreg hfail hd hσ N h hh hN (ε / 2) (half_pos hε)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hWt, _⟩ :=
    upper_tight_regime F hF P hP μ hμ ρ hρ hρ' X₀ n A x y σ d hA hn hx hy hreg hfail hd hσ N h hh hN
  refine ⟨J + B, fun M lam hM hlam hlam₁ => ?_⟩
  have hM₀ := zero_le_one.trans hM
  have hpos := hWt.eventually_gt_atTop 0
  filter_upwards [hJ, hB (.symm M) lam hlam hlam₁ ⟨hM, hd0⟩, hpos] with j hJ' hB' hW
  let v := t j * N j / Λ j
  let φ := scPenSym M lam
  let U := upperPenalized μ σ (t j) (p j) (Q j) (w j) 0 (N j) φ φ
  let E := {ω | ¬ ∀ i k : ℤ,
    ((-J - (|(i : ℝ) / W j| + |((k : ℝ) - v) / W j|) / 4 : ℝ) : EReal) ≤
      upperStripKernel μ σ (t j) (p j) (Q j) 0 (N j) ω i k}
  let G := {ω | ((B + (φ 0 + φ (((⌊v⌋ : ℝ) - v) / W j)) : ℝ) : EReal) < U ω 0 0}
  have hround : |((⌊v⌋ : ℝ) - v) / W j| ≤ 1 / W j := by
    rw [abs_div, abs_of_pos hW]
    exact div_le_div_of_nonneg_right (sc_tight_round_dist v) hW.le
  have htest := (upper_tight_symm_test (s := ((⌊v⌋ : ℝ) - v) / W j) hM₀ hlam.le).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hround hM₀) _)
  have hG : P G ≤ ENNReal.ofReal (ε / 2) := hB'
  have hE : P E ≤ ENNReal.ofReal (ε / 2) := hJ'
  refine (measure_mono (t := E ∪ G) ?_).trans (upper_tight_union_half hε hE hG)
  rintro ω ⟨i, k, heq, hbad⟩
  by_contra hb
  obtain ⟨hE', hG'⟩ := not_or.mp (show ¬ (ω ∈ E ∨ ω ∈ G) from hb)
  have hf := (not_not.mp hE') i k
  have hu : U ω 0 0 ≤ ((B + (φ 0 + φ (((⌊v⌋ : ℝ) - v) / W j)) : ℝ) : EReal) :=
    le_of_not_gt hG'
  have hl := upper_tight_penalized_pair_lower μ σ (t j) (p j) (Q j) (w j) (N j) ω φ φ
    0 0 J M hM₀ (upper_tight_symm_coercive hM₀) (upper_tight_symm_coercive hM₀) i k hf
  simp only [abs_zero, add_zero, mul_zero, sub_zero] at hl
  have hh' : (M - 1 / 4) * (|(i : ℝ) / W j| + |((k : ℝ) - v) / W j|) - J ≤
      B + (φ 0 + φ (((⌊v⌋ : ℝ) - v) / W j)) :=
    EReal.coe_le_coe_iff.mp (hl.trans (heq.le.trans hu))
  change φ 0 + φ (((⌊v⌋ : ℝ) - v) / W j) ≤ 2 * M * lam + M * (1 / W j) at htest
  change 2 * M * lam + M / W j + (J + B) <
    (M - 1 / 4) * (|(i : ℝ) / W j| + |((k : ℝ) - v) / W j|) at hbad
  rw [mul_one_div] at htest
  linarith only [hbad, hh', htest]

/-- (u:collapse) (pl:1100–1101), asymmetric penalty (`σ = 0`, `0 < δ < d/4`): `(1/4)(|X| + |Y|) ≤ Cλ
+ C/w' + Z_n`,
`C` and the bound on `Z_n` independent of `δ, λ` (`n → ∞` first). -/
theorem upper_collapse_asymm (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (X₀ : ℝ) (n : ℕ → ℕ) (A x : ℕ → ℝ) (y : ℕ → ℤ) (σ : ℤ) (d : ℝ)
    (hA : Tendsto A atTop atTop) (hn : ∀ j, 1 ≤ n j) (hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
    (hy : ∀ j, |(y j : ℝ)| ≤ n j) (hreg : ∀ j, UpperRecordTail P μ ρ (n j) (A j))
    (hfail : ∀ j, ENNReal.ofReal (Real.exp (-x j)) <
      P {ω | envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / 4 <
        |(passageTime ω 0 (vtx (n j) (y j)) : ℝ) - n j * slopeCost μ ((y j : ℝ) / n j)|})
    (hd : Tendsto (fun j => envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
      upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) atTop (𝓝 d))
    (hσ : (σ = 0 ∧ (0 < d ∨ ∀ j, |upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)| ≤
        7 / 8 * μ.val (pt2 0 1))) ∨
      (d = 0 ∧ ∀ j, 7 / 8 * μ.val (pt2 0 1) <
        |upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)| ∧
        (σ : ℝ) = SignType.sign ((y j : ℝ) / n j)))
    (N : ℕ → ℕ) (h : ℝ) (hh : 0 < h)
    (hN : Tendsto (fun j => (N j : ℝ) / ((1 + σ * ((y j : ℝ) / n j)) * n j)) atTop (𝓝 h)) (hσ0 : σ =
    0) (hdpos : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, ∀ δ lam : ℝ, 0 < δ → 4 * δ < d → 0 < lam → lam ≤ 1 →
      ∀ᶠ j in atTop,
      P {ω | ∃ i k : ℤ,
          upperStripKernel μ σ ((y j : ℝ) / n j) (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n
          j)) (envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) 0 (N j) ω i k +
            (((scPenAsym (μ.val (pt2 0 1)) δ lam (upperSecant μ ρ (A j *
                x j) (n j) ((y j : ℝ) / n j))
            (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / (envelopeB μ ρ (A j * x j) (n j)
            ((y j : ℝ) / n j))) 1) ((i : ℝ) / (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
            (1 + σ * ((y j : ℝ) / n j)))) +
              (scPenAsym (μ.val (pt2 0 1)) δ lam (upperSecant μ ρ (A j *
                  x j) (n j) ((y j : ℝ) / n j))
              (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / (envelopeB μ ρ (A j * x j) (n j)
              ((y j : ℝ) / n j))) (-1)) (((k : ℝ) - ((y j : ℝ) / n j) * N j / (1 + σ * ((y j : ℝ) /
              n j))) / (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / (1 + σ * ((y j : ℝ) / n
              j)))) : ℝ) : EReal) =
            upperPenalized μ σ ((y j : ℝ) / n j) (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n
            j)) (envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) (upperWidth μ ρ (A j * x j) (n
            j) ((y j : ℝ) / n j)) 0 (N j) (scPenAsym (μ.val (pt2 0 1)) δ lam (upperSecant μ ρ (A j *
                x
            j) (n j) ((y j : ℝ) / n j)) (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
            (envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))) 1)
              (scPenAsym (μ.val (pt2 0 1)) δ lam (upperSecant μ ρ (A j *
                  x j) (n j) ((y j : ℝ) / n j))
              (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / (envelopeB μ ρ (A j * x j) (n j)
              ((y j : ℝ) / n j))) (-1)) ω 0 0 ∧
          C * lam + C / (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / (1 + σ * ((y j : ℝ) /
          n j))) + L <
            1 / 4 * (|(i : ℝ) / (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / (1 + σ * ((y j
            : ℝ) / n j)))| + |((k : ℝ) - ((y j : ℝ) / n j) * N j / (1 + σ * ((y j : ℝ) / n j))) /
            (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / (1 + σ * ((y j : ℝ) / n j)))|)} ≤
        ENNReal.ofReal ε := by
  let t (j : ℕ) := (y j : ℝ) / n j
  let Q (j : ℕ) := envelopeB μ ρ (A j * x j) (n j) (t j)
  let w (j : ℕ) := upperWidth μ ρ (A j * x j) (n j) (t j)
  let p (j : ℕ) := upperSecant μ ρ (A j * x j) (n j) (t j)
  let Λ (j : ℕ) := 1 + (σ : ℝ) * t j
  let W (j : ℕ) := w j / Λ j
  let V := μ.val (pt2 0 1)
  let C := 4 * V / d + 1
  have hC : 0 < C := by dsimp [C, V]; positivity
  refine ⟨C, hC, fun ε hε => ?_⟩
  obtain ⟨J, _, hJ⟩ := upper_tight_lower_bound F hF P hP μ hμ ρ hρ hρ'
    X₀ n A x y σ d hA hn hx hy hreg hfail hd hσ N h hh hN (ε / 2) (half_pos hε)
  obtain ⟨B, _, hB⟩ := upper_tight_origin_bound F hF P hP μ hμ ρ hρ hρ'
    X₀ n A x y σ d hA hn hx hy hreg hfail hd hσ N h hh hN (ε / 2) (half_pos hε)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hregime⟩ :=
    upper_tight_regime F hF P hP μ hμ ρ hρ hρ' X₀ n A x y σ d hA hn hx hy hreg hfail hd hσ N h hh hN
  refine ⟨J + B, fun δ lam hδ hδd hlam hlam₁ => ?_⟩
  have hmode : σ = 0 ∧ 0 < δ ∧ 4 * δ < d := ⟨hσ0, hδ, hδd⟩
  obtain ⟨_, _, hpen⟩ := upper_penalty_estimates F hF P hP μ hμ ρ hρ hρ'
    X₀ n A x y σ d hA hn hx hy hreg hfail hd hσ (.asymm δ) lam hlam hlam₁ hmode
  filter_upwards [hJ, hB (.asymm δ) lam hlam hlam₁ hmode, hregime, hpen,
    hd.eventually_const_lt (half_lt_self hdpos), hd.eventually_const_lt hδd] with
    j hJ' hB' hj hpenj hdj hδj
  obtain ⟨_, _, hΛ, _, hQ, hW, _, _, _, _, _, hgap, _⟩ := hj
  have hw : 0 < w j := (div_pos_iff.mp hW).resolve_right (fun h => (zero_lt_one.trans_le hΛ).not_gt
  h.2) |>.1
  obtain ⟨hmδ, _, hCp, hCz⟩ := upper_tight_asymm_constants hdpos hδ hQ hw hdj.le hδj.le hgap
  let v := t j * N j / Λ j
  let φ := scPenAsym V δ lam (p j) (w j / Q j) 1
  let ψ := scPenAsym V δ lam (p j) (w j / Q j) (-1)
  let U := upperPenalized μ σ (t j) (p j) (Q j) (w j) 0 (N j) φ ψ
  let E := {ω | ¬ ∀ i k : ℤ,
    ((-J - (|(i : ℝ) / W j| + |((k : ℝ) - v) / W j|) / 4 : ℝ) : EReal) ≤
      upperStripKernel μ σ (t j) (p j) (Q j) 0 (N j) ω i k}
  let G := {ω | ((B + (φ 0 + ψ (((⌊v⌋ : ℝ) - v) / W j)) : ℝ) : EReal) < U ω 0 0}
  have hround : |((⌊v⌋ : ℝ) - v) / W j| ≤ 1 / W j := by
    rw [abs_div, abs_of_pos hW]
    exact div_le_div_of_nonneg_right (sc_tight_round_dist v) hW.le
  have htest := (upper_tight_asymm_test (s := ((⌊v⌋ : ℝ) - v) / W j)
    hmδ hδ.le hlam.le (div_pos hw hQ).le hCp hCz).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hround hC.le) _)
  have hG : P G ≤ ENNReal.ofReal (ε / 2) := hB'
  have hE : P E ≤ ENNReal.ofReal (ε / 2) := hJ'
  refine (measure_mono (t := E ∪ G) ?_).trans (upper_tight_union_half hε hE hG)
  rintro ω ⟨i, k, heq, hbad⟩
  by_contra hb
  obtain ⟨hE', hG'⟩ := not_or.mp (show ¬ (ω ∈ E ∨ ω ∈ G) from hb)
  have hf := (not_not.mp hE') i k
  have hu : U ω 0 0 ≤ ((B + (φ 0 + ψ (((⌊v⌋ : ℝ) - v) / W j)) : ℝ) : EReal) :=
    le_of_not_gt hG'
  have hl := upper_tight_penalized_pair_lower μ σ (t j) (p j) (Q j) (w j) (N j) ω φ ψ
    0 0 J (1 / 2) (by norm_num)
    (fun s => by have h' : |s| / 2 ≤ φ s := (hpenj s).1; linarith only [h'])
    (fun s => by have h' : |s| / 2 ≤ ψ s := (hpenj s).2.1; linarith only [h']) i k hf
  simp only [abs_zero, add_zero, mul_zero, sub_zero] at hl
  have hh' : (1 / 2 - 1 / 4) * (|(i : ℝ) / W j| + |((k : ℝ) - v) / W j|) - J ≤
      B + (φ 0 + ψ (((⌊v⌋ : ℝ) - v) / W j)) :=
    EReal.coe_le_coe_iff.mp (hl.trans (heq.le.trans hu))
  change φ 0 + ψ (((⌊v⌋ : ℝ) - v) / W j) ≤ C * lam + C * (1 / W j) at htest
  change C * lam + C / W j + (J + B) <
    1 / 4 * (|(i : ℝ) / W j| + |((k : ℝ) - v) / W j|) at hbad
  rw [mul_one_div] at htest
  linarith only [hbad, hh', htest]

end FPPCurvature

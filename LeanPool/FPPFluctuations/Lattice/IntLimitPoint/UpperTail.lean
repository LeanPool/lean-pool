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
public import LeanPool.FPPFluctuations.Lattice.IntLaws
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import LeanPool.FPPFluctuations.Lattice.IntLimitPoint.Chord
import LeanPool.FPPFluctuations.Lattice.IntEpiProps
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPFluctuations.Lattice.ScScale.Decay
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

/-! Upper tails at fixed limiting chords in intrinsic.tex, lines 223–229, 395 and 416. -/

public section

namespace FPPLattice

open CurvatureVariance Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

private theorem intPoint_scale_tendsto (μ : PtNorm 1) {n : ℕ → ℕ} {t : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1) {K : ℝ} (hK : 1 ≤ K)
    (hcmp : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j)) :
    Tendsto (fun j => scaleR μ (n j) (t j)) atTop atTop := by
  obtain ⟨k, _, hk, _, henv⟩ := envelopeB_bounds μ (ρ := 1 / 10) (by norm_num) (by norm_num)
  have hK₀ := zero_lt_one.trans_le hK
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hlower : ∀ᶠ j in atTop, (k / K) * (n j : ℝ) ^ (1 / 10 : ℝ) ≤ scaleR μ (n j) (t j) := by
    filter_upwards [hcmp, hn.eventually_ge_atTop 1] with j hj hn'
    have h := (henv (t j) ((ht j).trans (by norm_num)) 1 (n j) le_rfl (by exact_mod_cast hn')).1
    rw [one_pow, mul_one] at h
    rw [div_mul_eq_mul_div, div_le_iff₀ hK₀, mul_comm _ K]
    exact h.trans hj
  exact tendsto_atTop_mono' _ hlower
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hnR).const_mul_atTop (div_pos hk
      hK₀))

private theorem intPoint_slope_bound (μ : PtNorm 1) {t : ℝ} (ht : |t| ≤ 1) :
    |slopeCost μ t| ≤ μ.val (pt2 1 0) + μ.val (pt2 0 1) := by
  have ht₀ : 0 ≤ slopeCost μ t := apply_nonneg μ.val (pt2 1 t)
  rw [abs_of_nonneg ht₀]
  have hs := (le_abs_self (slopeCost μ t - slopeCost μ 0)).trans (abs_slopeCost_sub_le μ t 0)
  rw [sub_zero] at hs
  have hm := mul_le_mul_of_nonneg_left ht (apply_nonneg μ.val (pt2 0 1))
  rw [mul_one] at hm
  change slopeCost μ t - μ.val (pt2 1 0) ≤ _ at hs
  linarith only [hs, hm]

private theorem intPoint_strip_le_of_free_le {p : ℝ≥0} {S : ℝ≥0∞} {q e z : ℝ}
    (he : 0 ≤ e * q) (hS : S ≤ (p : ℝ≥0∞) + ENNReal.ofReal (e * q))
    (hz : (p : ℝ) + e * q ≤ z) :
    0 ≤ z ∧ S ≤ ENNReal.ofReal z := by
  refine ⟨(add_nonneg p.coe_nonneg he).trans hz, hS.trans ?_⟩
  rw [← ENNReal.ofReal_coe_nnreal (p := p), ← ENNReal.ofReal_add p.coe_nonneg he]
  exact ENNReal.ofReal_le_ofReal hz

private theorem intPoint_reach_closed (x y z : ℝ) :
    IsClosed {E : intEpiSpace | intEpiReach E x y z} :=
  int_isClosed_epiIncidence.preimage (continuous_id.prodMk continuous_const)

private theorem intPoint_limit_reach (ν : ℕ → ProbabilityMeasure intEpiSpace)
    (νlim : ProbabilityMeasure intEpiSpace) (hν : Tendsto ν atTop (𝓝 νlim))
    (Y : ℕ → ℝ) (d z : ℝ) (hY : Tendsto Y atTop (𝓝 d))
    (p : ℝ≥0∞) (e : ℕ → ℝ≥0∞) (he : Tendsto e atTop (𝓝 0))
    (hprob : ∀ᶠ k in atTop, 1 - (p + e k) ≤
      (ν k : Measure intEpiSpace) {E | intEpiReach E 0 (Y k) z}) :
    1 - p ≤ (νlim : Measure intEpiSpace) {E | intEpiReach E 0 d z} := by
  have hbound : Tendsto (fun k => 1 - (p + e k)) atTop (𝓝 (1 - p)) := by
    have hh := (ENNReal.continuous_sub_left (a := 1) ENNReal.one_ne_top).continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := p)).add he)
    simpa only [Function.comp_def, add_zero] using hh
  rw [← hbound.limsup_eq]
  refine (limsup_le_limsup hprob).trans
    (int_limsup_measure_le_of_cluster ν νlim hν _ (intPoint_reach_closed 0 d z) ?_)
  intro φ E C hφ hE hlim
  have hpoint : Tendsto (fun k => ((0, Y (φ k), z) : ℝ × ℝ × ℝ)) atTop (𝓝 (0, d, z)) :=
    tendsto_const_nhds.prodMk_nhds ((hY.comp hφ.tendsto_atTop).prodMk_nhds tendsto_const_nhds)
  exact int_isClosed_epiIncidence.mem_of_tendsto
    (hlim.prodMk_nhds (OnePoint.continuous_coe.continuousAt.tendsto.comp hpoint))
    (Eventually.of_forall hE)

/-- The statement assumed as `h_strictConvex` in `int_limit_point_upper_tail_of_inputs`. -/
private abbrev StrictConvexInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}

/-- The statement assumed as `h_int_pair_tail` in `int_limit_point_upper_tail_of_inputs`. -/
private abbrev IntPairTailInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 →
        ∀ n : ℕ, 1 ≤ n → ∀ q w : ℝ, 0 < q → 0 < w → envelopeB μ (1 / 10) 1 n t ≤ K * q → w ≤ q ^ 2 →
        ∀ a i : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ, |(j : ℝ) / m| ≤ 2 →
        ∀ v : ℝ, 1 ≤ v →
          P {ω | C * q * v ^ 2 * (intTimeFactor ((m : ℝ) / n) +
              Real.sqrt (|(j - t * m) / w|)) <
            |(passageTime ω (vtx a i) (vtx (a + m) (i + j)) : ℝ) -
              m * slopeCost μ ((j : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-v))

/-- The statement assumed as `h_int_strip_compare_on_window` in
`int_limit_point_upper_tail_of_inputs`. -/
private abbrev IntStripCompareOnWindowInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
      (hq : ∀ j, 0 < scaleR μ (n j) (t j))
      (a : ℕ → ℤ) (m : ℕ → ℕ) (α β : ℝ) (_hα : 0 < α)
      (_hm : ∀ᶠ j in atTop, α * n j ≤ (m j : ℝ) ∧ (m j : ℝ) ≤ β * n j)
      (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε),
      Tendsto (fun j =>
        let q := scaleR μ (n j) (t j)
        let w := q ^ 2
        let hw := sq_pos_of_pos (hq j)
        let b := a j + (m j : ℤ)
        P {ω | ∃ u v : ℤ, |intSpace (t j) w hw (a j) u| ≤ B ∧
          |intSpace (t j) w hw b v| ≤ B ∧
          (passageTime ω (vtx (a j) u) (vtx b v) : ℝ≥0∞) + ENNReal.ofReal (ε * q) <
            stripTime (a j) b ω (vtx (a j) u) (vtx b v)}) atTop (𝓝 0)

/-- The conclusion of `int_limit_point_upper_tail_of_inputs`. -/
private abbrev IntLimitPointUpperTailOfInputsConclusion
    (L : {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace) : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ h : {h : ℚ // 0 < h}, ∀ d : ℝ, |d| ≤ (h.val : ℝ) →
      ∀ u : ℝ, 1 ≤ u →
        1 - ENNReal.ofReal (Real.exp (-u)) ≤
          (L h : Measure intEpiSpace)
            {E | intEpiReach E 0 d ((h.val : ℝ) +
              C * u ^ 2 * (intTimeFactor (h.val : ℝ) + Real.sqrt |d|))}

private theorem int_limit_point_upper_tail_of_inputs_core_part1 (μ : PtNorm (1 : ℕ)) (n : ℕ → ℕ)
    (t : ℕ → ℝ) (ht : ∀ (j : ℕ), |t j| ≤ (1 : ℝ))
    (_hq : ∀ (j : ℕ), (0 : ℝ) < scaleR μ (↑(n j) : ℝ) (t j)) (h : { h : ℚ // (0 : ℚ) < h }) (d : ℝ)
      :
    let H : ℝ := (↑(↑h : ℚ) : ℝ)
    ∀ (_hH : (0 : ℝ) < H),
    let m : ℕ → ℕ := fun (k : ℕ) ↦ intDuration (↑h : ℚ) (n k)
    let q : ℕ → ℝ := fun (k : ℕ) ↦ scaleR μ (↑(n k) : ℝ) (t k)
    let w : ℕ → ℝ := fun (k : ℕ) ↦ q k ^ (2 : ℕ)
    ∀ (_hw : ∀ (k : ℕ), (0 : ℝ) < w k),
    let i : ℕ → ℤ := fun (k : ℕ) ↦ round (t k * (↑(m k) : ℝ) + w k * d)
    ∀ (_hround : ∀ (k : ℕ), |(↑(i k) : ℝ) - (t k * (↑(m k) : ℝ) + w k * d)| ≤ (1 / 2 : ℝ)),
    let ε : ℝ := H / ((4 : ℝ) * (|d| + (1 : ℝ)))
    ∀ (s₀ : ℝ)
      (_hs₀ : ∀ (s : ℝ), s₀ ≤ s → ∀ (t : ℝ), |t| ≤ (4 : ℝ) → scaleR μ s t ^ (2 : ℕ) ≤ ε * s ∧
          envelopeB μ (1 / 10 : ℝ) (1 : ℝ) s t ≤ ε * √s) (k : ℕ) (_hk : s₀ ≤ (↑(n k) : ℝ))
      (_hmlo' : H / (2 : ℝ) * (↑(n k) : ℝ) ≤ (↑(m k) : ℝ)) (_hmpos' : (1 : ℕ) ≤ m k),
    |(↑(i k) : ℝ) / (↑(m k) : ℝ)| ≤ (2 : ℝ) := by
  intro H hH m q w hw i hround ε s₀ hs₀ k hk hmlo' hmpos'
  have hm₁ : 1 ≤ (m k : ℝ) := by exact_mod_cast hmpos'
  have hm₀ := zero_lt_one.trans_le hm₁
  have hwidth : w k ≤ ε * (n k : ℝ) := (hs₀ _ hk _ ((ht k).trans (by norm_num))).1
  have hcoef : |d| * ε ≤ H / 4 := by
    dsimp only [ε]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 4 * (|d| + 1))]
    linarith only [hH, show H / 4 * (4 * (|d| + 1)) = |d| * H + H by ring]
  have hdw : w k * |d| ≤ (m k : ℝ) / 2 := by
    calc
      _ ≤ (ε * n k) * |d| := mul_le_mul_of_nonneg_right hwidth (abs_nonneg _)
      _ = (|d| * ε) * n k := by ring
      _ ≤ (H / 4) * n k := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
      _ ≤ _ := by linarith only [hmlo']
  have ht' : |t k * (m k : ℝ)| ≤ (m k : ℝ) := by
    rw [abs_mul, abs_of_pos hm₀]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (ht k) hm₀.le
  have htd := abs_add_le (t k * (m k : ℝ)) (w k * d)
  rw [abs_mul (w k), abs_of_pos (hw k)] at htd
  have hi := abs_sub_le (i k : ℝ) (t k * (m k : ℝ) + w k * d) 0
  rw [sub_zero, sub_zero] at hi
  rw [abs_div, abs_of_pos hm₀, div_le_iff₀ hm₀]
  linarith only [hdw, ht', htd, hi, hround k, hm₁]

/-- The proof of `int_limit_point_upper_tail_of_inputs`, stated with names for its long hypotheses
and its conclusion. -/
private theorem int_limit_point_upper_tail_of_inputs_core
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_strictConvex : StrictConvexInput Adm) (h_int_pair_tail : IntPairTailInput Adm)
    (h_int_strip_compare_on_window : IntStripCompareOnWindowInput Adm) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (hμ : IsTimeConstant P μ) (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop)
    (ht : ∀ j, |t j| ≤ 1) (hq : ∀ j, 0 < scaleR μ (n j) (t j)) (K : ℝ) (hK : 1 ≤ K)
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
    (L : {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (Ldisc : ℕ → {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j h, (Ldisc j h : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (intDuration h.val (n j))))
    (hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop (𝓝 (L h))) :
    IntLimitPointUpperTailOfInputsConclusion L := by
  unfold IntLimitPointUpperTailOfInputsConclusion
  obtain ⟨A, hA, hpair⟩ := h_int_pair_tail F hexp hatom P hP μ hμ K hK
  refine ⟨2 * A + 2, by positivity, ?_⟩
  intro h d hd u hu
  let H : ℝ := h.val
  have hH : 0 < H := by
    change 0 < (h.val : ℝ)
    exact_mod_cast h.property
  -- The lattice chord starts at height zero. Its rounded terminal coordinate is Y.
  let m k := intDuration h.val (n k)
  let q k := scaleR μ (n k) (t k)
  let w k := q k ^ 2
  have hw (k : ℕ) : 0 < w k := sq_pos_of_pos (hq k)
  let i (k : ℕ) := round (t k * (m k : ℝ) + w k * d)
  let Y k := intSpace (t k) (w k) (hw k) (m k) (i k)
  have hYeq (k : ℕ) : Y k = ((i k : ℝ) - t k * (m k : ℝ)) / w k := by
    simp only [Y, intSpace, scCoordY, vtx, Int.cast_natCast]
  let T := intTimeFactor H + Real.sqrt |d|
  have hT : 0 < T := add_pos_of_pos_of_nonneg (intPoint_timeFactor_pos hH) (Real.sqrt_nonneg _)
  let z := H + (2 * A + 2) * u ^ 2 * T
  have hqInf : Tendsto q atTop atTop := intPoint_scale_tendsto μ hn ht hK hcmp
  have hqInv : Tendsto (fun k => (q k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hqInf
  have hwInv : Tendsto (fun k => (w k)⁻¹) atTop (𝓝 0) := by
    simpa only [w, inv_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hqInv.pow 2
  have hround (k : ℕ) : |(i k : ℝ) - (t k * (m k : ℝ) + w k * d)| ≤ 1 / 2 := by
    rw [abs_sub_comm]
    exact abs_sub_round _
  have hYclose (k : ℕ) : |Y k - d| ≤ (1 / 2) * (w k)⁻¹ := by
    rw [hYeq, div_sub' (hw k).ne', abs_div, abs_of_pos (hw k), div_eq_mul_inv]
    have h := mul_le_mul_of_nonneg_right (hround k) (inv_nonneg.mpr (hw k).le)
    convert h using 3
    ring
  have hY : Tendsto Y atTop (𝓝 d) := by
    have hvan : Tendsto (fun k => |Y k - d|) atTop (𝓝 0) :=
      squeeze_zero (fun _ => abs_nonneg _) hYclose (by
        simpa only [mul_zero] using hwInv.const_mul (1 / 2))
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    simp only [Real.dist_eq]
    exact hvan.eventually_lt_const hε
  have hm (k : ℕ) : (m k : ℝ) ≤ H * n k ∧ H * n k - 1 < (m k : ℝ) :=
    intPoint_duration_bounds hH (n k)
  have hnR : Tendsto (fun k => (n k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hmlo : ∀ᶠ k in atTop, H / 2 * (n k : ℝ) ≤ m k := by
    filter_upwards [(hnR.const_mul_atTop (by positivity : 0 < H / 2)).eventually_ge_atTop 1] with k
      hk
    linarith only [hk, (hm k).2]
  have hmpos : ∀ᶠ k in atTop, 1 ≤ m k := by
    filter_upwards [hmlo, hn.eventually_ge_atTop 1] with k hk hn'
    have hn'R : 0 < (n k : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn')
    have hm' : 0 < (m k : ℝ) := (mul_pos (by positivity) hn'R).trans_le hk
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (by exact_mod_cast hm'))
  -- The sublinear width and the bounded rounding error put the slope in the pair-tail window.
  have hfit : ∀ᶠ k in atTop, |(i k : ℝ) / (m k : ℝ)| ≤ 2 := by
    let ε := H / (4 * (|d| + 1))
    have hε : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨s₀, _, hs₀⟩ := envelopeB_le_mul_sqrt μ
      (h_strictConvex F hexp hatom P hP μ hμ)
      (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num) hε
    filter_upwards [hnR.eventually_ge_atTop s₀, hmlo, hmpos] with k hk hmlo' hmpos'
    exact int_limit_point_upper_tail_of_inputs_core_part1 μ n t ht hq h d hH hw hround s₀ hs₀ k hk
      hmlo' hmpos'
  let B := |d| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hYB : ∀ᶠ k in atTop, |Y k| ≤ B :=
    ((hY.abs).eventually_lt_const (lt_add_one |d|)).mono fun _ hk => hk.le
  -- The strip comparison uses a fixed window and an error budget proportional to T.
  let bad (k : ℕ) : Set (Config 1) :=
    {ω | ∃ a b : ℤ, |intSpace (t k) (w k) (hw k) 0 a| ≤ B ∧
      |intSpace (t k) (w k) (hw k) (m k) b| ≤ B ∧
      (passageTime ω (vtx 0 a) (vtx (m k) b) : ℝ≥0∞) + ENNReal.ofReal (T * q k) <
        stripTime 0 (m k) ω (vtx 0 a) (vtx (m k) b)}
  have hbad : Tendsto (fun k => P (bad k)) atTop (𝓝 0) := by
    have hl := h_int_strip_compare_on_window F hexp hatom P hP μ hμ n t hn ht hq
      (fun _ => 0) m (H / 2) H (by positivity)
      (hmlo.mono fun k hk => ⟨hk, (hm k).1⟩) B T hB hT
    simpa only [bad, zero_add] using hl
  let freeBad (k : ℕ) : Set (Config 1) :=
    {ω | A * q k * u ^ 2 * (intTimeFactor ((m k : ℝ) / n k) + Real.sqrt |Y k|) <
      |(passageTime ω (vtx 0 0) (vtx (m k) (i k)) : ℝ) -
        m k * slopeCost μ ((i k : ℝ) / m k)|}
  let p := ENNReal.ofReal (Real.exp (-u))
  have hfree : ∀ᶠ k in atTop, P (freeBad k) ≤ p := by
    filter_upwards [hn.eventually_ge_atTop 1, hmpos, hfit, hcmp] with k hn' hm' hs hc
    simpa only [freeBad, p, hYeq, zero_add, q] using
      hpair (t k) (ht k) (n k) hn' (q k) (w k) (hq k) (hw k) hc le_rfl
        0 0 (m k) hm' (i k) hs u hu
  have hsqrt : ∀ᶠ k in atTop, Real.sqrt |Y k| ≤ Real.sqrt |d| + T := by
    have hl : Tendsto (fun k => Real.sqrt |Y k|) atTop (𝓝 (Real.sqrt |d|)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hY.abs
    exact (hl.eventually_lt_const (lt_add_of_pos_right _ hT)).mono fun _ hk => hk.le
  let D := 2 * μ.val (pt2 1 0) + 3 * μ.val (pt2 0 1)
  have hDq : ∀ᶠ k in atTop, D ≤ T * q k := by
    filter_upwards [(hqInf.const_mul_atTop hT).eventually_ge_atTop D] with k hk
    exact hk
  let E k := intNaturalEpi μ (n k) (t k) (hq k) (m k)
  let G k := {E' : intEpiSpace | intEpiReach E' 0 (Y k) z}
  -- Outside the two bad events the rounded chord reaches the fixed threshold z.
  have hprob : ∀ᶠ k in atTop, 1 - (p + P (bad k)) ≤ (Ldisc k h : Measure intEpiSpace) (G k) := by
    filter_upwards [hn.eventually_ge_atTop 1, hmpos, hYB, hfree, hsqrt, hDq] with
      k hn' hm' hYB' hfree' hsqrt' hDq'
    have hn₀ : 0 < (n k : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn')
    have hm₀ : 0 < (m k : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hm')
    have htime : intTimeFactor ((m k : ℝ) / n k) ≤ intTimeFactor H :=
      intPoint_timeFactor_monoOn (div_nonneg hm₀.le hn₀.le) hH.le
        ((div_le_iff₀ hn₀).mpr (hm k).1)
    have hfactor : intTimeFactor ((m k : ℝ) / n k) + Real.sqrt |Y k| ≤ 2 * T := by
      dsimp only [T] at ⊢ hsqrt'
      linarith only [htime, hsqrt']
    have hmerr : |(m k : ℝ) - n k * H| ≤ 1 := by
      rw [abs_le, mul_comm (n k : ℝ)]
      exact ⟨by linarith only [(hm k).2], by linarith only [(hm k).1]⟩
    let ℓ := scLinear μ (t k) (symmSecant μ (t k) (w k / n k)) (vtx (m k) (i k) - vtx 0 0)
    have hshape := intPoint_rounded_norm μ hn₀ (hq k) (hw k) hH hd (ht k)
      (scaleR_spec μ hn₀ (t k)).2 (m k) hm₀ hmerr
    change (m k : ℝ) * slopeCost μ ((i k : ℝ) / m k) ≤ ℓ + q k * H +
      (μ.val (pt2 1 0) + 2 * μ.val (pt2 0 1) + |slopeCost μ (t k)|) at hshape
    have hshape' : (m k : ℝ) * slopeCost μ ((i k : ℝ) / m k) ≤ ℓ + q k * H + D := by
      dsimp only [D]
      linarith only [hshape, intPoint_slope_bound μ (ht k)]
    have hcover : (univ : Set (Config 1)) ⊆ (E k ⁻¹' G k ∪ freeBad k) ∪ bad k := by
      intro ω _
      by_cases hbad' : ω ∈ bad k
      · exact Or.inr hbad'
      by_cases hfreeω : ω ∈ freeBad k
      · exact Or.inl (Or.inr hfreeω)
      apply Or.inl ∘ Or.inl
      have hzero : intSpace (t k) (w k) (hw k) 0 0 = 0 := by
        simp [intSpace, scCoordY, vtx]
      have hstrip : stripTime 0 (m k) ω (vtx 0 0) (vtx (m k) (i k)) ≤
          (passageTime ω (vtx 0 0) (vtx (m k) (i k)) : ℝ≥0∞) +
            ENNReal.ofReal (T * q k) := by
        apply le_of_not_gt
        intro hlt
        exact hbad' ⟨0, i k, by rw [hzero, abs_zero]; exact hB.le, hYB', hlt⟩
      have herr : (passageTime ω (vtx 0 0) (vtx (m k) (i k)) : ℝ) -
          (m k : ℝ) * slopeCost μ ((i k : ℝ) / m k) ≤
          A * q k * u ^ 2 * (intTimeFactor ((m k : ℝ) / n k) + Real.sqrt |Y k|) :=
        (le_abs_self _).trans (le_of_not_gt fun hlt => hfreeω hlt)
      have herr' := mul_le_mul_of_nonneg_left hfactor
        (mul_nonneg (mul_nonneg hA.le (hq k).le) (sq_nonneg u))
      have hu2 : 1 ≤ u ^ 2 := one_le_pow₀ hu
      have htu := mul_le_mul_of_nonneg_left hu2 (mul_nonneg hT.le (hq k).le)
      have hz : (passageTime ω (vtx 0 0) (vtx (m k) (i k)) : ℝ) + T * q k ≤ q k * z + ℓ := by
        have hidentity : q k * z = q k * H + (A * q k * u ^ 2) * (2 * T) +
            2 * (T * q k * u ^ 2) := by dsimp only [z]; ring
        rw [hidentity]
        linarith only [herr, herr', hshape', hDq', htu]
      obtain ⟨hnonneg, hcost⟩ := intPoint_strip_le_of_free_le (mul_nonneg hT.le (hq k).le) hstrip hz
      change intEpiReach (E k ω) 0 (Y k) z
      dsimp only [E, intNaturalEpi]
      rw [int_gridEpi_reach_iff]
      exact ⟨0, i k, hzero.symm, rfl, hnonneg, hcost⟩
    have hmeas : Measurable (E k) :=
      int_measurable_gridEpi μ (t k) _ (q k) (w k) (hq k) (hw k) 0 (m k)
    have hmap' : (Ldisc k h : Measure intEpiSpace) (G k) = P (E k ⁻¹' G k) := by
      rw [hmap k h]
      exact Measure.map_apply hmeas (intPoint_reach_closed _ _ _).measurableSet
    rw [hmap']
    apply tsub_le_iff_right.mpr
    calc
      1 = P univ := (measure_univ (μ := P)).symm
      _ ≤ P ((E k ⁻¹' G k ∪ freeBad k) ∪ bad k) := measure_mono hcover
      _ ≤ (P (E k ⁻¹' G k) + P (freeBad k)) + P (bad k) :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ ≤ P (E k ⁻¹' G k) + (p + P (bad k)) := by
        rw [← add_assoc]
        exact add_le_add_left (add_le_add_right hfree' _) _
  exact intPoint_limit_reach (fun k => Ldisc k h) (L h) (hlim h) Y d z hY p
    (fun k => P (bad k)) hbad hprob

theorem int_limit_point_upper_tail_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_strictConvex : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_int_pair_tail : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 →
        ∀ n : ℕ, 1 ≤ n → ∀ q w : ℝ, 0 < q → 0 < w → envelopeB μ (1 / 10) 1 n t ≤ K * q → w ≤ q ^ 2 →
        ∀ a i : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ, |(j : ℝ) / m| ≤ 2 →
        ∀ v : ℝ, 1 ≤ v →
          P {ω | C * q * v ^ 2 * (intTimeFactor ((m : ℝ) / n) +
              Real.sqrt (|(j - t * m) / w|)) <
            |(passageTime ω (vtx a i) (vtx (a + m) (i + j)) : ℝ) -
              m * slopeCost μ ((j : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-v)))
    (h_int_strip_compare_on_window : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
      (hq : ∀ j, 0 < scaleR μ (n j) (t j))
      (a : ℕ → ℤ) (m : ℕ → ℕ) (α β : ℝ) (_hα : 0 < α)
      (_hm : ∀ᶠ j in atTop, α * n j ≤ (m j : ℝ) ∧ (m j : ℝ) ≤ β * n j)
      (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε),
      Tendsto (fun j =>
        let q := scaleR μ (n j) (t j)
        let w := q ^ 2
        let hw := sq_pos_of_pos (hq j)
        let b := a j + (m j : ℤ)
        P {ω | ∃ u v : ℤ, |intSpace (t j) w hw (a j) u| ≤ B ∧
          |intSpace (t j) w hw b v| ≤ B ∧
          (passageTime ω (vtx (a j) u) (vtx b v) : ℝ≥0∞) + ENNReal.ofReal (ε * q) <
            stripTime (a j) b ω (vtx (a j) u) (vtx b v)}) atTop (𝓝 0))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (K : ℝ) (hK : 1 ≤ K)
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
    (L : {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (Ldisc : ℕ → {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j h, (Ldisc j h : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (intDuration h.val (n j))))
    (hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop (𝓝 (L h))) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : {h : ℚ // 0 < h}, ∀ d : ℝ, |d| ≤ (h.val : ℝ) →
      ∀ u : ℝ, 1 ≤ u →
        1 - ENNReal.ofReal (Real.exp (-u)) ≤
          (L h : Measure intEpiSpace)
            {E | intEpiReach E 0 d ((h.val : ℝ) +
              C * u ^ 2 * (intTimeFactor (h.val : ℝ) + Real.sqrt |d|))} :=
  int_limit_point_upper_tail_of_inputs_core h_strictConvex h_int_pair_tail
    h_int_strip_compare_on_window F hexp hatom P hP μ hμ n t hn ht hq K hK hcmp L Ldisc hmap hlim

end FPPLattice

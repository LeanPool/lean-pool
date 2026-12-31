/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntPinLogic
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
import LeanPool.FPPFluctuations.Lattice.Convex.Secant
import LeanPool.FPPFluctuations.Lattice.Convex.Strict
import LeanPool.FPPFluctuations.Lattice.IntLimitPoint.Chord
import LeanPool.FPPFluctuations.Lattice.IntPinLogic.Averaging
import LeanPool.FPPFluctuations.Lattice.IntPowerScale
import LeanPool.FPPFluctuations.Lattice.PowGain.Costs
import LeanPool.FPPFluctuations.Lattice.PowPinMonge
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges

/-!
# Pinning in probability for the intrinsic strip

The concrete pin law supplies the clipped transfer gain in
`paper/lattice/intrinsic.tex`, lines 348–362. The scale equation controls
the tilt, so the terminal infima are almost surely finite at large lengths.
The clipped grid inequality then bounds the intrinsic width by the squared
clipping height with a constant fixed before the sequences and windows.
-/

public section

open CurvatureVariance CurvatureVariance.Infra.FPP Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

/-- Place a grid inside the two windows. Round the first start down from the
upper end of its interval and round the first pin up from the left endpoint.
Each start block accounts for `m` consecutive pins. -/
private theorem intPin_exists_grid {R : ℝ} (m : ℕ) (hm : 0 < m)
    (hR : 16 * (m : ℝ) ≤ R) (center : ℝ) :
    ∃ (B : ℕ) (i a : ℤ), i < 0 ∧ R / (16 * (m : ℝ)) ≤ (B : ℝ) ∧
      (∀ u : ℕ, u < B →
        -(R / 2) ≤ ((i - (u : ℤ) * (m : ℤ) : ℤ) : ℝ) ∧
        ((i - (u : ℤ) * (m : ℤ) : ℤ) : ℝ) ≤ -(R / 4)) ∧
      (∀ v : ℕ, v < B * m → |((a + (v : ℤ) : ℤ) : ℝ) - center| ≤ R) := by
  let B : ℕ := ⌊R / (8 * (m : ℝ))⌋₊
  let i : ℤ := ⌊-(R / 4)⌋
  let a : ℤ := ⌈center - R⌉
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  have hR₁ : 16 ≤ R := by linarith only [hm₁, hR]
  have hR₀ : 0 < R := by linarith only [hR₁]
  have hden : 0 < 8 * (m : ℝ) := by positivity
  have hBhi : (B : ℝ) ≤ R / (8 * (m : ℝ)) := Nat.floor_le (by positivity)
  have hBlo : R / (8 * (m : ℝ)) < (B : ℝ) + 1 := Nat.lt_floor_add_one _
  have hBmul : (B : ℝ) * m ≤ R / 8 := by
    have hh := (le_div_iff₀ hden).mp hBhi
    linarith only [hh]
  have hB : R / (16 * (m : ℝ)) ≤ (B : ℝ) := by
    have hden' : 0 < 16 * (m : ℝ) := by positivity
    apply (div_le_iff₀ hden').mpr
    have hh := (div_lt_iff₀ hden).mp hBlo
    linarith only [hh, hR]
  have hi₁ : (i : ℝ) ≤ -(R / 4) := Int.floor_le _
  have hi₂ : -(R / 4) < (i : ℝ) + 1 := Int.lt_floor_add_one _
  have hi : i < 0 := by
    exact_mod_cast (show (i : ℝ) < 0 by linarith only [hi₁, hR₀])
  refine ⟨B, i, a, hi, hB, ?_, ?_⟩
  · intro u hu
    have huB : (u : ℝ) ≤ B := by exact_mod_cast hu.le
    have huHi := (mul_le_mul_of_nonneg_right huB hm₀.le).trans hBmul
    have huLo : 0 ≤ (u : ℝ) * m := by positivity
    push_cast
    constructor <;> linarith only [hi₁, hi₂, huHi, huLo, hR₁]
  · intro v hv
    have hvB : (v : ℝ) ≤ (B : ℝ) * m := by exact_mod_cast hv.le
    have hvHi := hvB.trans hBmul
    have hvLo : (0 : ℝ) ≤ v := Nat.cast_nonneg _
    have ha₁ : center - R ≤ (a : ℝ) := Int.le_ceil _
    have ha₂ : (a : ℝ) < center - R + 1 := Int.ceil_lt_add_one _
    push_cast
    apply abs_le.mpr
    constructor <;> linarith only [ha₁, ha₂, hvHi, hvLo, hR₁]

/-- A second-difference bound of order `5 / 4` forces the scale to diverge uniformly
along any diverging sequence of lengths with slopes in the central chart. -/
private theorem intPin_tendsto_scaleR (μ : PtNorm 1) {C : ℝ} (hC : 0 < C)
    (hsecond : ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 →
      secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - 1 / 4))
    {n : ℕ → ℕ} {t : ℕ → ℝ} (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1) :
    Tendsto (fun j => scaleR μ (n j) (t j)) atTop atTop := by
  obtain ⟨c, hc, hgrowth⟩ := int_scaleR_growth_ge_of_secondDiff_le μ
    (p := (3 : ℝ) / 2 - 1 / 4) (by norm_num) hC zero_lt_one
    (fun s hs => hsecond s (hs.trans (by norm_num)))
  have he : (((3 : ℝ) / 2 - 1 / 4) - 1) / (2 * (3 / 2 - 1 / 4) - 1) = 1 / 6 := by norm_num
  rw [he] at hgrowth
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hp := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp hnR).const_mul_atTop hc
  refine tendsto_atTop.2 fun L => ?_
  filter_upwards [hp.eventually_ge_atTop L, hnR.eventually_ge_atTop 1] with j hj hj₁
  exact hj.trans (hgrowth (t j) (ht j) (n j) hj₁)

/-- The secant error and the extra tilt together cost at most `2 / q`
in the vertical Lipschitz bound. -/
private theorem intPin_abs_tilt_le (μ : PtNorm 1) {n : ℝ} (hn : 0 < n)
    {t γ κ : ℝ} (ht : |t| ≤ 1) (hγ : |γ| ≤ 1)
    (hgap : ∀ s : ℝ, |s| ≤ 1 → ∀ b : ℝ,
      (∀ u : ℝ, slopeCost μ s + b * (u - s) ≤ slopeCost μ u) →
      |b| ≤ μ.val (pt2 0 1) - κ) :
    let q := scaleR μ n t
    |symmSecant μ t (q ^ 2 / n) + γ / q| ≤ μ.val (pt2 0 1) - κ + 2 / q := by
  obtain ⟨b, hb⟩ := reg_exists_supporting_slope μ t
  obtain ⟨hq, hroot⟩ := Provider.scaleR_spec μ hn t
  let q := scaleR μ n t
  let u := q ^ 2 / n
  have hu : 0 < u := div_pos (pow_pos hq 2) hn
  have hratio : secondDiff μ t u / u = 1 / q := by
    have hsecond : secondDiff μ t u = q / n :=
      (eq_div_iff_mul_eq hn.ne').2 (by simpa only [mul_comm] using hroot)
    rw [hsecond]
    dsimp only [u]
    field_simp [hn.ne', hq.ne']
  have hsecant := abs_symmSecant_sub_le μ hu hb
  rw [hratio] at hsecant
  have hpert : |γ / q| ≤ 1 / q := by
    rw [abs_div, abs_of_pos hq]
    exact div_le_div_of_nonneg_right hγ hq.le
  change |symmSecant μ t u + γ / q| ≤ _
  calc
    _ ≤ |symmSecant μ t u| + |γ / q| := abs_add_le _ _
    _ ≤ (|symmSecant μ t u - b| + |b|) + |γ / q| :=
      add_le_add_left (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)) _
    _ ≤ (1 / q + (μ.val (pt2 0 1) - κ)) + 1 / q :=
      add_le_add (add_le_add hsecant (hgap t ht b hb)) hpert
    _ = _ := by ring

/-- Attainment for each pair of integer heights gives simultaneous finiteness. -/
private theorem intPin_ae_finite
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_assumptionW : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F), AssumptionW 1 F)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (κ : ℝ≥0) (hκ : 0 < κ)
    (N : ℕ) (hN : 2 ≤ N) (t p lam : ℝ)
    (hgap : |p| + |lam| ≤ μ.val (pt2 0 1) - κ) :
    ∀ᵐ ω ∂P, ∀ i a : ℤ, ∃ x : ℝ, powPinCost μ N t p lam i a ω = (x : EReal) := by
  obtain ⟨_, _, _, _, hattain⟩ :=
    pow_ae_terminalMin_attained_of_atom_lt_half F hexp ((h_assumptionW F hexp hatom).2) P hP μ hμ κ
    hκ
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun a => ?_
  let b := -(N * slopeCost μ t) + p * (i + N * t)
  let f (y : ℤ) := -p * (y : ℝ) + (b + lam * |(y : ℝ) - a|)
  have hf (y y' : ℤ) : |f y - f y'| ≤ (μ.val (pt2 0 1) - κ) * |(y : ℝ) - y'| :=
    (pow_gain_termCost_lipschitz p lam b a y y').trans
      (mul_le_mul_of_nonneg_right hgap (abs_nonneg _))
  have he : (fun y : ℤ => -(N * slopeCost μ t) - p * ((y : ℝ) - i - N * t) +
      lam * |(y : ℝ) - a|) = f := by
    funext y
    dsimp only [f, b]
    ring
  filter_upwards [(hattain N hN f hf i).2.1] with ω ⟨y, hy⟩
  unfold powPinCost
  rw [he]
  exact ⟨_, hy⟩

/-- Apply the clipped grid inequality with equally many start blocks and pin blocks.
Each row loses at most `(lam * m)²` from translating its pins. The remaining
gain is at least `bGain / 2` and there are at least `R / (16 * m)` rows. -/
private theorem intPin_width_le_of_gain
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (μ : PtNorm 1)
    (N : ℕ) (hN : 2 ≤ N) (t p lam : ℝ) (hlam : 0 ≤ lam)
    {R H : ℝ} (hH : 0 ≤ H) (center : ℝ) (m : ℕ) (hm : 0 < m)
    (hR : 16 * (m : ℝ) ≤ R) {bGain : ℝ}
    (hGain : 4 * (lam * m) ^ 2 < bGain)
    (hfinite : ∀ᵐ ω ∂P, ∀ i a : ℤ,
      ∃ x : ℝ, powPinCost μ N t p lam i a ω = (x : EReal))
    (hgain : ∀ i a : ℤ, |(a : ℝ) - center| ≤ R →
      -(R / 2) ≤ (i : ℝ) → (i : ℝ) ≤ -(R / 4) →
      (∫ ω, intLagCost H (powPinCost μ N t p lam (i - (m : ℤ)) (a - (m : ℤ)) ω)
        (powPinCost μ N t p lam 0 a ω) ∂P) + bGain ≤
      ∫ ω, intLagCost H (powPinCost μ N t p lam i a ω) (powPinCost μ N t p lam 0 a ω) ∂P) :
    bGain / (256 * (m : ℝ)) * R ≤ H ^ 2 := by
  let δ : ℝ := lam * m
  let L := powPinCost μ N t p lam
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  have hbGain : 0 < bGain := (by positivity : 0 ≤ 4 * δ ^ 2).trans_lt hGain
  have hmargin : bGain / 2 ≤ bGain - δ ^ 2 := by
    change 4 * δ ^ 2 < bGain at hGain
    linarith only [hGain, sq_nonneg δ]
  have hL (k a : ℤ) : Measurable (L k a) :=
    pow_gain_measurable_termCost N _ k
  have hmono (k : ℤ) (hk : k < 0) :
      ∀ᵐ ω ∂P, Monotone fun z : ℤ => (L k z ω).toReal - (L 0 z ω).toReal := by
    filter_upwards [hfinite] with ω hω
    intro a₁ a₂ ha
    rcases ha.lt_or_eq with ha | rfl
    · exact pow_pin_monge μ N hN t p lam hlam ω hω k 0 a₁ a₂ hk ha
    · exact le_rfl
  have hLip (k : ℤ) (_hk : k < 0) :
      ∀ᵐ ω ∂P, ∀ z, |(L k (z - (m : ℤ)) ω).toReal - (L k z ω).toReal| ≤ δ := by
    filter_upwards [hfinite] with ω hω
    intro z
    have h := pow_pin_cost_abs_sub_le μ N hN t p lam hlam ω k (z - (m : ℤ)) z
      (hω _ _) (hω _ _)
    simpa only [Int.cast_sub, Int.cast_natCast, sub_sub_cancel_left, abs_neg,
      abs_of_nonneg hm₀.le] using h
  obtain ⟨B, i, a, hi, hB, hiwindow, hawindow⟩ := intPin_exists_grid m hm hR center
  have hB₀ : (0 : ℝ) < B :=
    (div_pos (show 0 < R by linarith only [hR, hm₀]) (by positivity)).trans_le hB
  have hA₀ : 0 < (B : ℝ) * m := mul_pos hB₀ hm₀
  have hgrid := int_clipped_transfer_grid_bound P hH L hL hfinite hmono
    (B * m) B m i a hi bGain δ hLip (fun u hu v hv =>
      hgain _ _ (hawindow v hv) (hiwindow u hu).1 (hiwindow u hu).2)
  push_cast at hgrid
  have hsum : (B : ℝ) * (bGain - δ ^ 2) ≤ 8 * H ^ 2 := by
    apply (mul_le_mul_iff_right₀ hA₀).mp
    linarith only [hgrid]
  have hfinal : R / (16 * (m : ℝ)) * (bGain / 2) ≤ 8 * H ^ 2 :=
    (mul_le_mul hB hmargin (by positivity) hB₀.le).trans hsum
  calc
    _ = (R / (16 * (m : ℝ)) * (bGain / 2)) / 8 := by ring
    _ ≤ _ := (div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr (by linarith only [hfinal])

/-- The source pin estimate, conditional on the clipped gain and second-difference inputs. -/
theorem int_pin_of_atom_lt_half_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_strictConvex : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_assumptionW : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F), AssumptionW 1 F)
    (h_int_pin_clipped_gain :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ m : ℕ, 0 < m ∧ ∃ bGain Λ : ℝ, 0 < bGain ∧ 0 < Λ ∧
        ∀ lam : ℝ, 0 < lam → lam ≤ Λ →
        ∀ (n : ℕ → ℕ) (t : ℕ → ℝ), Tendsto n atTop atTop → (∀ j, |t j| ≤ 1) →
        ∀ h : ℚ, 1 ≤ h → h ≤ 2 → ∀ γ : ℝ, |γ| ≤ 1 →
        ∀ r v₀ : ℝ, 0 < r → r < 1 →
        ∀ (H : ℕ → ℝ), Tendsto H atTop atTop →
        Tendsto (fun j => H j / scaleR μ (n j) (t j) ^ 2) atTop (𝓝 0) →
        (∀ᶠ j in atTop,
          let N := intDuration h (n j)
          let q := scaleR μ (n j) (t j)
          let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
          let Fpin := fun i a ω => powPinCost μ N (t j) p lam i a ω
          ∀ i a : ℤ, (i, a) ∈ intPinBox (n j) N μ (t j) r v₀ →
            ENNReal.ofReal (0.95 : ℝ) ≤
              P {ω | Fpin i a ω ∈ Icc ((-(H j) / 4 : ℝ) : EReal) ((H j / 4 : ℝ) : EReal)}) →
        ∀ᶠ j in atTop,
          let N := intDuration h (n j)
          let q := scaleR μ (n j) (t j)
          let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
          let Fpin := fun i a ω => powPinCost μ N (t j) p lam i a ω
          let W := scaleR μ (n j) (t j) ^ 2
          ∀ i a : ℤ, |(a : ℝ) - t j * N - v₀ * W| ≤ r * W →
            -(r * W / 2) ≤ (i : ℝ) → (i : ℝ) ≤ -(r * W / 4) →
            (∫ ω, intLagCost (H j) (Fpin (i - (m : ℤ)) (a - (m : ℤ)) ω) (Fpin 0 a ω) ∂P) +
              bGain ≤ ∫ ω, intLagCost (H j) (Fpin i a ω) (Fpin 0 a ω) ∂P)
    (h_secondDiff_le_rpow_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
          (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
          (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
          (ε : ℝ) (_hε : 0 < ε) (_hε' : ε < 1 / 2),
          ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 →
            secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ lam c : ℝ, 0 < lam ∧ 0 < c ∧
    ∀ (n : ℕ → ℕ) (t : ℕ → ℝ), Tendsto n atTop atTop → (∀ j, |t j| ≤ 1) →
    (∀ j, 0 < scaleR μ (n j) (t j)) →
    ∀ h : ℚ, 1 ≤ h → h ≤ 2 → ∀ γ : ℝ, |γ| ≤ 1 →
    ∀ r v₀ : ℝ, 0 < r → r < 1 →
    ∀ (H : ℕ → ℝ), Tendsto H atTop atTop →
    Tendsto (fun j => H j / scaleR μ (n j) (t j) ^ 2) atTop (𝓝 0) →
    (∀ᶠ j in atTop,
      let N := intDuration h (n j)
      let q := scaleR μ (n j) (t j)
      let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
      let Fpin := fun i a ω => powPinCost μ N (t j) p lam i a ω
      ∀ i a : ℤ, (i, a) ∈ intPinBox (n j) N μ (t j) r v₀ →
        ENNReal.ofReal (0.95 : ℝ) ≤
          P {ω | Fpin i a ω ∈ Icc ((-(H j) / 4 : ℝ) : EReal) ((H j / 4 : ℝ) : EReal)}) →
    ∀ᶠ j in atTop, c * r * scaleR μ (n j) (t j) ^ 2 ≤ H j ^ 2 := by
  obtain ⟨m, hm, bGain, Λ, hbGain, hΛ, hgain⟩ :=
    h_int_pin_clipped_gain F hexp hatom P hP μ hμ
  obtain ⟨C, hC, hsecond⟩ :=
    h_secondDiff_le_rpow_of_atom_lt_half F hexp hatom P hP μ hμ (1 / 4)
      (by norm_num) (by norm_num)
  have hS := h_strictConvex F hexp hatom P hP μ hμ
  obtain ⟨κ, hκ, hgap⟩ := exists_abs_subgradient_le_of_strictConvex μ hS 1
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  -- Reserve part of the gap for the pin penalty and part for the tilt error.
  let lam := min Λ (min (κ / 4) (Real.sqrt (bGain / 8) / m))
  have hlam : 0 < lam := lt_min hΛ (lt_min (by positivity) (by positivity))
  have hlamΛ : lam ≤ Λ := min_le_left _ _
  have hlamκ : lam ≤ κ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hlamGain : lam * m ≤ Real.sqrt (bGain / 8) :=
    (le_div_iff₀ hm₀).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hsmall : 4 * (lam * m) ^ 2 < bGain := by
    have hsquare := pow_le_pow_left₀ (mul_nonneg hlam.le hm₀.le) hlamGain 2
    rw [Real.sq_sqrt (by positivity)] at hsquare
    linarith only [hsquare, hbGain]
  refine ⟨lam, bGain / (256 * m), hlam, div_pos hbGain (by positivity), ?_⟩
  intro n t hn ht hq h hh hh₂ γ hγ r v₀ hr hr₁ H hH hratio hpin
  let q (j : ℕ) := scaleR μ (n j) (t j)
  have hqTop : Tendsto q atTop atTop := intPin_tendsto_scaleR μ hC hsecond hn ht
  have hR : ∀ᶠ j in atTop, 16 * (m : ℝ) ≤ r * q j ^ 2 := by
    have hwidth :=
      ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hqTop).const_mul_atTop hr
    exact hwidth.eventually_ge_atTop _
  have htilt : ∀ᶠ j in atTop, 2 / q j ≤ κ / 4 := by
    filter_upwards [hqTop.eventually_ge_atTop (8 / κ)] with j hj
    have h := (div_le_iff₀ hκ).mp hj
    apply (div_le_iff₀ (hq j)).mpr
    linarith only [h]
  have htransfer := hgain lam hlam hlamΛ n t hn ht h hh hh₂ γ hγ r v₀ hr hr₁ H hH hratio hpin
  filter_upwards [hn.eventually_ge_atTop 3, hH.eventually_ge_atTop 0, hR, htilt, htransfer] with
    j hnj hHj hRj htiltj htransferj
  let N := intDuration h (n j)
  let p := symmSecant μ (t j) (q j ^ 2 / n j) + γ / q j
  let gap : ℝ≥0 := ⟨κ / 4, by positivity⟩
  have hgap_pos : 0 < gap := by exact_mod_cast (show 0 < κ / 4 by positivity)
  have hnjR : (3 : ℝ) ≤ n j := by exact_mod_cast hnj
  have hnpos : (0 : ℝ) < n j := by linarith only [hnjR]
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hhpos : (0 : ℝ) < (h : ℝ) := zero_lt_one.trans_le hhR
  have hN : 2 ≤ N := by
    have hfloor := (intPoint_duration_bounds hhpos (n j)).2
    have hmul := mul_le_mul_of_nonneg_right hhR hnpos.le
    have hNR : (2 : ℝ) ≤ N := by
      change 2 ≤ (intDuration h (n j) : ℝ)
      linarith only [hfloor, hmul, hnjR]
    exact_mod_cast hNR
  have hp := intPin_abs_tilt_le μ hnpos (ht j) hγ hgap
  change |p| ≤ μ.val (pt2 0 1) - κ + 2 / q j at hp
  have hpgap : |p| + |lam| ≤ μ.val (pt2 0 1) - (gap : ℝ) := by
    rw [abs_of_pos hlam]
    change |p| + lam ≤ μ.val (pt2 0 1) - κ / 4
    linarith only [hp, htiltj, hlamκ, hκ]
  have hfinite := intPin_ae_finite (Adm := Adm) h_assumptionW F hexp hatom P hP μ hμ gap hgap_pos N
    hN (t j) p lam hpgap
  -- The grid uses absolute terminal heights with the two center terms combined.
  have hwidth := intPin_width_le_of_gain P μ N hN (t j) p lam hlam.le hHj
    (t j * N + v₀ * q j ^ 2) m hm hRj hsmall hfinite (fun i a ha hi₁ hi₂ =>
      htransferj i a (by simpa only [← sub_sub] using ha) hi₁ hi₂)
  simpa only [mul_assoc] using hwidth

end FPPLattice

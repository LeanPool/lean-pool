/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.ApTight.Compact
import LeanPool.FPPFluctuations.Lattice.ApTight.Global
import LeanPool.FPPFluctuations.Lattice.ApTight.Local
import LeanPool.FPPFluctuations.Lattice.ApTight.StripClose
import LeanPool.FPPFluctuations.Lattice.ApCells.Size
import LeanPool.FPPFluctuations.Lattice.ApCells.Pair
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges

/-! Compactness and localization of the smooth endpoint minimization
(aperture.tex, lines 489–503, 515 and 527–530). -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

private noncomputable def apTight_centralHeight (c : ApertureChart) (N : ℤ) : ℤ :=
  round (c.slope * N)

private theorem apTight_left_center (c : ApertureChart) (μ : PtNorm 1) :
    (c.coords μ (vtx 0 0)).2 = 0 := by simp [aperture_face_coord]

private theorem apTight_round (c : ApertureChart) (N : ℤ) :
    |(apTight_centralHeight c N : ℝ) - c.slope * N| ≤ 1 / 2 :=
  (abs_sub_comm _ _).trans_le (abs_sub_round _)

private theorem apTight_right_center (c : ApertureChart) (μ : PtNorm 1) (N : ℤ) :
    |(c.coords μ (vtx N (apTight_centralHeight c N))).2| ≤ 1 / (2 * c.width μ) := by
  rw [aperture_face_coord, abs_div, abs_of_pos (c.width_pos μ), ← div_div]
  exact div_le_div_of_nonneg_right (apTight_round c N) (c.width_pos μ).le

private theorem apTight_strip_ready {P : Measure (Config 1)} {μ : PtNorm 1} {t₀ : ℝ}
    (S : ApertureRecordSeq P μ t₀) (N : ℕ → ℤ) (h : ℝ) (hh : 0 < h)
    (hN : Tendsto (fun j => (N j : ℝ) / S.n j) atTop (𝓝 h)) :
    ∀ᶠ j in atTop, 2 ≤ N j := by
  have hn : Tendsto (fun j => (S.n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp S.strictMono.tendsto_atTop
  filter_upwards [hN.eventually (Ioi_mem_nhds (half_lt_self hh)),
    hn.eventually_ge_atTop (4 / h)] with j hj hj'
  have hn' : 0 < (S.n j : ℝ) := by exact_mod_cast (S.one_le j)
  have he := (lt_div_iff₀ hn').mp (show h / 2 < (N j : ℝ) / S.n j from hj)
  have hb := (div_le_iff₀ hh).mp hj'
  exact_mod_cast (show (2 : ℝ) ≤ N j by nlinarith only [he, hb])

private theorem apTight_small_shape (c : ApertureChart) (μ : PtNorm 1)
    {R Y : ℝ} (hR : 0 < R) (hY : |Y| ≤ R) :
    c.shape μ (c.secant μ) (R, Y) ≤ |Y| := by
  have hm : R * (Y / R) = Y := mul_div_cancel₀ _ hR.ne'
  have he : c.shape μ (c.secant μ) (R, Y) = R * c.shape μ (c.secant μ) (1, Y / R) := by
    unfold ApertureChart.shape
    simp only [mul_one]
    rw [← mul_div_assoc, mul_sub]
    have hpt : R • pt2 c.length (c.slope * c.length + c.width μ * (Y / R)) =
        pt2 (c.length * R) (c.slope * c.length * R + c.width μ * Y) := by
      rw [apGeom_pt2_smul]
      congr 1
      · ring
      · linear_combination c.width μ * hm
    have hnorm := map_smul_eq_mul μ.val R (pt2 c.length (c.slope * c.length + c.width μ * (Y / R)))
    rw [hpt, Real.norm_eq_abs, abs_of_pos hR] at hnorm
    rw [hnorm, show R * (c.length * slopeCost μ c.slope + c.secant μ * c.width μ * (Y / R)) =
      c.length * R * slopeCost μ c.slope + c.secant μ * c.width μ * Y by
      linear_combination (c.secant μ * c.width μ) * hm]
  obtain ⟨_, _, _, hsmall, _, _⟩ := apertureChart_shape_bounds μ c
  have ha : |Y / R| ≤ 1 := by rw [abs_div, abs_of_pos hR, div_le_one hR]; exact hY
  calc
    _ = R * c.shape μ (c.secant μ) (1, Y / R) := he
    _ ≤ R * |Y / R| := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hsmall _ ha)) hR.le
    _ = |Y| := by rw [abs_div, abs_of_pos hR, mul_div_cancel₀ _ hR.ne']

private theorem apTight_pairFactor_bound {l H R Y : ℝ}
    (hl : 0 < l) (hlR : l ≤ R) (hRH : R ≤ H) (hY : |Y| ≤ 1) :
    aperturePairFactor R Y ≤ H ^ ((1 : ℝ) / 3) * max 1 (H ^ ((1 : ℝ) / 4)) +
      (H ^ ((8 : ℝ) / 15) + l ^ (-(1 : ℝ) / 15)) * max 1 (H ^ ((7 : ℝ) / 40)) := by
  have hR := hl.trans_le hlR
  have hneg := Real.rpow_le_rpow_of_nonpos hl hlR (by norm_num : (-(1 : ℝ) / 15) ≤ 0)
  have hpow : |Y| ^ ((3 : ℝ) / 5) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (abs_nonneg Y) hY (by norm_num : 0 ≤
      (3 : ℝ) / 5)
  have hterm : R ^ (-(1 : ℝ) / 15) * |Y| ^ ((3 : ℝ) / 5) ≤ l ^ (-(1 : ℝ) / 15) :=
    (mul_le_of_le_one_right (Real.rpow_nonneg hR.le _) hpow).trans hneg
  unfold aperturePairFactor
  have h₁ := Real.rpow_le_rpow hR.le hRH (by norm_num : 0 ≤ (1 : ℝ) / 3)
  have h₂ := Real.rpow_le_rpow hR.le hRH (by norm_num : 0 ≤ (1 : ℝ) / 4)
  have h₃ := Real.rpow_le_rpow hR.le hRH (by norm_num : 0 ≤ (8 : ℝ) / 15)
  have h₄ := Real.rpow_le_rpow hR.le hRH (by norm_num : 0 ≤ (7 : ℝ) / 40)
  have hH := hR.trans_le hRH
  gcongr

private theorem apTight_central_tail (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ))
    (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j)
    (N : ℕ → ℤ) (h : ℝ) (hh : 0 < h) (hN : Tendsto (fun j => (N j : ℝ) / S.n j) atTop (𝓝 h))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop, 2 ≤ N j ∧ 1 ≤ (S.chart hQ j).width μ ∧
      P {ω | (K : EReal) < (S.chart hQ j).stripKernel μ (N j) ω 0
        (apTight_centralHeight (S.chart hQ j) (N j))} ≤ ENNReal.ofReal ε := by
  let c := S.chart hQ
  let l := min (h / 2) 1
  let H := h + 1
  have hl : 0 < l := lt_min (half_pos hh) one_pos
  have hH : 0 < H := by dsimp [H]; positivity
  have hscale : ∀ᶠ j in atTop, l ≤ (N j : ℝ) / (c j).length ∧ (N j : ℝ) / (c j).length ≤ H := by
    filter_upwards [hN.eventually (Ioo_mem_nhds
      ((min_le_left (h / 2) 1).trans_lt (half_lt_self hh)) (show h < H by dsimp [H]; linarith))]
        with j hj
    exact ⟨hj.1.le, hj.2.le⟩
  obtain ⟨_, _, hsizes⟩ := apertureRecord_sizes_of_bounds F hexp
    (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  obtain ⟨_, _, hslope, _, hwidth, _, _, _, _⟩ := hsizes S hQ
  have hsl : ∀ᶠ j in atTop, |(c j).slope| ≤ 3 / 2 := by
    filter_upwards [Metric.tendsto_nhds.mp hslope (1 / 2) (by norm_num)] with j hj
    rw [Real.dist_eq] at hj
    have ha := abs_add_le ((c j).slope - t₀) t₀
    rw [sub_add_cancel] at ha
    linarith only [ha, hj, ht₀]
  obtain ⟨C, hC, hpair⟩ := exists_measure_aperture_pair_le F hexp
    (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  obtain ⟨v, (hve : Real.exp (-v) < ε / 2), hv⟩ :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.eventually (Iio_mem_nhds (half_pos hε))).and
      (eventually_ge_atTop (1 : ℝ))).exists
  let A := H ^ ((1 : ℝ) / 3) * max 1 (H ^ ((1 : ℝ) / 4)) +
    (H ^ ((8 : ℝ) / 15) + l ^ (-(1 : ℝ) / 15)) * max 1 (H ^ ((7 : ℝ) / 40))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hclose := apertureRecord_stripKernel_close F hexp hatom P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG S hQ N h hh hN 1 1 one_pos one_pos
  refine ⟨C * v * A + 2, by positivity, ?_⟩
  filter_upwards [apTight_strip_ready S N h hh hN, hscale, hsl, hpair S hQ,
    hwidth.eventually_ge_atTop (max 1 (1 / l)),
    hclose.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε)))] with j hj hR hsj hp hw
      hc
  let a := apTight_centralHeight (c j) (N j)
  let x := vtx 0 0
  let y := vtx (N j) a
  let R := (N j : ℝ) / (c j).length
  let Y := ((c j).coords μ y).2
  have hw₁ : 1 ≤ (c j).width μ := (le_max_left _ _).trans hw
  have hY₀ : |Y| ≤ 1 / (2 * (c j).width μ) := apTight_right_center (c j) μ (N j)
  have hY₁ : |Y| ≤ 1 := hY₀.trans (div_le_one (by positivity) |>.mpr (by linarith only [hw₁]))
  have hYR : |Y| ≤ R := hY₀.trans ((div_le_iff₀ (by positivity)).mpr (by
    have hh := (div_le_iff₀ hl).mp ((le_max_right _ _).trans hw)
    have hm := mul_le_mul_of_nonneg_right hR.1 ((c j).width_pos μ).le
    nlinarith only [hh, hm]))
  have hxy : x.1 < y.1 := by change 0 < N j; omega
  have hsxy : |((vtxY y : ℝ) - vtxY x)| ≤ 2 * ((y.1 : ℝ) - x.1) := by
    change |(a : ℝ) - (0 : ℤ)| ≤ 2 * ((N j : ℝ) - (0 : ℤ))
    simp only [Int.cast_zero, sub_zero]
    have hNJ : (2 : ℝ) ≤ N j := by exact_mod_cast hj
    have ha := abs_add_le ((a : ℝ) - (c j).slope * N j) ((c j).slope * N j)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg (by linarith only [hNJ] : 0 ≤ (N j : ℝ))] at ha
    have hm := mul_le_mul_of_nonneg_right hsj (show 0 ≤ (N j : ℝ) by linarith only [hNJ])
    linarith only [ha, hm, hNJ, apTight_round (c j) (N j)]
  have he : (c j).coords μ y - (c j).coords μ x = (R, Y) := by
    apply Prod.ext
    · rw [aperture_coords_sub_fst]
      change ((N j : ℝ) - (0 : ℤ)) / (c j).length = R
      simp [R]
    · change ((c j).coords μ y).2 - ((c j).coords μ x).2 = Y
      rw [apTight_left_center, sub_zero]
  have hfactor := apTight_pairFactor_bound hl hR.1 hR.2 hY₁
  have hcell : apertureCellTail (v / S.x j) ≤ v := by
    have hx := S.one_le_x j
    have hd : v / S.x j ≤ v := div_le_self (zero_le_one.trans hv) hx
    unfold apertureCellTail
    exact max_le ((Real.rpow_le_rpow (by positivity) hd (by norm_num)).trans (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hv (by norm_num : (7 : ℝ) / 10 ≤ 1))) hd
  have hbound : C * apertureCellTail (v / S.x j) * aperturePairFactor R Y ≤ C * v * A := by
    have h₁ := apertureCellTail_nonneg (div_nonneg (zero_le_one.trans hv) (zero_le_one.trans
      (S.one_le_x j)))
    have h₂ := aperturePairFactor_nonneg (hl.trans_le hR.1).le Y
    gcongr
  have hp' := hp x y hxy hsxy v hv
  change P {ω | C * apertureCellTail (v / S.x j) * aperturePairFactor
    (((c j).coords μ y - (c j).coords μ x).1) (((c j).coords μ y - (c j).coords μ x).2) <
      |((passageTime ω x y : ℝ) - μ.val (point y - point x)) / (c j).Q|} ≤ _ at hp'
  rw [he] at hp'
  let E : Set (Config 1) := {ω | C * apertureCellTail (v / S.x j) * aperturePairFactor R Y <
    |((passageTime ω x y : ℝ) - μ.val (point y - point x)) / (c j).Q|}
  let G : Set (Config 1) := {ω | ∃ i k : ℤ, |((c j).coords μ (vtx 0 i)).2| ≤ 1 ∧
    |((c j).coords μ (vtx (N j) k)).2| ≤ 1 ∧
    (((c j).freeKernel μ (N j) ω i k + 1 : ℝ) : EReal) < (c j).stripKernel μ (N j) ω i k}
  refine ⟨hj, hw₁, (measure_mono (t := E ∪ G) ?_).trans ((measure_union_le _ _).trans ?_)⟩
  · intro ω hω
    by_cases hbad : ω ∈ E
    · exact Or.inl hbad
    · apply Or.inr
      have hk : (c j).freeKernel μ (N j) ω 0 a ≤ |Y| +
          ((passageTime ω x y : ℝ) - μ.val (point y - point x)) / (c j).Q := by
        unfold ApertureChart.freeKernel
        change (c j).reduced μ ((c j).secant μ) x y _ ≤ _
        rw [aperture_reduced_eq_shape_add, he]
        exact add_le_add_left (apTight_small_shape (c j) μ (hl.trans_le hR.1) hYR) _
      have hres := (le_abs_self (((passageTime ω x y : ℝ) - μ.val (point y - point x)) / (c
        j).Q)).trans
        ((le_of_not_gt hbad).trans hbound)
      have hcompare : (((c j).freeKernel μ (N j) ω 0 a + 1 : ℝ) : EReal) <
          (c j).stripKernel μ (N j) ω 0 a :=
        (EReal.coe_le_coe_iff.mpr (by linarith only [hk, hres, hY₁])).trans_lt hω
      exact ⟨0, a, by simp [apTight_left_center], hY₁, hcompare⟩
  · rw [← show ε / 2 + ε / 2 = ε by ring, ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]
    exact add_le_add (hp'.trans (ENNReal.ofReal_le_ofReal hve.le)) hc.le

private theorem apTight_central_test (c : ApertureChart) (μ : PtNorm 1) {N : ℤ}
    (hN : 2 ≤ N) (ω : Config 1) {M lam : ℝ} (hM : 0 ≤ M) (hlam : 0 ≤ lam)
    (z : EuclideanSpace ℝ (Fin 2)) :
    c.penaltyPair μ N M lam ω z 0 (apTight_centralHeight c N) ≤
      (((c.stripKernel μ N ω 0 (apTight_centralHeight c N)).toReal +
        (2 * M * lam + M / c.width μ + 2 * M * ‖z‖) : ℝ) : EReal) := by
  let Y := (c.coords μ (vtx N (apTight_centralHeight c N))).2
  have hY : |Y| ≤ 1 / c.width μ :=
    (apTight_right_center c μ N).trans
      (div_le_div_of_nonneg_left zero_le_one (c.width_pos μ) (by linarith [c.width_pos μ]))
  have hZ (i : Fin 2) := aperture_center_apply_abs_le_norm z i
  have ha : |Y - z 1| ≤ 1 / c.width μ + ‖z‖ :=
    (abs_sub _ _).trans (add_le_add hY (hZ 1))
  have p₀ := (aperturePenalty_le_mul_add_abs hM hlam (-z 0)).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (abs_neg (z 0) ▸ hZ 0) lam) hM)
  have p₁ := (aperturePenalty_le_mul_add_abs hM hlam (Y - z 1)).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right ha lam) hM)
  rw [c.penaltyPair_eq_coe μ hN, EReal.coe_le_coe_iff, apTight_left_center, zero_sub]
  rw [div_eq_mul_inv]
  change _ + (aperturePenalty M lam (-z 0) + aperturePenalty M lam (Y - z 1)) ≤ _
  linarith only [p₀, p₁, show M * (1 / c.width μ) = M * (c.width μ)⁻¹ by rw [one_div]]

private theorem apTight_central_test_of_bound (c : ApertureChart) (μ : PtNorm 1) {N : ℤ}
    (hN : 2 ≤ N) {ω : Config 1} {K M lam : ℝ}
    (hK : c.stripKernel μ N ω 0 (apTight_centralHeight c N) ≤ (K : EReal))
    (hM : 0 ≤ M) (hlam : 0 ≤ lam) (z : EuclideanSpace ℝ (Fin 2)) :
    c.penalized μ N M lam ω z ≤
      ((K + (2 * M * lam + M / c.width μ + 2 * M * ‖z‖) : ℝ) : EReal) := by
  rw [c.stripKernel_eq_coe_reduced μ hN, EReal.coe_le_coe_iff] at hK
  refine (c.penalized_le_penaltyPair μ N M lam ω z 0 _).trans
    ((apTight_central_test c μ hN ω hM hlam z).trans ?_)
  rw [c.stripKernel_eq_coe_reduced μ hN, EReal.toReal_coe, EReal.coe_le_coe_iff]
  exact add_le_add_left hK _

private theorem apTight_measure_union_le (P : Measure (Config 1)) {A B : Set (Config 1)}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : P A ≤ ENNReal.ofReal a) (hB : P B ≤ ENNReal.ofReal b) :
    P (A ∪ B) ≤ ENNReal.ofReal (a + b) := by
  rw [ENNReal.ofReal_add ha hb]
  exact (measure_union_le A B).trans (add_le_add hA hB)

/-- Lemma tight, in a continuous-map realization of the penalized infima. The map equals the
physical infimum simultaneously at every center almost surely at each sufficiently large index. -/
theorem exists_aperturePenalty_tight (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ))
    (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j)
    (N : ℕ → ℤ) (h : ℝ) (hh : 0 < h) (hN : Tendsto (fun j => (N j : ℝ) / S.n j) atTop (𝓝 h))
    (M lam : ℝ) (hM : 1 ≤ M) (hlam : 0 < lam) (hlam₁ : lam ≤ 1) :
    ∃ U : ℕ → Config 1 → C(EuclideanSpace ℝ (Fin 2), ℝ),
      (∀ j, Measurable (U j)) ∧
      (∀ᶠ j in atTop,
        (∀ᵐ ω ∂P, ∀ z : EuclideanSpace ℝ (Fin 2),
          (S.chart hQ j).penalized μ (N j) M lam ω z = (U j ω z : EReal) ∧
          ∃ i k : ℤ, (S.chart hQ j).penaltyPair μ (N j) M lam ω z i k = (U j ω z : EReal)) ∧
        ∀ z : EuclideanSpace ℝ (Fin 2), Integrable (fun ω => U j ω z) P) ∧
      (∀ j ω, LipschitzWith (Real.toNNReal (2 * M)) (U j ω : EuclideanSpace ℝ (Fin 2) → ℝ)) ∧
      IsTightMeasureSet (Set.range fun j => P.map (U j)) := by
  classical
  let c := S.chart hQ
  obtain ⟨g, hg, htail, hfinite⟩ := apertureRecord_kernelDeficit_tight F hexp hatom P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG S hQ N h hh hN
  let U (j : ℕ) (ω : Config 1) : C(EuclideanSpace ℝ (Fin 2), ℝ) :=
    if hj : 2 ≤ N j then (c j).penalizedMap μ hj hg.le hM lam ω else 0
  have hm (j : ℕ) : Measurable (U j) := by
    by_cases hj : 2 ≤ N j
    · simpa only [U, dite_eq_left hj] using (c j).measurable_penalizedMap μ hj hg.le hM lam
    · simpa only [U, dite_eq_right hj] using (measurable_const (a := (0 : C(EuclideanSpace ℝ (Fin
    2), ℝ))))
  have hLip j ω : LipschitzWith (Real.toNNReal (2 * M))
      (U j ω : EuclideanSpace ℝ (Fin 2) → ℝ) := by
    by_cases hj : 2 ≤ N j
    · simpa only [U, dite_eq_left hj] using (c j).lipschitz_penalizedMap μ hj hg.le hM lam ω
    · simp only [U, dite_eq_right hj]
      exact LipschitzWith.const' (α := EuclideanSpace ℝ (Fin 2)) (0 : ℝ)
  have hready := apTight_strip_ready S N h hh hN
  have hreal : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ z : EuclideanSpace ℝ (Fin 2),
      (c j).penalized μ (N j) M lam ω z = (U j ω z : EReal) ∧
        ∃ i k : ℤ, (c j).penaltyPair μ (N j) M lam ω z i k = (U j ω z : EReal) := by
    filter_upwards [hready, hfinite] with j hj hDj
    filter_upwards [hDj.1] with ω hω
    simpa only [U, dite_eq_left hj] using (c j).penalizedMap_eq_attained μ hj hg.le hM lam hω
  refine ⟨U, hm, ?_, hLip, ?_⟩
  · obtain ⟨b, hb, hmoment⟩ := hexp
    filter_upwards [hready, hfinite, hreal] with j hj hDj hUj
    exact ⟨hUj, fun z => by
      simpa only [U, dite_eq_left hj] using (c j).integrable_penalizedMap F
        (integrable_coe_of_exp hb hmoment) P hP μ hj hg.le hM lam hDj.1 hDj.2 z⟩
  · refine aperture_tightMeasureSet_of_eval P U hm 0 _ hLip fun ε hε => ?_
    have he := half_pos hε
    obtain ⟨D, hD, hDt⟩ := htail (ε / 2) he
    obtain ⟨K, hK, hKt⟩ := apTight_central_tail F hexp hatom P hP μ hμ t₀ ht₀
      d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG S hQ N h hh hN (ε / 2) he
    refine ⟨D + K + 3 * M, ?_⟩
    filter_upwards [hDt, hKt] with j hDj ⟨hj, hwj, hKj⟩
    let A : Set (Config 1) := {ω | (D : EReal) < (c j).kernelDeficit μ (N j) g ω}
    let B : Set (Config 1) := {ω | (K : EReal) < (c j).stripKernel μ (N j) ω 0
      (apTight_centralHeight (c j) (N j))}
    have hbudget := apTight_measure_union_le P he.le he.le hDj hKj
    rw [show ε / 2 + ε / 2 = ε by ring] at hbudget
    refine (measure_mono (t := A ∪ B) ?_).trans hbudget
    intro ω hω
    by_contra hn
    have hd : (c j).kernelDeficit μ (N j) g ω ≤ (D : EReal) :=
      le_of_not_gt (fun h => hn (Or.inl h))
    have hk : (c j).stripKernel μ (N j) ω 0 (apTight_centralHeight (c j) (N j)) ≤ (K : EReal) :=
      le_of_not_gt (fun h => hn (Or.inr h))
    have hf := hd.trans_lt (EReal.coe_lt_top D)
    obtain ⟨hU, i, k, hopt⟩ := (c j).penalizedMap_eq_attained μ hj hg.le hM lam hf 0
    have hUeq : U j ω = (c j).penalizedMap μ hj hg.le hM lam ω := by simp only [U, dite_eq_left hj]
    rw [← hUeq] at hU hopt
    have hu := apTight_central_test_of_bound (c j) μ hj hk (zero_le_one.trans hM) hlam.le 0
    rw [hU, EReal.coe_le_coe_iff, norm_zero, mul_zero, add_zero] at hu
    have hl := (c j).real_penaltyPair_lower μ hj hg.le hD.le (zero_le_one.trans hM) lam hd 0 i k
    rw [hopt, EReal.toReal_coe] at hl
    simp only [PiLp.zero_apply, abs_zero, add_zero, mul_zero] at hl
    have hpos : 0 ≤ (M - 1 / 4) * (|((c j).coords μ (vtx 0 i)).2| +
        |((c j).coords μ (vtx (N j) k)).2|) :=
      mul_nonneg (by linarith only [hM]) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have hwidth : M / (c j).width μ ≤ M := div_le_self (zero_le_one.trans hM) hwj
    have hpen := mul_le_mul_of_nonneg_left hlam₁ (show 0 ≤ 2 * M by linarith only [hM])
    have hb : |U j ω 0| ≤ D + K + 3 * M :=
      abs_le.mpr ⟨by linarith only [hl, hpos, hK, hM],
        by linarith only [hu, hwidth, hpen, hD]⟩
    exact hb.not_gt hω

/-- Uniform collapse of all optimal endpoints at central centers, with an error independent
of both penalty parameters. -/
theorem aperturePenalty_collapse (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ))
    (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j)
    (N : ℕ → ℤ) (h : ℝ) (hh : 0 < h) (hN : Tendsto (fun j => (N j : ℝ) / S.n j) atTop (𝓝 h))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ᶠ j in atTop, let c := S.chart hQ j
      P {ω | ∃ (M lam : ℝ), 1 ≤ M ∧ 0 < lam ∧ lam ≤ 1 ∧ ∃ i k : ℤ,
        c.penaltyPair μ (N j) M lam ω 0 i k = c.penalized μ (N j) M lam ω 0 ∧
        2 * M * lam + M / c.width μ + Z <
          (M - 1 / 4) * (|(c.coords μ (vtx 0 i)).2| + |(c.coords μ (vtx (N j) k)).2|)} ≤
        ENNReal.ofReal ε := by
  let c := S.chart hQ
  obtain ⟨g, hg, htail, _⟩ := apertureRecord_kernelDeficit_tight F hexp hatom P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG S hQ N h hh hN
  have he := half_pos hε
  obtain ⟨D, hD, hDt⟩ := htail (ε / 2) he
  obtain ⟨K, hK, hKt⟩ := apTight_central_tail F hexp hatom P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG S hQ N h hh hN (ε / 2) he
  refine ⟨K + D, add_pos hK hD, ?_⟩
  filter_upwards [hDt, hKt] with j hDj ⟨hj, _, hKj⟩
  let A : Set (Config 1) := {ω | (D : EReal) < (c j).kernelDeficit μ (N j) g ω}
  let B : Set (Config 1) := {ω | (K : EReal) < (c j).stripKernel μ (N j) ω 0
    (apTight_centralHeight (c j) (N j))}
  have hbudget := apTight_measure_union_le P he.le he.le hDj hKj
  rw [show ε / 2 + ε / 2 = ε by ring] at hbudget
  refine (measure_mono (t := A ∪ B) ?_).trans hbudget
  rintro ω ⟨M, lam, hM, hlam, _, i, k, hopt, hfail⟩
  by_contra hn
  have hd : (c j).kernelDeficit μ (N j) g ω ≤ (D : EReal) :=
    le_of_not_gt (fun h => hn (Or.inl h))
  have hk : (c j).stripKernel μ (N j) ω 0 (apTight_centralHeight (c j) (N j)) ≤ (K : EReal) :=
    le_of_not_gt (fun h => hn (Or.inr h))
  have hu := apTight_central_test_of_bound (c j) μ hj hk (zero_le_one.trans hM) hlam.le 0
  rw [← hopt, (c j).penaltyPair_eq_coe μ hj, EReal.coe_le_coe_iff, norm_zero, mul_zero, add_zero]
    at hu
  have hl := (c j).real_penaltyPair_lower μ hj hg.le hD.le (zero_le_one.trans hM) lam hd 0 i k
  rw [(c j).penaltyPair_eq_coe μ hj, EReal.toReal_coe] at hl
  simp only [PiLp.zero_apply, abs_zero, add_zero, mul_zero, sub_zero] at hl
  simp only [PiLp.zero_apply, sub_zero] at hu
  change 2 * M * lam + M / (c j).width μ + (K + D) < _ at hfail
  linarith only [hu, hl, hfail]

/-- Simultaneous path and minimizing endpoint localization for compact windows of centers. -/
theorem aperturePenalty_window (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ))
    (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j)
    (N : ℕ → ℤ) (h : ℝ) (hh : 0 < h) (hN : Tendsto (fun j => (N j : ℝ) / S.n j) atTop (𝓝 h))
    (M lam B ε : ℝ) (hM : 1 ≤ M) (hlam : 0 < lam) (hlam₁ : lam ≤ 1) (hB : 0 < B) (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ j in atTop, let c := S.chart hQ j
      P {ω | ∃ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ≤ B ∧ ∃ i k : ℤ,
        c.penaltyPair μ (N j) M lam ω z i k = c.penalized μ (N j) M lam ω z ∧
        ∃ γ : (latticeGraph 1).Walk (vtx 0 i) (vtx (N j) k), IsStripWalk 0 (N j) γ ∧
          (walkCost ω γ : ℝ≥0∞) = stripTime 0 (N j) ω (vtx 0 i) (vtx (N j) k) ∧
          ∃ x ∈ γ.support, L < |(c.coords μ x).2|} ≤ ENNReal.ofReal ε := by
  let c := S.chart hQ
  obtain ⟨g, hg, htail, _⟩ := apertureRecord_kernelDeficit_tight F hexp hatom P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG S hQ N h hh hN
  have he : 0 < ε / 3 := by positivity
  obtain ⟨D, hD, hDt⟩ := htail (ε / 3) he
  obtain ⟨K, hK, hKt⟩ := apTight_central_tail F hexp hatom P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG S hQ N h hh hN (ε / 3) he
  let T := K + 3 * M + 2 * M * B
  let R := 2 * (T + D + 2 * M * B) + 1
  have hM₀ := zero_le_one.trans hM
  have hT : 0 < T := by dsimp [T]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨L, hL, hLt⟩ := apertureRecord_path_window F hexp hatom P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG S hQ N h hh hN R T (ε / 3) hR he
  refine ⟨L, hL, ?_⟩
  filter_upwards [hDt, hKt, hLt] with j hDj ⟨hj, hwj, hKj⟩ hLj
  let E : Set (Config 1) := {ω | (D : EReal) < (c j).kernelDeficit μ (N j) g ω}
  let G : Set (Config 1) := {ω | (K : EReal) < (c j).stripKernel μ (N j) ω 0
    (apTight_centralHeight (c j) (N j))}
  let H : Set (Config 1) := {ω | ∃ i k : ℤ, |((c j).coords μ (vtx 0 i)).2| ≤ R ∧
    |((c j).coords μ (vtx (N j) k)).2| ≤ R ∧
    ∃ γ : (latticeGraph 1).Walk (vtx 0 i) (vtx (N j) k),
      (c j).reduced μ ((c j).secant μ) (vtx 0 i) (vtx (N j) k) (walkCost ω γ : ℝ) ≤ T ∧
      ∃ x ∈ γ.support, InStrip 0 (N j) x ∧ L < |((c j).coords μ x).2|}
  have hbudget : P ((E ∪ G) ∪ H) ≤ ENNReal.ofReal (ε / 3 + ε / 3 + ε / 3) :=
    apTight_measure_union_le P (add_nonneg he.le he.le) he.le
      (apTight_measure_union_le P he.le he.le hDj hKj) hLj
  rw [show ε / 3 + ε / 3 + ε / 3 = ε by ring] at hbudget
  refine (measure_mono (t := (E ∪ G) ∪ H) ?_).trans hbudget
  rintro ω ⟨z, hz, i, k, hopt, γ, hγ, hcost, x, hx, hbad⟩
  by_cases hω : ω ∈ E ∪ G
  · exact Or.inl hω
  apply Or.inr
  have hd : (c j).kernelDeficit μ (N j) g ω ≤ (D : EReal) :=
    le_of_not_gt (fun h => hω (Or.inl h))
  have hk : (c j).stripKernel μ (N j) ω 0 (apTight_centralHeight (c j) (N j)) ≤ (K : EReal) :=
    le_of_not_gt (fun h => hω (Or.inr h))
  have hu := apTight_central_test_of_bound (c j) μ hj hk hM₀ hlam.le z
  rw [← hopt, (c j).penaltyPair_eq_coe μ hj, EReal.coe_le_coe_iff] at hu
  have hwidth : M / (c j).width μ ≤ M := div_le_self hM₀ hwj
  have hTwoM : 0 ≤ 2 * M := by positivity
  have hpen := mul_le_mul_of_nonneg_left hlam₁ hTwoM
  have hn := mul_le_mul_of_nonneg_left hz hTwoM
  have htest : ((c j).penaltyPair μ (N j) M lam ω z i k).toReal ≤ T := by
    rw [(c j).penaltyPair_eq_coe μ hj, EReal.toReal_coe]
    dsimp [T]
    linarith only [hu, hwidth, hpen, hn]
  have hl := (c j).real_penaltyPair_lower μ hj hg.le hD.le hM₀ lam hd z i k
  have hZ (a : Fin 2) := (aperture_center_apply_abs_le_norm z a).trans hz
  have hcent := mul_le_mul_of_nonneg_left (add_le_add (hZ 0) (hZ 1)) hM₀
  let X := ((c j).coords μ (vtx 0 i)).2
  let Y := ((c j).coords μ (vtx (N j) k)).2
  have hsum : |X| + |Y| ≤ R := by
    have hle := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ M - 1 / 4 by linarith only [hM])
      (add_nonneg (abs_nonneg X) (abs_nonneg Y))
    change (M - 1 / 4) * (|X| + |Y|) - (D + M * (|z 0| + |z 1|)) ≤ _ at hl
    dsimp [R]
    linarith only [hle, hl, htest, hcent]
  have hwalk : (c j).reduced μ ((c j).secant μ) (vtx 0 i) (vtx (N j) k)
      (walkCost ω γ : ℝ) ≤ T := by
    have hc := congrArg ENNReal.toReal hcost
    rw [ENNReal.coe_toReal] at hc
    rw [hc]
    rw [(c j).penaltyPair_eq_coe μ hj, (c j).stripKernel_eq_coe_reduced μ hj, EReal.toReal_coe,
      EReal.toReal_coe] at htest
    linarith only [htest, aperturePenalty_nonneg hM₀ lam (X - z 0),
      aperturePenalty_nonneg hM₀ lam (Y - z 1)]
  have hs : InStrip 0 (N j) (vtx 0 i) := ⟨le_rfl, by change 0 ≤ N j; omega⟩
  exact ⟨i, k, (le_add_of_nonneg_right (abs_nonneg Y)).trans hsum,
    (le_add_of_nonneg_left (abs_nonneg X)).trans hsum, γ, hwalk,
    x, hx, contact_support_inStrip γ hγ hs hx, hbad⟩

end FPPLattice

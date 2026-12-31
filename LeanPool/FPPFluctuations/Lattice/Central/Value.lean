/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.ApTight.Penalty
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import LeanPool.FPPFluctuations.Lattice.ApCells.Pair
import LeanPool.FPPFluctuations.Lattice.ApCells.Size
import LeanPool.FPPFluctuations.Lattice.ApTight.Local
import LeanPool.FPPFluctuations.Lattice.ApTight.StripClose
import LeanPool.FPPFluctuations.Lattice.Balance.Monge
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPFluctuations.CurvatureVariance.Paper.Proofs.Geometry.HitsFirst
import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Inputs.AeExistsIsPathWalkCostEqPassageTime
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-!
# The value of a convex aperture limit

The first hits of consecutive longitudinal faces split a long free geodesic.
The cost of each piece controls the translated penalized limit on its endpoint window.
-/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

theorem apertureCentral_vtx_add (a i b j : ℤ) :
    vtx a i + vtx b j = vtx (a + b) (i + j) := by
  rw [vtx.eq_1, vtx.eq_1, vtx.eq_1]
  rfl

theorem apertureCentral_coords_snd_translate (c : ApertureChart) (μ : PtNorm 1)
    (a i b j : ℤ) :
    (c.coords μ (vtx (a + b) (i + j))).2 =
      (c.coords μ (vtx a i)).2 + (c.coords μ (vtx b j)).2 := by
  simp only [ApertureChart.coords, vtx.eq_1, vtxY, Int.cast_add]
  rw [← add_div]
  congr 1
  ring

theorem apertureCentral_reduced_translate (c : ApertureChart) (μ : PtNorm 1) (b : ℝ)
    (a i N j m : ℤ) (cost : ℝ) :
    c.reduced μ b (vtx a i) (vtx (a + N) j) cost =
      c.reduced μ b (vtx 0 (i - m)) (vtx N (j - m)) cost := by
  simp only [ApertureChart.reduced, ApertureChart.linear, vtx.eq_1, vtxY,
    Int.cast_sub, Int.cast_add, Int.cast_zero]
  congr 1
  ring

theorem apertureCentral_freeKernel_translate (c : ApertureChart) (μ : PtNorm 1)
    (a m N i j : ℤ) (ω : Config 1) :
    c.freeKernel μ N (translate (vtx a m) ω) i j =
      c.reduced μ (c.secant μ) (vtx a (i + m)) (vtx (a + N) (j + m))
        (passageTime ω (vtx a (i + m)) (vtx (a + N) (j + m)) : ℝ) := by
  unfold ApertureChart.freeKernel
  rw [passageTime_translate, apertureCentral_vtx_add, apertureCentral_vtx_add,
    zero_add, add_comm N a,
    apertureCentral_reduced_translate c μ _ a (i + m) N (j + m) m,
    add_sub_cancel_right, add_sub_cancel_right]

theorem apertureCentral_stripKernel_translate (c : ApertureChart) (μ : PtNorm 1)
    (a m : ℤ) {N : ℤ} (hN : 2 ≤ N) (i j : ℤ) (ω : Config 1) :
    c.stripKernel μ N (translate (vtx a m) ω) i j =
      (c.reduced μ (c.secant μ) (vtx a (i + m)) (vtx (a + N) (j + m))
        (stripTime a (a + N) ω (vtx a (i + m)) (vtx (a + N) (j + m))).toReal : EReal) := by
  rw [c.stripKernel_eq_coe_reduced μ hN, stripTime_translate, apertureCentral_vtx_add,
    apertureCentral_vtx_add, show (vtx a m).1 = a from rfl, zero_add, add_comm N a,
    apertureCentral_reduced_translate c μ _ a (i + m) N (j + m) m,
    add_sub_cancel_right, add_sub_cancel_right]

theorem apertureCentral_round_coord_bound (c : ApertureChart) (μ : PtNorm 1) (a : ℤ) :
    |(c.coords μ (vtx a (round (c.slope * a)))).2| ≤ 1 / (2 * c.width μ) := by
  change |((round (c.slope * a) : ℤ) - c.slope * (a : ℝ)) / c.width μ| ≤ _
  rw [abs_div, abs_of_pos (c.width_pos μ), ← div_div]
  exact div_le_div_of_nonneg_right (by rw [abs_sub_comm]; exact abs_sub_round (c.slope * a))
    (c.width_pos μ).le

private theorem apertureCentral_center_norm_le (a b : ℝ) :
    ‖apertureBalanceCenter a b‖ ≤ |a| + |b| := by
  have he : apertureBalanceCenter a b =
      a • apertureBalanceCenter 1 0 + b • apertureBalanceCenter 0 1 := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [apertureBalanceCenter]
  have h₀ : ‖apertureBalanceCenter 1 0‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num [aperture_balance_center_zero, aperture_balance_center_one]
  have h₁ : ‖apertureBalanceCenter 0 1‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num [aperture_balance_center_zero, aperture_balance_center_one]
  rw [he]
  simpa only [norm_smul, h₀, h₁, mul_one, Real.norm_eq_abs] using
    norm_add_le (a • apertureBalanceCenter 1 0) (b • apertureBalanceCenter 0 1)

private theorem apertureCentral_support (H : ℝ → ℝ) (hH : ConvexOn ℝ univ H) :
    ∃ b : ℝ, ∀ v, H 0 + b * v ≤ H v := by
  let b := derivWithin H (Ioi 0) 0
  have hzero : (0 : ℝ) ∈ interior (univ : Set ℝ) := by simp
  refine ⟨b, fun v => ?_⟩
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · have hs := (hH.slope_le_leftDeriv_of_mem_interior (mem_univ _) hzero hv).trans
      (hH.leftDeriv_le_rightDeriv_of_mem_interior hzero)
    change slope H v 0 ≤ b at hs
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hv)] at hs
    linarith only [hs]
  · simp
  · have hs := hH.rightDeriv_le_slope_of_mem_interior hzero (mem_univ _) hv
    change b ≤ slope H 0 v at hs
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hv)] at hs
    linarith only [hs]

private theorem apertureCentral_shape_scale (c : ApertureChart) (μ : PtNorm 1)
    (b r u : ℝ) (hr : 0 ≤ r) :
    c.shape μ b (r, r * u) = r * c.shape μ b (1, u) := by
  unfold ApertureChart.shape
  simp only [mul_one]
  rw [show c.length * r = r * c.length by ring,
    show c.slope * c.length * r + c.width μ * (r * u) =
      r * (c.slope * c.length + c.width μ * u) by ring, ← apGeom_pt2_smul,
    map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hr]
  ring

private theorem apertureCentral_shape_le_abs (c : ApertureChart) (μ : PtNorm 1) {r u : ℝ}
    (hr : 0 < r) (hu : |u| ≤ r) : c.shape μ (c.secant μ) (r, u) ≤ |u| := by
  have hu' : |u / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr, one_mul]
    exact hu
  have h := (apertureChart_shape_bounds μ c).2.2.2.1 (u / r) hu'
  rw [show (r, u) = (r, r * (u / r)) by congr 1; field_simp, apertureCentral_shape_scale _ _ _ _ _
    hr.le]
  calc
    _ ≤ r * |u / r| := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) hr.le
    _ = _ := by rw [abs_div, abs_of_pos hr]; field_simp

private theorem apertureCentral_pairFactor_le {r u : ℝ} (hr : 1 ≤ r) (hu : |u| ≤ 1) :
    aperturePairFactor r u ≤ 3 * r ^ ((17 : ℝ) / 24) := by
  have hr₀ := zero_lt_one.trans_le hr
  have h₁ : 1 ≤ r ^ ((1 : ℝ) / 4) := Real.one_le_rpow hr (by norm_num)
  have h₂ : 1 ≤ r ^ ((7 : ℝ) / 40) := Real.one_le_rpow hr (by norm_num)
  have hu' : |u| ^ ((3 : ℝ) / 5) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (abs_nonneg _) hu
      (by norm_num : (0 : ℝ) ≤ 3 / 5)
  rw [aperturePairFactor, max_eq_right h₁, max_eq_right h₂, add_mul, ← Real.rpow_add hr₀,
    ← Real.rpow_add hr₀, mul_right_comm (r ^ (-(1 : ℝ) / 15)), ← Real.rpow_add hr₀]
  have h₃ := Real.rpow_le_rpow_of_exponent_le hr
    (by norm_num : (1 : ℝ) / 3 + 1 / 4 ≤ 17 / 24)
  have h₄ := Real.rpow_le_rpow_of_exponent_le hr
    (by norm_num : -(1 : ℝ) / 15 + 7 / 40 ≤ 17 / 24)
  have h₅ := mul_le_of_le_one_right (Real.rpow_nonneg hr₀.le (-(1 : ℝ) / 15 + 7 / 40)) hu'
  rw [show (8 : ℝ) / 15 + 7 / 40 = 17 / 24 by norm_num]
  linarith only [h₃, h₄, h₅]

private theorem apertureCentral_tail_le_four {x : ℝ} (hx : 1 ≤ x) :
    apertureCellTail (4 / x) ≤ 4 := by
  have hx₀ := zero_lt_one.trans_le hx
  have h : 4 / x ≤ 4 := (div_le_iff₀ hx₀).mpr (by linarith only [hx])
  unfold apertureCellTail
  refine max_le ?_ h
  exact (Real.rpow_le_rpow (by positivity) h (by norm_num)).trans
    (by simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
        (by norm_num : (7 : ℝ) / 10 ≤ 1)))

theorem apertureCentral_coords_zero (c : ApertureChart) (μ : PtNorm 1) :
    c.coords μ 0 = (0, 0) := by
  simp only [ApertureChart.coords, show (0 : Vertex 1).1 = 0 from rfl,
    show vtxY (0 : Vertex 1) = 0 from rfl, Int.cast_zero, mul_zero, sub_zero, zero_div]

private theorem apertureCentral_long_chord_tail (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1)
    (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ))
    (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ → ℤ) (s : ℝ), 2 ≤ s →
      Tendsto (fun j => (N j : ℝ) / S.n j) atTop (𝓝 s) →
      ∀ᶠ j in atTop, let c := S.chart hQ j
        P {ω | C * s ^ ((17 : ℝ) / 24) + 1 <
          c.freeKernel μ (N j) ω 0 (round (c.slope * N j))} ≤ ENNReal.ofReal (Real.exp (-4)) := by
  obtain ⟨C, hC, hpair⟩ := exists_measure_aperture_pair_le F hexp hzero P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  obtain ⟨_, _, hsize⟩ := apertureRecord_sizes_of_bounds F hexp hzero P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  obtain ⟨_, _, ht, _, hw, _, _, _, _⟩ := hsize S hQ
  let c := S.chart hQ
  have ht' : ∀ᶠ j in atTop, |(c j).slope| ≤ 3 / 2 :=
    (((continuous_abs.tendsto t₀).comp ht).eventually
      (gt_mem_nhds (show |t₀| < 3 / 2 by linarith only [ht₀]))).mono fun _ hj => hj.le
  let p : ℝ := 17 / 24
  refine ⟨4 * C * 3 * (2 : ℝ) ^ p, by positivity, fun N s hs hN => ?_⟩
  have hN' := hN.eventually (Ioo_mem_nhds (show (1 : ℝ) < s by linarith only [hs])
    (show s < 2 * s by linarith only [hs]))
  filter_upwards [hpair S hQ, hN', ht', hw.eventually_ge_atTop (1 : ℝ)] with j hj hNj htj hwj
  let y := vtx (N j) (round ((c j).slope * N j))
  let u := ((c j).coords μ y).2
  let l := ((c j).coords μ y).1
  have hl₁ : 1 ≤ l := hNj.1.le
  have hl₂ : l ≤ 2 * s := hNj.2.le
  have hNpos : 0 < (N j : ℝ) :=
    (div_pos_iff_of_pos_right (c j).length_pos).mp (zero_lt_one.trans_le hl₁)
  have hN₁ : 1 ≤ (N j : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ N j by exact_mod_cast hNpos)
  have hu : |u| ≤ 1 :=
    (apertureCentral_round_coord_bound (c j) μ (N j)).trans
      ((div_le_iff₀ (by positivity : 0 < 2 * (c j).width μ)).mpr (by linarith only [hwj]))
  have hround : |(vtxY y : ℝ) - (c j).slope * N j| ≤ 1 / 2 := by
    change |((round ((c j).slope * N j) : ℤ) : ℝ) - (c j).slope * N j| ≤ _
    rw [abs_sub_comm]
    exact abs_sub_round _
  have hy : |(vtxY y : ℝ) - vtxY (0 : Vertex 1)| ≤ 2 * ((y.1 : ℝ) - (0 : Vertex 1).1) := by
    rw [show vtxY (0 : Vertex 1) = 0 from rfl, show (0 : Vertex 1).1 = 0 from rfl,
      Int.cast_zero, sub_zero, sub_zero]
    change |(vtxY y : ℝ)| ≤ 2 * (N j : ℝ)
    calc
      _ ≤ |(vtxY y : ℝ) - (c j).slope * N j| + |(c j).slope * N j| := by
        simpa only [sub_add_cancel] using abs_add_le ((vtxY y : ℝ) - (c j).slope * N j)
          ((c j).slope * N j)
      _ ≤ 1 / 2 + (3 / 2 : ℝ) * N j := by
        rw [abs_mul, abs_of_pos hNpos]
        exact add_le_add hround (mul_le_mul_of_nonneg_right htj hNpos.le)
      _ ≤ _ := by linarith only [hN₁]
  have hxy : (0 : Vertex 1).1 < y.1 := by exact_mod_cast hNpos
  refine (measure_mono ?_).trans (hj 0 y hxy hy 4 (by norm_num))
  intro ω hω
  have hcoord : (c j).coords μ y - (c j).coords μ 0 = (l, u) := by
    rw [apertureCentral_coords_zero, show ((0, 0) : ℝ × ℝ) = 0 from rfl, sub_zero]
  change _ < |((passageTime ω 0 y : ℝ) - μ.val (point y - point 0)) / (c j).Q|
  rw [hcoord]
  have hred : (c j).freeKernel μ (N j) ω 0 (round ((c j).slope * N j)) =
      (c j).shape μ ((c j).secant μ) (l, u) +
        ((passageTime ω 0 y : ℝ) - μ.val (point y - point 0)) / (c j).Q := by
    rw [ApertureChart.freeKernel, show vtx 0 0 = (0 : Vertex 1) from rfl,
      aperture_reduced_eq_shape_add, hcoord]
  have hshape := (apertureCentral_shape_le_abs (c j) μ (zero_lt_one.trans_le hl₁)
    (hu.trans hl₁)).trans hu
  have hfactor := (apertureCentral_pairFactor_le hl₁ hu).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans hl₁) hl₂ (by norm_num : 0 ≤ p))
      (by norm_num : (0 : ℝ) ≤ 3))
  have hfac₀ := aperturePairFactor_nonneg (zero_le_one.trans hl₁) u
  have hprod :
      C * apertureCellTail (4 / S.x j) * aperturePairFactor l u ≤ 4 * C * 3 * 2 ^ p * s ^ p := by
    calc
      _ ≤ (C * 4) * (3 * (2 * s) ^ p) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (apertureCentral_tail_le_four (S.one_le_x j)) hC.le)
          hfactor hfac₀ (by positivity)
      _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith only [hs])]; ring
  change 4 * C * 3 * 2 ^ p * s ^ p + 1 < _ at hω
  rw [hred] at hω
  exact hprod.trans_lt ((show _ < ((passageTime ω 0 y : ℝ) - μ.val (point y - point 0)) / (c j).Q
    by linarith only [hω, hshape]).trans_le (le_abs_self _))

private theorem apertureCentral_walk_lower (c : ApertureChart) (μ : PtNorm 1) (ω : Config 1)
    (N : ℤ) (hN : 0 < N) (D b L : ℝ) (K : ℕ)
    (hseg : ∀ i : ℕ, i < K → ∀ x y : Vertex 1, x.1 = (i : ℤ) * N →
      y.1 = ((i : ℤ) + 1) * N → |(c.coords μ x).2| ≤ L → |(c.coords μ y).2| ≤ L →
      D + b * ((c.coords μ y).2 - (c.coords μ x).2) ≤
        c.reduced μ (c.secant μ) x y (passageTime ω x y : ℝ)) :
    ∀ (k : ℕ) (i : ℕ), i + k ≤ K → ∀ {x y : Vertex 1} (γ : (latticeGraph 1).Walk x y),
      x.1 = (i : ℤ) * N → y.1 = ((i + k : ℕ) : ℤ) * N →
      (∀ z ∈ γ.support, InStrip 0 ((K : ℤ) * N) z → |(c.coords μ z).2| ≤ L) →
      0 < k → (k : ℝ) * D + b * ((c.coords μ y).2 - (c.coords μ x).2) ≤
        c.reduced μ (c.secant μ) x y (walkCost ω γ : ℝ) := by
  classical
  intro k
  induction k with
  | zero => intro i hi x y γ hx hy hwin hk; omega
  | succ k ih =>
    intro i hi x y γ hx hy hwin hk
    have hni : (i : ℤ) * N ≤ ((i : ℤ) + 1) * N := by
      rw [add_mul, one_mul]; omega
    have hiy : ((i : ℤ) + 1) * N ≤ y.1 := by
      rw [hy]
      exact mul_le_mul_of_nonneg_right (by omega) hN.le
    have hxs : InStrip 0 ((K : ℤ) * N) x := by
      change 0 ≤ x.1 ∧ x.1 ≤ (K : ℤ) * N
      rw [hx]
      exact ⟨by positivity, mul_le_mul_of_nonneg_right (by omega) hN.le⟩
    have hys : InStrip 0 ((K : ℤ) * N) y := by
      change 0 ≤ y.1 ∧ y.1 ≤ (K : ℤ) * N
      rw [hy]
      exact ⟨by positivity, mul_le_mul_of_nonneg_right (by omega) hN.le⟩
    by_cases hk₀ : k = 0
    · subst k
      have hy' : y.1 = ((i : ℤ) + 1) * N := by simpa only [Nat.zero_add, Nat.cast_add,
        Nat.cast_one] using hy
      have hl := hseg i (by omega) x y hx hy'
        (hwin x γ.start_mem_support hxs) (hwin y γ.end_mem_support hys)
      rw [Nat.cast_one, one_mul]
      exact hl.trans (div_le_div_of_nonneg_right
        (sub_le_sub_right (by exact_mod_cast passageTime_le_walkCost ω γ) _) c.Q_pos.le)
    · obtain ⟨m, _, hm⟩ := CurvatureVariance.Paper.Proofs.Geometry.exists_getVert_fst_eq γ
        (hx ▸ hni) (k := γ.length) (by simpa only [SimpleGraph.Walk.getVert_length] using hiy)
      let z := γ.getVert m
      have hz : z.1 = ((i : ℤ) + 1) * N := hm
      have hzs : InStrip 0 ((K : ℤ) * N) z := by
        change 0 ≤ z.1 ∧ z.1 ≤ (K : ℤ) * N
        exact ⟨by rw [hz]; positivity, by rw [hz]; exact hiy.trans hys.2⟩
      have hleft := hseg i (by omega) x z hx hz
        (hwin x γ.start_mem_support hxs) (hwin z (γ.getVert_mem_support _) hzs)
      let hmem := γ.getVert_mem_support m
      have hright := ih (i + 1) (by omega) (γ.dropUntil z hmem)
        (by simpa only [Nat.cast_add, Nat.cast_one] using hz)
        (by simpa only [show i + 1 + k = i + (k + 1) by omega] using hy)
        (fun v hv hs => hwin v (γ.support_dropUntil_subset_support hmem hv) hs) (by omega)
      have hleft' : _ ≤ c.reduced μ (c.secant μ) x z (walkCost ω (γ.takeUntil z hmem) : ℝ) :=
        hleft.trans (div_le_div_of_nonneg_right
          (sub_le_sub_right (by exact_mod_cast passageTime_le_walkCost ω _) _) c.Q_pos.le)
      have hadd :
          c.reduced μ (c.secant μ) x z (walkCost ω (γ.takeUntil z hmem) : ℝ) +
            c.reduced μ (c.secant μ) z y (walkCost ω (γ.dropUntil z hmem) : ℝ) =
          c.reduced μ (c.secant μ) x y (walkCost ω γ : ℝ) := by
        have hc : walkCost ω (γ.takeUntil z hmem) + walkCost ω (γ.dropUntil z hmem) =
            walkCost ω γ := by rw [← walkCost_append, γ.take_spec hmem]
        rw [← hc, NNReal.coe_add]
        unfold ApertureChart.reduced ApertureChart.linear
        ring
      rw [Nat.cast_succ, ← hadd]
      linarith only [hleft', hright]

private theorem apertureCentral_segment_lower (c : ApertureChart) (μ : PtNorm 1)
    (a N : ℤ) (M lam L ε b : ℝ) (hlam : 0 ≤ lam) (_hL : 0 < L)
    (hwidth : 1 ≤ c.width μ)
    (H : ℝ → ℝ) (hsupp : ∀ v, H 0 + b * v ≤ H v)
    (U : C(EuclideanSpace ℝ (Fin 2), ℝ)) (ω : Config 1)
    (hrepr : ∀ z, c.penalized μ N M lam (translate (vtx a (round (c.slope * a))) ω) z =
      (U z : EReal))
    (hclose : ∀ i j : ℤ, |(c.coords μ (vtx 0 i)).2| ≤ L + 1 →
      |(c.coords μ (vtx N j)).2| ≤ L + 1 →
      c.stripKernel μ N (translate (vtx a (round (c.slope * a))) ω) i j ≤
        ((c.freeKernel μ N (translate (vtx a (round (c.slope * a))) ω) i j + ε : ℝ) : EReal))
    (hlim : ∀ z, ‖z‖ ≤ 2 * (L + 1) → |U z - H (z 1 - z 0)| ≤ ε)
    (x y : Vertex 1) (hx : x.1 = a) (hy : y.1 = a + N)
    (hX : |(c.coords μ x).2| ≤ L) (hY : |(c.coords μ y).2| ≤ L) :
    H 0 - 2 * M * lam - 2 * ε + b * ((c.coords μ y).2 - (c.coords μ x).2) ≤
      c.reduced μ (c.secant μ) x y (passageTime ω x y : ℝ) := by
  let m := round (c.slope * a)
  let i := vtxY x - m
  let j := vtxY y - m
  let X := (c.coords μ (vtx 0 i)).2
  let Y := (c.coords μ (vtx N j)).2
  let s := (c.coords μ (vtx a m)).2
  have hx' : x = vtx a (i + m) := by
    have he : x = vtx x.1 (vtxY x) := by
      apply Prod.ext
      · rfl
      funext l
      rw [show l = 0 from Subsingleton.elim _ _]
      rfl
    conv_lhs => rw [he]
    rw [hx, show i + m = vtxY x by dsimp [i]; omega]
  have hy' : y = vtx (a + N) (j + m) := by
    have he : y = vtx y.1 (vtxY y) := by
      apply Prod.ext
      · rfl
      funext l
      rw [show l = 0 from Subsingleton.elim _ _]
      rfl
    conv_lhs => rw [he]
    rw [hy, show j + m = vtxY y by dsimp [j]; omega]
  have hxs : (c.coords μ x).2 = X + s := by
    rw [hx', show a = 0 + a by omega, apertureCentral_coords_snd_translate]
  have hys : (c.coords μ y).2 = Y + s := by
    rw [hy', add_comm a N, apertureCentral_coords_snd_translate]
  have hs : |s| ≤ 1 :=
    (apertureCentral_round_coord_bound c μ a).trans
      ((div_le_iff₀ (by positivity)).mpr (by linarith only [hwidth]))
  have hX' : |X| ≤ L + 1 := by
    rw [show X = (c.coords μ x).2 - s by linarith only [hxs]]
    exact (abs_sub _ _).trans (add_le_add hX hs)
  have hY' : |Y| ≤ L + 1 := by
    rw [show Y = (c.coords μ y).2 - s by linarith only [hys]]
    exact (abs_sub _ _).trans (add_le_add hY hs)
  let z := apertureBalanceCenter X Y
  have hz0 : z 0 = X := rfl
  have hz1 : z 1 = Y := rfl
  have hz : ‖z‖ ≤ 2 * (L + 1) :=
    (apertureCentral_center_norm_le X Y).trans (by linarith only [hX', hY'])
  have hpen : aperturePenalty M lam 0 = M * lam := by
    simp only [aperturePenalty, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero,
      Real.sqrt_sq_eq_abs, abs_of_nonneg hlam]
  have hp := c.penalized_le_penaltyPair μ N M lam (translate (vtx a m) ω) z i j
  rw [hrepr, ApertureChart.penaltyPair, hz0, hz1] at hp
  change (U z : EReal) ≤ c.stripKernel μ N (translate (vtx a m) ω) i j +
    ((aperturePenalty M lam (X - X) + aperturePenalty M lam (Y - Y) : ℝ) : EReal) at hp
  rw [sub_self, sub_self, hpen] at hp
  have hf := add_le_add_left (hclose i j hX' hY')
    ((M * lam + M * lam : ℝ) : EReal)
  have hf' := hp.trans hf
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, apertureCentral_freeKernel_translate,
    ← hx', ← hy'] at hf'
  have hu := (abs_le.mp (hlim z hz)).1
  rw [hz0, hz1] at hu
  have hh := hsupp (Y - X)
  rw [show Y - X = (c.coords μ y).2 - (c.coords μ x).2 by linarith only [hxs, hys]] at hh hu
  linarith only [hu, hh, hf']

private theorem apertureCentral_exists_count (h C d : ℝ) (hh : 0 < h) (hd : 0 < d) :
    ∃ k : ℕ, 0 < k ∧ 2 ≤ (k : ℝ) * h ∧ C * ((k : ℝ) * h) ^ ((17 : ℝ) / 24) + 2 <
      (k : ℝ) * d := by
  have hn : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun k : ℕ => (k : ℝ) * h) atTop atTop := hn.atTop_mul_const hh
  have hp : Tendsto (fun k : ℕ => (k : ℝ) ^ ((17 : ℝ) / 24 - 1)) atTop (𝓝 0) := by
    rw [show (17 : ℝ) / 24 - 1 = -(7 / 24) by norm_num]
    exact (tendsto_rpow_neg_atTop (by norm_num)).comp hn
  have h2 : Tendsto (fun k : ℕ => 2 / (k : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using hn.inv_tendsto_atTop.const_mul (2 : ℝ)
  have ht := (hp.const_mul (C * h ^ ((17 : ℝ) / 24))).add h2
  have he : ∀ᶠ k : ℕ in atTop,
      C * h ^ ((17 : ℝ) / 24) * (k : ℝ) ^ ((17 : ℝ) / 24 - 1) + 2 / (k : ℝ) < d :=
    ht.eventually (gt_mem_nhds (by simpa only [mul_zero, add_zero] using hd))
  obtain ⟨k, ⟨hk, hkh⟩, he'⟩ := (((eventually_gt_atTop (0 : ℕ)).and
    (hs.eventually_ge_atTop 2)).and he).exists
  have hk₀ : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨k, hk, hkh, ?_⟩
  rw [Real.rpow_sub hk₀, Real.rpow_one, ← mul_div_assoc, ← add_div,
    div_lt_iff₀ hk₀] at he'
  rw [Real.mul_rpow hk₀.le hh.le]
  linarith only [he', show C * h ^ ((17 : ℝ) / 24) * (k : ℝ) ^ ((17 : ℝ) / 24) =
    C * ((k : ℝ) ^ ((17 : ℝ) / 24) * h ^ ((17 : ℝ) / 24)) by ring]

theorem apertureCentral_eventually_length_ge_two
    {P : Measure (Config 1)} {μ : PtNorm 1} {t₀ : ℝ} (S : ApertureRecordSeq P μ t₀)
    (N : ℕ → ℤ) {h : ℝ} (hh : 0 < h)
    (hN : Tendsto (fun j => (N j : ℝ) / S.n j) atTop (𝓝 h)) :
    ∀ᶠ j in atTop, 2 ≤ N j := by
  have hn : Tendsto (fun j => (S.n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp S.strictMono.tendsto_atTop
  filter_upwards [hN.eventually (lt_mem_nhds (half_lt_self hh)),
    hn.eventually_ge_atTop (4 / h)] with j hj hnj
  have hn₀ : 0 < (S.n j : ℝ) := by exact_mod_cast (show 0 < S.n j from S.one_le j)
  have hl := (lt_div_iff₀ hn₀).mp hj
  have hr := mul_le_mul_of_nonneg_left hnj (half_pos hh).le
  have he : h / 2 * (4 / h) = 2 := by field_simp; ring
  rw [he] at hr
  exact_mod_cast hr.trans hl.le

private theorem apertureCentral_measure_exists
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Set Ω) {k : ℕ} (C : Fin k → Set Ω)
    (hA : P A ≤ ENNReal.ofReal (1 / 4)) (hB : P B ≤ ENNReal.ofReal (1 / 4))
    (hC : ∀ i, P (C i) ≤ ENNReal.ofReal (1 / (4 * (k : ℝ))))
    {g : Ω → Prop} (hg : ∀ᵐ ω ∂P, g ω) (hk : 0 < k) :
    ∃ ω, g ω ∧ ω ∉ A ∧ ω ∉ B ∧ ∀ i, ω ∉ C i := by
  have hc : P (⋃ i, C i) ≤ ENNReal.ofReal (1 / 4) := by
    refine (measure_iUnion_fintype_le P C).trans ((Finset.sum_le_sum fun i _ => hC i).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp [show (k : ℝ) ≠ 0 from (Nat.cast_pos.mpr hk).ne']
  by_contra! h
  have hfull : univ ⊆ (A ∪ B) ∪ ((⋃ i, C i) ∪ {ω | ¬g ω}) := by
    intro ω _
    by_cases hw : g ω
    · by_cases ha : ω ∈ A
      · exact Or.inl (Or.inl ha)
      by_cases hb : ω ∈ B
      · exact Or.inl (Or.inr hb)
      exact Or.inr (Or.inl (mem_iUnion.mpr (h ω hw ha hb)))
    · exact Or.inr (Or.inr hw)
  have hm := (measure_mono hfull).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add hA hB))
      ((measure_union_le _ _).trans (add_le_add hc (le_of_eq (ae_iff.mp hg))))))
  simp only [measure_univ, add_zero, ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hm
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one] at hm
  have hm' := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hm
  norm_num at hm'

/-- The value bound on every deterministic convex limit with positive limiting strip aspect. -/
theorem aperturePenalty_H_zero_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ))
    (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j)
    (N : ℕ → ℤ) (h : ℝ) (hh : 0 < h) (hN : Tendsto (fun j => (N j : ℝ) / S.n j) atTop (𝓝 h))
    (M lam : ℝ) (_hM : 1 ≤ M) (hlam : 0 < lam) (_hlam₁ : lam ≤ 1)
    (U : ℕ → Config 1 → C(EuclideanSpace ℝ (Fin 2), ℝ)) (_hU : ∀ j, Measurable (U j))
    (hrepr : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ z : EuclideanSpace ℝ (Fin 2),
      (S.chart hQ j).penalized μ (N j) M lam ω z = (U j ω z : EReal))
    (H : ℝ → ℝ) (_hH : Continuous H) (hconv : ConvexOn ℝ univ H)
    (hlim : ∀ R ε : ℝ, 0 < R → 0 < ε →
      Tendsto (fun j => P {ω | ∃ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ≤ R ∧
        ε < |U j ω z - H (z 1 - z 0)|}) atTop (𝓝 0)) :
    H 0 ≤ 2 * M * lam := by
  by_contra! hg
  let c := S.chart hQ
  let ε := (H 0 - 2 * M * lam) / 4
  let D := H 0 - 2 * M * lam - 2 * ε
  have hε : 0 < ε := by dsimp [ε]; linarith only [hg]
  have hD : 0 < D := by dsimp [D, ε]; linarith only [hg]
  obtain ⟨b, hb⟩ := apertureCentral_support H hconv
  obtain ⟨C, _, htail⟩ := apertureCentral_long_chord_tail F hexp
    (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG S hQ
  obtain ⟨k, hk, hkh, hkD⟩ := apertureCentral_exists_count h C D hh hD
  let n (j : ℕ) := (k : ℤ) * N j
  let T := C * ((k : ℝ) * h) ^ ((17 : ℝ) / 24) + 1
  let v (j : ℕ) := vtx (n j) (round ((c j).slope * n j))
  have hn : Tendsto (fun j => (n j : ℝ) / S.n j) atTop (𝓝 ((k : ℝ) * h)) := by
    simpa only [n, Int.cast_mul, Int.cast_natCast, mul_div_assoc] using hN.const_mul (k : ℝ)
  obtain ⟨_, _, hsize⟩ := apertureRecord_sizes_of_bounds F hexp
    (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  obtain ⟨_, _, _, _, hw, _, _, _, _⟩ := hsize S hQ
  obtain ⟨L, hL, hpath⟩ := apertureRecord_path_window F hexp hatom P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG S hQ n ((k : ℝ) * h)
    (mul_pos (Nat.cast_pos.mpr hk) hh) hn 1 T (1 / 4) (by norm_num) (by norm_num)
  let B := L + 1
  have hB : 0 < B := by dsimp [B]; linarith only [hL]
  have hclose := apertureRecord_stripKernel_close F hexp hatom P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG S hQ N h hh hN B ε hB hε
  let q := ENNReal.ofReal (1 / (8 * (k : ℝ)))
  have hk₀ : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hq : 0 < q := ENNReal.ofReal_pos.mpr (by positivity)
  have hclose' := hclose.eventually (gt_mem_nhds hq)
  have hlim' := (hlim (2 * B) ε (by positivity) hε).eventually (gt_mem_nhds hq)
  have hall := (htail n _ hkh hn).and (hpath.and (hrepr.and (hclose'.and (hlim'.and
    ((hw.eventually_ge_atTop (max 1 |b|)).and
      (apertureCentral_eventually_length_ge_two S N hh hN))))))
  obtain ⟨j, htailj, hpathj, hreprj, hclosej, hlimj, hwj, hNj⟩ := hall.exists
  let A := {ω | T < (c j).freeKernel μ (n j) ω 0 (round ((c j).slope * n j))}
  let E := {ω | ∃ i l : ℤ, |((c j).coords μ (vtx 0 i)).2| ≤ 1 ∧
    |((c j).coords μ (vtx (n j) l)).2| ≤ 1 ∧
    ∃ γ : (latticeGraph 1).Walk (vtx 0 i) (vtx (n j) l),
      (c j).reduced μ ((c j).secant μ) (vtx 0 i) (vtx (n j) l) (walkCost ω γ : ℝ) ≤ T ∧
      ∃ z ∈ γ.support, InStrip 0 (n j) z ∧ L < |((c j).coords μ z).2|}
  let G := {ω | ∃ i l : ℤ, |((c j).coords μ (vtx 0 i)).2| ≤ B ∧
    |((c j).coords μ (vtx (N j) l)).2| ≤ B ∧
    (((c j).freeKernel μ (N j) ω i l + ε : ℝ) : EReal) < (c j).stripKernel μ (N j) ω i l}
  let J := {ω | ∃ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ≤ 2 * B ∧
    ε < |U j ω z - H (z 1 - z 0)|}
  let a (i : Fin k) := (i.val : ℤ) * N j
  let w (i : Fin k) := vtx (a i) (round ((c j).slope * a i))
  have hshift (i : Fin k) : MeasurePreserving (translate (w i)) P P :=
    IsIIDWeights.measurePreserving_translate hP (w i)
  have hC (i : Fin k) : P (translate (w i) ⁻¹' (G ∪ J)) ≤ ENNReal.ofReal (1 / (4 * (k : ℝ))) := by
    have hc₁ : P G ≤ q := le_of_lt hclosej
    have hc₂ : P J ≤ q := le_of_lt hlimj
    refine ((hshift i).measure_preimage_le _).trans
      ((measure_union_le _ _).trans ((add_le_add hc₁ hc₂).trans ?_))
    have hq' : q + q = ENNReal.ofReal (1 / (4 * (k : ℝ))) := by
      dsimp only [q]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      field_simp
      ring
    exact hq'.le
  have hgeo := ae_exists_isPath_walkCost_eq_passageTime (by norm_num : 1 ≤ (1 : ℕ)) F
    (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP
  have hre : ∀ᵐ ω ∂P, ∀ i : Fin k, ∀ z,
      (c j).penalized μ (N j) M lam (translate (w i) ω) z =
        (U j (translate (w i) ω) z : EReal) :=
    ae_all_iff.mpr fun i => (hshift i).quasiMeasurePreserving.ae hreprj
  have hA : P A ≤ ENNReal.ofReal (1 / 4) := by
    refine (show P A ≤ ENNReal.ofReal (Real.exp (-4)) from htailj).trans ?_
    have he : (4 : ℝ) ≤ Real.exp 4 := by linarith only [Real.add_one_le_exp (4 : ℝ)]
    have he' : Real.exp (-4) ≤ 1 / 4 := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
      exact he
    exact ENNReal.ofReal_le_ofReal he'
  have hE : P E ≤ ENNReal.ofReal (1 / 4) := hpathj
  obtain ⟨ω, ⟨hrep, hgeo⟩, hωA, hωE, hωC⟩ :=
    apertureCentral_measure_exists P A E _ hA hE hC (hre.and hgeo) hk
  have hseg (i : ℕ) (hi : i < k) (x y : Vertex 1) (hx : x.1 = (i : ℤ) * N j)
      (hy : y.1 = ((i : ℤ) + 1) * N j) (hX : |((c j).coords μ x).2| ≤ L)
      (hY : |((c j).coords μ y).2| ≤ L) :
      D + b * (((c j).coords μ y).2 - ((c j).coords μ x).2) ≤
        (c j).reduced μ ((c j).secant μ) x y (passageTime ω x y : ℝ) := by
    let i' : Fin k := ⟨i, hi⟩
    have hG' : translate (w i') ω ∉ G := fun hmem => hωC i' (Or.inl hmem)
    have hJ' : translate (w i') ω ∉ J := fun hmem => hωC i' (Or.inr hmem)
    refine apertureCentral_segment_lower (c j) μ (a i') (N j) M lam L ε b hlam.le hL
      ((le_max_left _ _).trans hwj) H hb (U j (translate (w i') ω)) ω (hrep i') ?_ ?_ x y hx ?_ hX
        hY
    · intro I K hI hK
      exact le_of_not_gt (fun hlt => hG' ⟨I, K, hI, hK, hlt⟩)
    · intro z hz
      exact le_of_not_gt (fun hlt => hJ' ⟨z, hz, hlt⟩)
    · simpa only [a, i', add_mul, one_mul] using hy
  obtain ⟨γ, _, hγ⟩ := hgeo 0 (v j)
  have hγT : (c j).reduced μ ((c j).secant μ) 0 (v j) (walkCost ω γ : ℝ) ≤ T := by
    rw [hγ]
    exact le_of_not_gt (show ¬ T < (c j).freeKernel μ (n j) ω 0 (round ((c j).slope * n j)) from
      hωA)
  have hcoord : |((c j).coords μ (v j)).2| ≤ 1 / (2 * (c j).width μ) :=
    apertureCentral_round_coord_bound _ _ _
  have hwpos := (c j).width_pos μ
  have hxcoord : ((c j).coords μ (0 : Vertex 1)).2 = 0 := by rw [apertureCentral_coords_zero]
  have hwin z (hz : z ∈ γ.support) (hzs : InStrip 0 (n j) z) :
      |((c j).coords μ z).2| ≤ L := by
    refine le_of_not_gt fun hlt => hωE ⟨0, _, ?_, ?_, γ, hγT, z, hz, hzs, hlt⟩
    · rw [show vtx 0 0 = (0 : Vertex 1) from rfl, hxcoord, abs_zero]; norm_num
    · exact hcoord.trans ((div_le_iff₀ (by positivity)).mpr
        (by linarith only [(le_max_left 1 |b|).trans hwj]))
  have hγlow := apertureCentral_walk_lower (c j) μ ω (N j) (by omega) D b L k hseg
    k 0 (by omega) γ (by simp) (by rw [Nat.zero_add]; rfl) hwin hk
  have hlast : -1 ≤ b * ((c j).coords μ (v j)).2 := by
    have hmag : |b * ((c j).coords μ (v j)).2| ≤ 1 := by
      rw [abs_mul]
      refine (mul_le_mul ((le_max_right 1 |b|).trans hwj) hcoord (abs_nonneg _) hwpos.le).trans ?_
      rw [← mul_div_assoc, mul_one]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith only [(c j).width_pos μ])
    exact (abs_le.mp hmag).1
  rw [hxcoord, sub_zero] at hγlow
  linarith only [hγlow, hγT, hlast, hkD, show T + 1 = C * ((k : ℝ) * h) ^ ((17 : ℝ) / 24) + 2 by
    dsimp [T]; ring]

end FPPLattice

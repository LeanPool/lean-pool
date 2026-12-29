/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.ApCells.Defs
import LeanPool.FPPFluctuations.Lattice.ApLarge.Cuts
import LeanPool.FPPFluctuations.Lattice.ApCells.Extend
public import LeanPool.FPPFluctuations.Lattice.ApCells.Pair
import LeanPool.FPPFluctuations.Lattice.ApCells.Size
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import LeanPool.FPPFluctuations.Lattice.SumTail
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationRestricted
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lower estimates for first-hit pieces and their reserved suffix
(aperture.tex, lines 452–477). -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators
private theorem apLower_shape_scale (c : ApertureChart) (μ : PtNorm 1) (b : ℝ)
    {r : ℝ} (hr : 0 < r) (y : ℝ) :
    c.shape μ b (r, y) = r * c.shape μ b (1, y / r) := by
  have he : pt2 (c.length * r) (c.slope * c.length * r + c.width μ * y) =
      r • pt2 (c.length * 1) (c.slope * c.length * 1 + c.width μ * (y / r)) := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · change c.length * r = r * (c.length * 1)
      ring
    · apply PiLp.ext
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change c.slope * c.length * r + c.width μ * y =
        r * (c.slope * c.length * 1 + c.width μ * (y / r))
      field_simp
  unfold ApertureChart.shape
  dsimp only
  rw [he, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hr]
  field_simp
private theorem apLower_shape_secant_ge (c : ApertureChart) (μ : PtNorm 1)
    {r : ℝ} (hr : 0 < r) (y : ℝ) :
    -r ≤ c.shape μ (c.secant μ) (r, y) ∧
      (r ≤ |y| → |y| ≤ c.shape μ (c.secant μ) (r, y)) := by
  obtain ⟨_, _, _, hsmall, hlarge, _⟩ := apertureChart_shape_bounds μ c
  rw [apLower_shape_scale c μ _ hr y]
  have hlarge' (h : r ≤ |y|) : |y| ≤ r * c.shape μ (c.secant μ) (1, y / r) := by
    have hh := hlarge (y / r) (by rwa [abs_div, abs_of_pos hr, le_div_iff₀ hr, one_mul])
    have hh' := mul_le_mul_of_nonneg_left hh hr.le
    rw [abs_div, abs_of_pos hr, mul_div_cancel₀ _ hr.ne'] at hh'
    exact hh'
  refine ⟨?_, hlarge'⟩
  by_cases h : r ≤ |y|
  · linarith only [hlarge' h, abs_nonneg y, hr]
  · have hh : |c.shape μ (c.secant μ) (1, y / r)| ≤ 1 :=
      (hsmall (y / r) (by rw [abs_div, abs_of_pos hr, div_le_one hr]; exact le_of_not_ge h)).trans
        (by rw [abs_div, abs_of_pos hr, div_le_one hr]; exact le_of_not_ge h)
    simpa only [mul_neg, mul_one] using mul_le_mul_of_nonneg_left (abs_le.mp hh).1 hr.le

private noncomputable def apLowerProfile : ℝ :=
  4 ^ ((1 : ℝ) / 3) + 4 ^ ((8 : ℝ) / 15) +
    (1 / 40 : ℝ) ^ (-(1 : ℝ) / 15) * 4 ^ ((3 : ℝ) / 5)
private theorem apLower_profile_small {h r y : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1 / 4)
    (hr₁ : h / 40 ≤ r) (hr₂ : r ≤ 4 * h) (hy : |y| ≤ 4 * h) :
    aperturePairFactor r y ≤ apLowerProfile * h ^ ((1 : ℝ) / 3) := by
  unfold apLowerProfile
  have hr : 0 < r := (by positivity : 0 < h / 40).trans_le hr₁
  have hr₃ : r ≤ 1 := by linarith only [hh₁, hr₂]
  unfold aperturePairFactor
  rw [max_eq_left (Real.rpow_le_one hr.le hr₃ (by norm_num)),
    max_eq_left (Real.rpow_le_one hr.le hr₃ (by norm_num)), mul_one, mul_one, ← add_assoc]
  have h₁ := Real.rpow_le_rpow hr.le hr₂ (by norm_num : 0 ≤ (1 : ℝ) / 3)
  have h₂ := Real.rpow_le_rpow hr.le hr₂ (by norm_num : 0 ≤ (8 : ℝ) / 15)
  have h₃ := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < h / 40) hr₁
    (by norm_num : -(1 : ℝ) / 15 ≤ 0)
  have h₄ := Real.rpow_le_rpow (abs_nonneg y) hy (by norm_num : 0 ≤ (3 : ℝ) / 5)
  have hp := Real.rpow_le_rpow_of_exponent_ge hh (by linarith only [hh₁] : h ≤ 1)
    (by norm_num : (1 : ℝ) / 3 ≤ 8 / 15)
  calc
    _ ≤ (4 * h) ^ ((1 : ℝ) / 3) + (4 * h) ^ ((8 : ℝ) / 15) +
        (h / 40) ^ (-(1 : ℝ) / 15) * (4 * h) ^ ((3 : ℝ) / 5) :=
      add_le_add (add_le_add h₁ h₂) (mul_le_mul h₃ h₄ (by positivity) (by positivity))
    _ = 4 ^ ((1 : ℝ) / 3) * h ^ ((1 : ℝ) / 3) +
        4 ^ ((8 : ℝ) / 15) * h ^ ((8 : ℝ) / 15) +
        ((1 / 40 : ℝ) ^ (-(1 : ℝ) / 15) * 4 ^ ((3 : ℝ) / 5)) * h ^ ((8 : ℝ) / 15) := by
      rw [show h / 40 = (1 / 40 : ℝ) * h by ring]
      simp only [Real.mul_rpow (by norm_num : 0 ≤ (4 : ℝ)) hh.le,
        Real.mul_rpow (by norm_num : 0 ≤ (1 / 40 : ℝ)) hh.le]
      rw [show (1 / 40 : ℝ) ^ (-(1 : ℝ) / 15) * h ^ (-(1 : ℝ) / 15) *
          (4 ^ ((3 : ℝ) / 5) * h ^ ((3 : ℝ) / 5)) =
          ((1 / 40 : ℝ) ^ (-(1 : ℝ) / 15) * 4 ^ ((3 : ℝ) / 5)) *
            (h ^ (-(1 : ℝ) / 15) * h ^ ((3 : ℝ) / 5)) by ring,
        ← Real.rpow_add hh, show -(1 : ℝ) / 15 + 3 / 5 = 8 / 15 by norm_num]
    _ ≤ _ := by
      rw [add_mul, add_mul]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (by positivity)))
        (mul_le_mul_of_nonneg_left hp (by positivity))
private theorem apLower_profile_remainder {T r y : ℝ} (hT : 1 ≤ T)
    (hr : 1 / 2 ≤ r) (hrT : r ≤ T) (hy : |y| ≤ T) :
    aperturePairFactor r y ≤ 4 * T ^ ((4 : ℝ) / 5) := by
  have hr₀ : 0 < r := by linarith only [hr]
  have hT₀ := zero_lt_one.trans_le hT
  have hmono (e : ℝ) (he : 0 ≤ e) : r ^ e ≤ T ^ e :=
    Real.rpow_le_rpow hr₀.le hrT he
  have hmax (e : ℝ) (he : 0 ≤ e) : max 1 (r ^ e) ≤ T ^ e :=
    max_le (Real.one_le_rpow hT he) (hmono e he)
  have hneg : r ^ (-(1 : ℝ) / 15) ≤ 2 := calc
    _ ≤ (1 / 2 : ℝ) ^ (-(1 : ℝ) / 15) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hr (by norm_num)
    _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    _ = _ := by rw [Real.rpow_neg_one]; norm_num
  have hpos := Real.rpow_le_rpow (abs_nonneg y) hy (by norm_num : 0 ≤ (3 : ℝ) / 5)
  unfold aperturePairFactor
  rw [add_mul]
  have hmul (a b : ℝ) (hab : a + b ≤ (4 : ℝ) / 5) :
      T ^ a * T ^ b ≤ T ^ ((4 : ℝ) / 5) := by
    rw [← Real.rpow_add hT₀]
    exact Real.rpow_le_rpow_of_exponent_le hT hab
  have h₁ := (mul_le_mul (hmono (1 / 3) (by norm_num)) (hmax (1 / 4) (by norm_num))
    (by positivity) (by positivity)).trans (hmul (1 / 3) (1 / 4) (by norm_num))
  have h₂ := (mul_le_mul (hmono (8 / 15) (by norm_num)) (hmax (7 / 40) (by norm_num))
    (by positivity) (by positivity)).trans (hmul (8 / 15) (7 / 40) (by norm_num))
  have h₃ : r ^ (-(1 : ℝ) / 15) * |y| ^ ((3 : ℝ) / 5) * max 1 (r ^ ((7 : ℝ) / 40)) ≤
      2 * T ^ ((4 : ℝ) / 5) := calc
    _ ≤ 2 * T ^ ((3 : ℝ) / 5) * T ^ ((7 : ℝ) / 40) :=
      mul_le_mul (mul_le_mul hneg hpos (by positivity) (by norm_num))
        (hmax _ (by norm_num)) (by positivity) (by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hmul _ _ (by norm_num)) (by
      norm_num)
  linarith only [h₁, h₂, h₃]

private theorem apLower_anchor_delta (c : ApertureChart) (μ : PtNorm 1) (z z' : ℝ × ℝ) :
    let d := c.coords μ (c.anchor μ z') - c.coords μ (c.anchor μ z)
    |d.1 - (z'.1 - z.1)| ≤ 1 / c.length ∧
    |d.2 - (z'.2 - z.2)| ≤ (1 + |c.slope|) / c.width μ := by
  let ε₁ (z : ℝ × ℝ) := ((c.anchor μ z).1 : ℝ) - c.length * z.1
  let ε₂ (z : ℝ × ℝ) := (vtxY (c.anchor μ z) : ℝ) -
    (c.slope * c.length * z.1 + c.width μ * z.2)
  have he₁ (z) : |ε₁ z| ≤ 1 / 2 := (abs_sub_comm _ _).trans_le (abs_sub_round _)
  have he₂ (z) : |ε₂ z| ≤ 1 / 2 := (abs_sub_comm _ _).trans_le (abs_sub_round _)
  have h₁ : |ε₁ z' - ε₁ z| ≤ 1 :=
    (abs_sub _ _).trans (by linarith only [he₁ z', he₁ z])
  have h₂ : |ε₂ z' - ε₂ z| ≤ 1 :=
    (abs_sub _ _).trans (by linarith only [he₂ z', he₂ z])
  dsimp only
  constructor
  · have he : (((c.anchor μ z').1 : ℝ) - (c.anchor μ z).1) / c.length - (z'.1 - z.1) =
        (ε₁ z' - ε₁ z) / c.length := by
      dsimp [ε₁]
      field_simp [c.length_pos.ne']
      ring
    rw [aperture_coords_sub_fst, he, abs_div, abs_of_pos c.length_pos]
    exact div_le_div_of_nonneg_right h₁ c.length_pos.le
  · have he : (((vtxY (c.anchor μ z') : ℝ) - vtxY (c.anchor μ z)) -
        c.slope * (((c.anchor μ z').1 : ℝ) - (c.anchor μ z).1)) / c.width μ -
        (z'.2 - z.2) = ((ε₂ z' - ε₂ z) - c.slope * (ε₁ z' - ε₁ z)) / c.width μ := by
      dsimp [ε₁, ε₂]
      field_simp [(c.width_pos μ).ne']
      ring
    rw [aperture_coords_sub_snd, he, abs_div, abs_of_pos (c.width_pos μ)]
    apply div_le_div_of_nonneg_right _ (c.width_pos μ).le
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add h₂ (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left h₁ (abs_nonneg c.slope))
private theorem apLower_anchor_slope (c : ApertureChart) (μ : PtNorm 1)
    (z z' : ℝ × ℝ) {a T : ℝ} (ha : 0 < a)
    (ht : |c.slope| ≤ 3 / 2) (hw : c.widthSlope μ * T ≤ a / 4) :
    let x := c.anchor μ z
    let y := c.anchor μ z'
    let d := c.coords μ y - c.coords μ x
    a / 2 ≤ d.1 → |d.2| ≤ T →
    x.1 < y.1 ∧ |((vtxY y : ℝ) - vtxY x)| ≤ 2 * ((y.1 : ℝ) - x.1) := by
  dsimp only
  intro hd hy
  let x := c.anchor μ z
  let y := c.anchor μ z'
  let d := c.coords μ y - c.coords μ x
  change a / 2 ≤ d.1 at hd
  change |d.2| ≤ T at hy
  have hdpos : 0 < d.1 := (by positivity : 0 < a / 2).trans_le hd
  have ht' : (y.1 : ℝ) - x.1 = c.length * d.1 := by
    change _ = c.length * (c.coords μ y - c.coords μ x).1
    rw [aperture_coords_sub_fst, mul_div_cancel₀ _ c.length_pos.ne']
  have hw' : (vtxY y : ℝ) - vtxY x = c.slope * ((y.1 : ℝ) - x.1) +
      c.width μ * d.2 := by
    change _ = c.slope * ((y.1 : ℝ) - x.1) + c.width μ * (c.coords μ y - c.coords μ x).2
    rw [aperture_coords_sub_snd, mul_div_cancel₀ _ (c.width_pos μ).ne']
    ring
  have hpos : 0 < (y.1 : ℝ) - x.1 := ht' ▸ mul_pos c.length_pos hdpos
  refine ⟨by exact_mod_cast sub_pos.mp hpos, ?_⟩
  rw [hw']
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hpos, abs_of_pos (c.width_pos μ)]
  have hw₀ : 0 ≤ c.widthSlope μ := by
    have hh := c.width_pos μ
    unfold ApertureChart.width at hh
    exact (pos_of_mul_pos_right hh c.length_pos.le).le
  have hwt : c.width μ * |d.2| ≤ ((y.1 : ℝ) - x.1) / 2 := by
    rw [ht', ApertureChart.width, mul_assoc]
    have hb := (mul_le_mul_of_nonneg_left hy hw₀).trans (hw.trans (by linarith only [hd] : a / 4 ≤
      d.1 / 2))
    linarith only [mul_le_mul_of_nonneg_left hb c.length_pos.le]
  linarith only [hwt, mul_le_mul_of_nonneg_right ht hpos.le]
private theorem apLower_cell_delta (c : ApertureChart) (μ : PtNorm 1)
    {z z' : ℝ × ℝ} {x y : Vertex 1} {s : ℝ}
    (hx : x ∈ c.cell μ z s) (hy : y ∈ c.cell μ z' s) :
    let d := c.coords μ y - c.coords μ x
    |d.1 - (z'.1 - z.1)| ≤ s ∧ |d.2 - (z'.2 - z.2)| ≤ s := by
  dsimp only
  constructor
  · rw [show (c.coords μ y - c.coords μ x).1 - (z'.1 - z.1) =
        ((c.coords μ y).1 - z'.1) - ((c.coords μ x).1 - z.1) by simp only [Prod.fst_sub]; ring]
    exact (abs_sub _ _).trans (by linarith only [hx.1, hy.1])
  · rw [show (c.coords μ y - c.coords μ x).2 - (z'.2 - z.2) =
        ((c.coords μ y).2 - z'.2) - ((c.coords μ x).2 - z.2) by simp only [Prod.snd_sub]; ring]
    exact (abs_sub _ _).trans (by linarith only [hx.2, hy.2])
private theorem apLower_reduced_eq (c : ApertureChart) (μ : PtNorm 1) (b : ℝ)
    (x y : Vertex 1) (cost : ℝ) :
    let d := c.coords μ y - c.coords μ x
    c.reduced μ b x y cost = cost / c.Q -
      (c.length * slopeCost μ c.slope / c.Q * d.1 + b * c.width μ / c.Q * d.2) := by
  dsimp only
  rw [aperture_coords_sub_fst, aperture_coords_sub_snd]
  unfold ApertureChart.reduced ApertureChart.linear
  field_simp [c.Q_pos.ne', c.length_pos.ne', (c.width_pos μ).ne']
private theorem apLower_negative_time {α β h r d y cost bound : ℝ}
    (hh : 0 < h) (hd : d ≤ -h / 40) (hy : |y| ≤ r * h)
    (hr : 0 ≤ r) (hα : 40 * ((|β| + 1) * r) ≤ α)
    (hcost : 0 ≤ cost) (hbound : bound ≤ r * h) :
    bound ≤ cost - (α * d + β * y) := by
  have hα₀ : 0 ≤ α := (by positivity : 0 ≤ 40 * ((|β| + 1) * r)).trans hα
  have h₁ := mul_le_mul_of_nonneg_left hd hα₀
  have h₂ := mul_le_mul_of_nonneg_right hα (by positivity : 0 ≤ h / 40)
  have h₃ : β * y ≤ |β| * (r * h) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg β))
  linarith only [hcost, hbound, h₁, h₂, h₃]


/-- Exponential decay rate used in the aperture lower-tail bound. -/
@[expose] noncomputable def apertureLowerRate (k : ℕ) (u : ℝ) : ℝ :=
  min (((k : ℝ) ^ ((1 : ℝ) / 3) * u) ^ ((10 : ℝ) / 7)) ((k : ℝ) ^ ((1 : ℝ) / 3) * u)
private theorem apLower_rate_mono (k : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    apertureLowerRate k u ≤ apertureLowerRate k v := by
  have h := mul_le_mul_of_nonneg_left huv
    (Real.rpow_nonneg (Nat.cast_nonneg k) ((1 : ℝ) / 3))
  exact min_le_min (Real.rpow_le_rpow (by positivity) h (by norm_num)) h
private theorem apLower_tail_rate (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    apertureCellTail (apertureLowerRate k u) ≤ (k : ℝ) ^ ((1 : ℝ) / 3) * u := by
  let w := (k : ℝ) ^ ((1 : ℝ) / 3) * u
  have hw : 0 ≤ w := by dsimp [w]; positivity
  change max (min (w ^ ((10 : ℝ) / 7)) w ^ ((7 : ℝ) / 10)) (min (w ^ ((10 : ℝ) / 7)) w) ≤ w
  apply max_le _ (min_le_right _ _)
  refine (Real.rpow_le_rpow (le_min (by positivity) hw) (min_le_left _ _)
    (by norm_num : 0 ≤ (7 : ℝ) / 10)).trans_eq ?_
  rw [← Real.rpow_mul hw, show (10 : ℝ) / 7 * (7 / 10) = 1 by norm_num, Real.rpow_one]

private noncomputable def apLowerLoss (U ε : ℝ) (ω : Config 1)
    (w : Finset (Edge 1) × ℝ) : ℝ :=
  max 0 ((w.2 - ∑ e ∈ w.1, (ω e : ℝ)) / U - ε)

private def apLowerCertificate {m : ℕ} (X Y : Fin m → Set (Vertex 1))
    (B : Fin m → Vertex 1 → Vertex 1 → ℝ) (w : Fin m → Finset (Edge 1) × ℝ) : Prop :=
  Pairwise (fun i j => Disjoint (w i).1 (w j).1) ∧
    ∀ i, w i ∈ apertureCheapWitness (X i) (Y i) (B i)
private theorem apLower_sum_certificate {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F) {m : ℕ}
    (X Y : Fin m → Set (Vertex 1)) (B : Fin m → Vertex 1 → Vertex 1 → ℝ)
    (U ε D : ℝ) (hU : 0 < U) (G : ℝ → ℝ) (hG₀ : ∀ u, 0 ≤ G u)
    (hG : ∀ i u, 0 < u →
      P {ω | ∃ x ∈ X i, ∃ y ∈ Y i,
        (passageTime ω x y : ℝ) < B i x y - U * (u + ε)} ≤ ENNReal.ofReal (G u)) :
    ∃ Z : Fin m → Config 1 → ℝ, (∀ i ω, 0 ≤ Z i ω) ∧
      {ω | ∃ w, apLowerCertificate X Y B w ∧ D ≤ ∑ i, apLowerLoss U ε ω (w i)} ⊆
        {ω | D ≤ ∑ i, Z i ω} ∧
      ∀ u : Fin m → ℝ,
        P {ω | ∀ i, 0 < u i → u i < Z i ω} ≤
          ENNReal.ofReal (∏ i, if 0 < u i then G (u i) else 1) := by
  classical
  let A (ω : Config 1) := ∃ w, apLowerCertificate X Y B w ∧ D ≤ ∑ i, apLowerLoss U ε ω (w i)
  let Z (i : Fin m) (ω : Config 1) := if h : A ω then apLowerLoss U ε ω (h.choose i) else 0
  refine ⟨Z, fun i ω => ?_, ?_, fun u => ?_⟩
  · unfold Z
    split
    · exact le_max_left _ _
    · exact le_rfl
  · intro ω hω
    change A ω at hω
    change D ≤ ∑ i, Z i ω
    simpa only [Z, dite_eq_left hω] using hω.choose_spec.2
  · by_cases hu : ∃ i, 0 < u i
    · let B' (i : Fin m) (x y : Vertex 1) := B i x y - U * (u i + ε)
      refine (measure_mono (t := {ω | ∃ w : Fin m → Finset (Edge 1) × ℝ,
        Pairwise (fun i j => Disjoint (w i).1 (w j).1) ∧ ∀ i, 0 < u i →
          w i ∈ apertureCheapWitness (X i) (Y i) (B' i) ∧
          ∑ e ∈ (w i).1, (ω e : ℝ) < (w i).2}) ?_).trans ?_
      · intro ω hω
        have hω' : A ω := by
          obtain ⟨i, hi⟩ := hu
          by_contra hn
          simpa only [Z, dite_eq_right hn, not_lt.mpr hi.le] using hω i hi
        let w := hω'.choose
        use fun i => ((w i).1, (w i).2 - U * (u i + ε))
        refine ⟨hω'.choose_spec.1.1, fun i hi => ⟨?_, ?_⟩⟩
        · obtain ⟨x, hx, y, hy, p, hp, he, hb⟩ := hω'.choose_spec.1.2 i
          exact ⟨x, hx, y, hy, p, hp, he, congrArg (· - U * (u i + ε)) hb⟩
        · have hz := hω i hi
          simp only [Z, dite_eq_left hω', apLowerLoss, lt_max_iff, not_lt.mpr hi.le, false_or] at hz
          have hp := (lt_div_iff₀ hU).mp (lt_sub_iff_add_lt.mp hz)
          change ∑ e ∈ (w i).1, (ω e : ℝ) < (w i).2 - U * (u i + ε)
          change (u i + ε) * U < (w i).2 - ∑ e ∈ (w i).1, (ω e : ℝ) at hp
          linarith only [hp]
      · refine (measure_aperture_disjoint_pieces_le hP (fun i => 0 < u i) X Y B').trans ?_
        rw [ENNReal.ofReal_prod_of_nonneg]
        · apply Finset.prod_le_prod
          intro i _
          by_cases hi : 0 < u i
          · simpa only [hi, ite_true] using hG i (u i) hi
          · simp only [hi, ite_false, ENNReal.ofReal_one, le_refl]
        · intro i _
          split
          · exact hG₀ _
          · exact zero_le_one
    · have hnone (i) : ¬ 0 < u i := fun hi => hu ⟨i, hi⟩
      simp only [hnone, false_implies, implies_true, Set.ofPred_true, ite_false,
        Finset.prod_const_one,
        ENNReal.ofReal_one, measure_univ, le_refl]


private noncomputable def apLowerStepBound (full : Bool) (C s h r : ℝ) : ℝ :=
  if full then h / 10 - 14 * r else -C * s
private theorem apLower_step_shape (c : ApertureChart) (μ : PtNorm 1)
    (b C s h r y : ℝ) (full : Bool) (d : ℝ × ℝ)
    (hh : 0 < h) (hs' : s ≤ h / 100) (hCs : C * s ≤ h / 20)
    (hr : -h / 20 ≤ r)
    (he : |d.1 - (r + 2 * (h / 20))| ≤ h / 40) (hey : |d.2 - y| ≤ h / 40)
    (hmax : d.1 ≤ 4 * h)
    (hmode : if full then b = c.secant μ else ∀ z, 0 ≤ c.shape μ b z)
    (hfull : full = true → h ≤ |r| + s ∨ h ≤ |y| + s) :
    apLowerStepBound full C s h r ≤ c.shape μ b d - C * s := by
  have hd : 0 < d.1 := by linarith only [hh, hr, (abs_le.mp he).1]
  cases full with
  | false =>
    simp only [Bool.false_eq_true, ite_false, apLowerStepBound] at hmode ⊢
    linarith only [hmode d]
  | true =>
    simp only [ite_true, apLowerStepBound] at hmode ⊢
    subst b
    have H := apLower_shape_secant_ge c μ hd d.2
    rw [Prod.mk.eta] at H
    by_cases hlarge : h / 3 ≤ r
    · linarith only [hlarge, H.1, hCs, hmax, hh]
    · have hsmall : r ≤ h / 3 := le_of_not_ge hlarge
      have hrabs : |r| ≤ h / 3 := abs_le.mpr ⟨by linarith only [hr, hh], hsmall⟩
      have hy : h ≤ |y| + s := (hfull rfl).resolve_left (by linarith only [hrabs, hs', hh])
      have hY : |y| ≤ |d.2| + h / 40 := by
        have hle := abs_add_le (y - d.2) d.2
        rw [sub_add_cancel, abs_sub_comm y d.2] at hle
        linarith only [hle, hey]
      have hlarge' : d.1 ≤ |d.2| := by
        linarith only [hy, hY, hs', hsmall, (abs_le.mp he).2, hh]
      linarith only [H.2 hlarge', hCs, hr, hy, hY, hs', hh]
private theorem apLower_step_negative (c : ApertureChart) (μ : PtNorm 1)
    (b C s h : ℝ) (full : Bool) (z z' : ℝ × ℝ)
    (hh : 0 < h) (hs : 0 ≤ s) (hs' : s ≤ h / 100) (hC : 0 ≤ C)
    (hr : z'.1 - z.1 < -h / 20) (hr' : |z'.1 - z.1| ≤ 3 * h) (hy : |z'.2 - z.2| ≤ 3 * h)
    (hα : 2000 * (|b * c.width μ / c.Q| + 1) ≤ c.length * slopeCost μ c.slope / c.Q)
    {x y : Vertex 1} (hx : x ∈ c.cell μ z s) (hY : y ∈ c.cell μ z' s)
    (cost : ℝ) (hcost : 0 ≤ cost) :
    apLowerStepBound full C s h (z'.1 - z.1) ≤ c.reduced μ b x y cost := by
  rw [apLower_reduced_eq]
  let d := c.coords μ y - c.coords μ x
  have hδ := apLower_cell_delta c μ hx hY
  apply apLower_negative_time hh (r := 50) (cost := cost / c.Q)
  · linarith only [(abs_le.mp hδ.1).2, hr, hs', hh]
  · have hbound : |d.2| ≤ |z'.2 - z.2| + s := by
      have hle := abs_add_le (d.2 - (z'.2 - z.2)) (z'.2 - z.2)
      rw [sub_add_cancel] at hle
      linarith only [hle, hδ.2]
    linarith only [hbound, hy, hs', hh]
  · norm_num
  · convert hα using 1
    ring
  · exact div_nonneg hcost c.Q_pos.le
  · cases full
    · simp only [apLowerStepBound, Bool.false_eq_true, ite_false]
      linarith only [mul_nonneg hC hs, hh]
    · simp only [apLowerStepBound, ite_true]
      linarith only [(abs_le.mp hr').1, hh]

private noncomputable def apLowerRemainderBound (K T r : ℝ) : ℝ :=
  if r < -1 then 1 + 14 * (1 - r) else -(r + 3) - K * T ^ ((4 : ℝ) / 5)
private theorem apLower_remainder_negative (c : ApertureChart) (μ : PtNorm 1)
    (K T s : ℝ) (z z' : ℝ × ℝ) (hT : 3 ≤ T) (hs : s ≤ 1 / 2)
    (hr : z'.1 - z.1 < -1) (hr' : |z'.1 - z.1| ≤ T - 3) (hy : |z'.2 - z.2| ≤ T - 3)
    (hα : 640 * T * (|c.secant μ * c.width μ / c.Q| + 1) ≤
      c.length * slopeCost μ c.slope / c.Q)
    {x y : Vertex 1} (hx : x ∈ c.cell μ z s) (hY : y ∈ c.cell μ z' s)
    (cost : ℝ) (hcost : 0 ≤ cost) :
    apLowerRemainderBound K T (z'.1 - z.1) ≤ c.reduced μ (c.secant μ) x y cost := by
  rw [apLower_reduced_eq, apLowerRemainderBound, ite_eq_left hr]
  let d := c.coords μ y - c.coords μ x
  have hδ := apLower_cell_delta c μ hx hY
  apply apLower_negative_time (h := 1) (by norm_num) (r := 16 * T) (cost := cost / c.Q)
  · linarith only [(abs_le.mp hδ.1).2, hr, hs]
  · have hle := abs_add_le (d.2 - (z'.2 - z.2)) (z'.2 - z.2)
    rw [sub_add_cancel] at hle
    linarith only [hle, hδ.2, hy, hs, hT]
  · linarith only [hT]
  · convert hα using 1
    ring
  · exact div_nonneg hcost c.Q_pos.le
  · linarith only [(abs_le.mp hr').1, hT]


private def apLowerCheap (c : ApertureChart) (μ : PtNorm 1) (b s : ℝ)
    (z z' : ℝ × ℝ) (L : ℝ) : Set (Config 1) :=
  {ω | ∃ x ∈ c.cell μ z s, ∃ y ∈ c.cell μ z' s,
    c.reduced μ b x y (passageTime ω x y : ℝ) < L}
private theorem apLower_cheap_eq (c : ApertureChart) (μ : PtNorm 1) (b s L : ℝ)
    (z z' : ℝ × ℝ) :
    apLowerCheap c μ b s z z' L = {ω | ∃ x ∈ c.cell μ z s, ∃ y ∈ c.cell μ z' s,
      (passageTime ω x y : ℝ) < c.linear μ b x y + c.Q * L} := by
  ext ω
  simp only [apLowerCheap, mem_ofPred_eq, ApertureChart.reduced, div_lt_iff₀ c.Q_pos,
    sub_lt_iff_lt_add, mul_comm L c.Q, add_comm (c.Q * L)]
private theorem apLower_step_tail (c : ApertureChart) (μ : PtNorm 1) (P : Measure (Config 1))
    (b C s h : ℝ) (full : Bool) (z z' : ℝ × ℝ)
    (hh : 0 < h) (hh₁ : h ≤ 1 / 4) (hs : 0 ≤ s) (hs' : s ≤ h / 100)
    (hC : 0 ≤ C) (hCs : C * s ≤ h / 20) (ht : |c.slope| ≤ 3 / 2)
    (hw : c.widthSlope μ * (4 * h) ≤ (h / 20) / 4)
    (hα : 2000 * (|b * c.width μ / c.Q| + 1) ≤ c.length * slopeCost μ c.slope / c.Q)
    (hε₁ : 1 / c.length ≤ h / 40) (hε₂ : (1 + |c.slope|) / c.width μ ≤ h / 40)
    (hr : |z'.1 - z.1| ≤ 3 * h) (hy : |z'.2 - z.2| ≤ 3 * h)
    (hmode : if full then b = c.secant μ else ∀ z, 0 ≤ c.shape μ b z)
    (hfull : full = true → h ≤ |z'.1 - z.1| + s ∨ h ≤ |z'.2 - z.2| + s)
    (v : ℝ) (hv : 0 ≤ v) (prob : ℝ≥0∞)
    (hExt : let x := c.anchor μ (z.1 - h / 20, z.2)
            let y := c.anchor μ (z'.1 + h / 20, z'.2)
            let d := c.coords μ y - c.coords μ x
            x.1 < y.1 → |((vtxY y : ℝ) - vtxY x)| ≤ 2 * ((y.1 : ℝ) - x.1) →
            P (apLowerCheap c μ b s z z'
              (c.shape μ b d - C * (s + v * ((h / 20) ^ ((1 : ℝ) / 3) +
                aperturePairFactor d.1 d.2)))) ≤ prob) :
    P (apLowerCheap c μ b s z z' (apLowerStepBound full C s h (z'.1 - z.1) -
      C * (1 + apLowerProfile) * h ^ ((1 : ℝ) / 3) * v)) ≤ prob := by
  by_cases hback : z'.1 - z.1 < -h / 20
  · have he : apLowerCheap c μ b s z z' (apLowerStepBound full C s h (z'.1 - z.1) -
        C * (1 + apLowerProfile) * h ^ ((1 : ℝ) / 3) * v) = (∅ : Set (Config 1)) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ω ⟨x, hx, y, hy', hc⟩
      have hh' := apLower_step_negative c μ b C s h full z z' hh hs hs' hC hback hr hy
        hα hx hy' (passageTime ω x y : ℝ) (by positivity)
      have hnon : 0 ≤ C * (1 + apLowerProfile) * h ^ ((1 : ℝ) / 3) * v := by
        unfold apLowerProfile
        positivity
      exact (not_lt_of_ge hh') (hc.trans_le (sub_le_self _ hnon))
    rw [he, measure_empty]
    exact zero_le
  · let z₀ : ℝ × ℝ := (z.1 - h / 20, z.2)
    let z₁ : ℝ × ℝ := (z'.1 + h / 20, z'.2)
    let d := c.coords μ (c.anchor μ z₁) - c.coords μ (c.anchor μ z₀)
    have hδ := apLower_anchor_delta c μ z₀ z₁
    have h₁ : |d.1 - (z'.1 - z.1 + 2 * (h / 20))| ≤ h / 40 := by
      rw [show z'.1 - z.1 + 2 * (h / 20) = z₁.1 - z₀.1 by dsimp [z₁, z₀]; ring]
      exact hδ.1.trans hε₁
    have h₂ : |d.2 - (z'.2 - z.2)| ≤ h / 40 := hδ.2.trans hε₂
    have hlow : h / 40 ≤ d.1 := by linarith only [(abs_le.mp h₁).1, le_of_not_gt hback]
    have hhigh : d.1 ≤ 4 * h := by linarith only [(abs_le.mp h₁).2, (abs_le.mp hr).2, hh]
    have htrans : |d.2| ≤ 4 * h := by
      apply abs_le.mpr
      constructor <;> linarith only [(abs_le.mp h₂).1, (abs_le.mp h₂).2,
        (abs_le.mp hy).1, (abs_le.mp hy).2, hh]
    have hslope := apLower_anchor_slope c μ z₀ z₁ (by positivity : 0 < h / 20)
      ht hw (by linarith only [hlow]) htrans
    have hdet := apLower_step_shape c μ b C s h (z'.1 - z.1) (z'.2 - z.2) full d
      hh hs' hCs (le_of_not_gt hback) h₁ h₂ hhigh hmode hfull
    have hfac := apLower_profile_small hh hh₁ hlow hhigh htrans
    have ha := Real.rpow_le_rpow (by positivity : 0 ≤ h / 20)
      (by linarith only [hh] : h / 20 ≤ h) (by norm_num : 0 ≤ (1 : ℝ) / 3)
    have hfac' : C * v * ((h / 20) ^ ((1 : ℝ) / 3) + aperturePairFactor d.1 d.2) ≤
        C * (1 + apLowerProfile) * h ^ ((1 : ℝ) / 3) * v := calc
      _ ≤ C * v * (h ^ ((1 : ℝ) / 3) + apLowerProfile * h ^ ((1 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left (add_le_add ha hfac) (mul_nonneg hC hv)
      _ = _ := by ring
    refine (measure_mono ?_).trans (hExt hslope.1 hslope.2)
    rintro ω ⟨x, hx, y, hy', hc⟩
    exact ⟨x, hx, y, hy', hc.trans_le (by linarith only [hdet, hfac'])⟩
private theorem apLower_remainder_tail (c : ApertureChart) (μ : PtNorm 1) (P : Measure (Config 1))
    (C s T : ℝ) (z z' : ℝ × ℝ) (hT : 3 ≤ T) (hs : s ≤ 1 / 2)
    (hC : 0 ≤ C) (ht : |c.slope| ≤ 3 / 2) (hw : c.widthSlope μ * T ≤ 1 / 4)
    (hα : 640 * T * (|c.secant μ * c.width μ / c.Q| + 1) ≤
      c.length * slopeCost μ c.slope / c.Q)
    (hε₁ : 1 / c.length ≤ 1 / 2) (hε₂ : (1 + |c.slope|) / c.width μ ≤ 1 / 2)
    (hr : |z'.1 - z.1| ≤ T - 3) (hy : |z'.2 - z.2| ≤ T - 3) (prob : ℝ≥0∞)
    (hExt : let b := c.secant μ
            let x := c.anchor μ (z.1 - 1, z.2)
            let y := c.anchor μ (z'.1 + 1, z'.2)
            let d := c.coords μ y - c.coords μ x
            x.1 < y.1 → |((vtxY y : ℝ) - vtxY x)| ≤ 2 * ((y.1 : ℝ) - x.1) →
            P (apLowerCheap c μ b s z z'
              (c.shape μ b d - C * (s + 4 * (1 + aperturePairFactor d.1 d.2)))) ≤ prob) :
    P (apLowerCheap c μ (c.secant μ) s z z' (apLowerRemainderBound (21 * C) T (z'.1 - z.1))) ≤
      prob := by
  by_cases hback : z'.1 - z.1 < -1
  · have he : apLowerCheap c μ (c.secant μ) s z z'
        (apLowerRemainderBound (21 * C) T (z'.1 - z.1)) = (∅ : Set (Config 1)) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ω ⟨x, hx, y, hy', hc⟩
      exact (not_lt_of_ge (apLower_remainder_negative c μ _ T s z z' hT hs hback hr hy
        hα hx hy' (passageTime ω x y : ℝ) (by positivity))) hc
    rw [he, measure_empty]
    exact zero_le
  · let z₀ : ℝ × ℝ := (z.1 - 1, z.2)
    let z₁ : ℝ × ℝ := (z'.1 + 1, z'.2)
    let d := c.coords μ (c.anchor μ z₁) - c.coords μ (c.anchor μ z₀)
    have hδ := apLower_anchor_delta c μ z₀ z₁
    have h₁ : |d.1 - (z'.1 - z.1 + 2)| ≤ 1 / 2 := by
      rw [show z'.1 - z.1 + 2 = z₁.1 - z₀.1 by dsimp [z₁, z₀]; ring]
      exact hδ.1.trans hε₁
    have h₂ : |d.2 - (z'.2 - z.2)| ≤ 1 / 2 := hδ.2.trans hε₂
    have hlow : 1 / 2 ≤ d.1 := by linarith only [(abs_le.mp h₁).1, le_of_not_gt hback]
    have hhigh : d.1 ≤ T := by linarith only [(abs_le.mp h₁).2, (abs_le.mp hr).2]
    have htrans : |d.2| ≤ T := by
      apply abs_le.mpr
      constructor <;> linarith only [(abs_le.mp h₂).1, (abs_le.mp h₂).2,
        (abs_le.mp hy).1, (abs_le.mp hy).2]
    have hslope := apLower_anchor_slope c μ z₀ z₁ one_pos ht hw hlow htrans
    have hdet := (apLower_shape_secant_ge c μ (by linarith only [hlow] : 0 < d.1) d.2).1
    rw [Prod.mk.eta] at hdet
    have hfac := apLower_profile_remainder (by linarith only [hT]) hlow hhigh htrans
    have hpow : 1 ≤ T ^ ((4 : ℝ) / 5) :=
      Real.one_le_rpow (by linarith only [hT]) (by norm_num)
    have herr : C * (s + 4 * (1 + aperturePairFactor d.1 d.2)) ≤
        21 * C * T ^ ((4 : ℝ) / 5) := calc
      _ ≤ C * (21 * T ^ ((4 : ℝ) / 5)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hfac, hpow, hs]) hC
      _ = _ := by ring
    refine (measure_mono ?_).trans (hExt hslope.1 hslope.2)
    rintro ω ⟨x, hx, y, hy', hc⟩
    refine ⟨x, hx, y, hy', hc.trans_le ?_⟩
    rw [apLowerRemainderBound, ite_eq_right hback]
    linarith only [hdet, herr, (abs_le.mp h₁).2]

private theorem apLower_telescope {m : ℕ} (f : Fin (m + 1) → ℝ) :
    (∑ i : Fin m, (f i.succ - f i.castSucc)) = f (Fin.last m) - f 0 := by
  induction m with
  | zero => simp [show Fin.last 0 = 0 by rfl]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have he := ih (fun i => f i.succ)
    simp only [Fin.succ_last] at he
    rw [show (∑ i : Fin m, (f i.succ.succ - f i.succ.castSucc)) =
      ∑ i : Fin m, (f i.succ.succ - f i.castSucc.succ) by
        apply Finset.sum_congr rfl
        intro i _
        rw [Fin.castSucc_succ], he]
    simp only [Fin.castSucc_zero]
    ring_nf
private theorem apLower_sum_reduced (c : ApertureChart) (μ : PtNorm 1) (b : ℝ)
    {x y : Vertex 1} (p : (latticeGraph 1).Walk x y) (ω : Config 1)
    {m : ℕ} (cut : Fin (m + 1) → ℕ) (hcut : StrictMono cut) (hzero : cut 0 = 0) :
    (∑ i : Fin m, c.reduced μ b (p.getVert (cut i.castSucc)) (p.getVert (cut i.succ))
      (walkCost ω (apertureWalkPiece p (cut i.castSucc) (cut i.succ) (hcut
        Fin.castSucc_lt_succ).le) : ℝ)) +
        c.reduced μ b (p.getVert (cut (Fin.last m))) y (walkCost ω (p.drop (cut (Fin.last m))) : ℝ)
          =
      c.reduced μ b x y (walkCost ω p : ℝ) := by
  let f (i : ℕ) := c.reduced μ b (p.getVert i) y (walkCost ω (p.drop i) : ℝ)
  have he (i : Fin m) :
      c.reduced μ b (p.getVert (cut i.castSucc)) (p.getVert (cut i.succ))
        (walkCost ω (apertureWalkPiece p (cut i.castSucc) (cut i.succ) (hcut
          Fin.castSucc_lt_succ).le) : ℝ) =
        f (cut i.castSucc) - f (cut i.succ) := by
    have hc := apertureWalkPiece_cost_add p ω (hcut (Fin.castSucc_lt_succ (i := i))).le
    dsimp [f]
    unfold ApertureChart.reduced ApertureChart.linear
    rw [← sub_div]
    congr 1
    linarith only [hc]
  simp_rw [he]
  have hs : (∑ i : Fin m, (f (cut i.castSucc) - f (cut i.succ))) =
      f (cut 0) - f (cut (Fin.last m)) := by
    have hh := apLower_telescope (fun i => -f (cut i))
    simpa only [neg_sub_neg] using hh
  rw [hs, sub_add_cancel]
  rw [hzero]
  simp [f, CurvatureVariance.Infra.Geodesics.walkCost_copy]

private noncomputable def apLowerCenter (s : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (s * round (z.1 / s), s * round (z.2 / s))
private theorem apLower_center_mem (c : ApertureChart) (μ : PtNorm 1) {s : ℝ}
    (hs : 0 < s) (x : Vertex 1) : x ∈ c.cell μ (apLowerCenter s (c.coords μ x)) s := by
  have he (x : ℝ) : |x - s * (round (x / s) : ℝ)| ≤ s / 2 := by
    rw [show x - s * (round (x / s) : ℝ) = s * (x / s - (round (x / s) : ℝ)) by
      field_simp, abs_mul, abs_of_pos hs]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (abs_sub_round (x / s)) hs.le
  exact ⟨he _, he _⟩

private noncomputable def apLowerGrid (s : ℝ) (N : ℤ) : Finset (ℝ × ℝ) :=
  ((Finset.Icc (-N) N) ×ˢ (Finset.Icc (-N) N)).image
    (fun z : ℤ × ℤ => (s * z.1, s * z.2))
private theorem apLower_center_grid {s L : ℝ} (hs : 0 < s) {z : ℝ × ℝ}
    (h₁ : |z.1| ≤ L) (h₂ : |z.2| ≤ L) :
    apLowerCenter s z ∈ apLowerGrid s ⌈L / s + 1⌉ := by
  classical
  have hb (v : ℝ) (hv : |v| ≤ L) : |round (v / s)| ≤ ⌈L / s + 1⌉ := by
    have hv' : |v / s| ≤ L / s := by rw [abs_div, abs_of_pos hs]; gcongr
    have hr := abs_sub_round (v / s)
    have h := abs_add_le ((round (v / s) : ℝ) - v / s) (v / s)
    rw [sub_add_cancel, abs_sub_comm] at h
    exact_mod_cast (show |(round (v / s) : ℝ)| ≤ (⌈L / s + 1⌉ : ℝ) from
      (by linarith only [h, hr, hv'] : |(round (v / s) : ℝ)| ≤ L / s + 1).trans (Int.le_ceil _))
  apply Finset.mem_image.mpr
  use (round (z.1 / s), round (z.2 / s))
  simp only [Finset.mem_product, Finset.mem_Icc, ← abs_le]
  exact ⟨⟨hb _ h₁, hb _ h₂⟩, rfl⟩
private theorem apLower_range_bound {m : ℕ} (f : Fin (m + 1) → ℝ)
    (hzero : f 0 = 0) {h : ℝ}
    (hd : ∀ i : Fin m, |f i.succ - f i.castSucc| ≤ h) :
    ∀ i : Fin (m + 1), |f i| ≤ (i.val : ℝ) * h := by
  intro i
  induction i using Fin.induction with
  | zero => simp [hzero]
  | succ i ih =>
    have he := abs_add_le (f i.succ - f i.castSucc) (f i.castSucc)
    rw [sub_add_cancel] at he
    simp only [Fin.val_castSucc] at ih
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith only [he, ih, hd i]


private def apLowerGoodList {m : ℕ} (h s : ℝ) (cap : ℕ) (full : Bool)
    (z : Fin (m + 1) → ℝ × ℝ) : Prop :=
  z 0 = (0, 0) ∧ (full = true → m = cap) ∧
  ∀ i : Fin m, let r := (z i.succ).1 - (z i.castSucc).1
    let y := (z i.succ).2 - (z i.castSucc).2
    |r| ≤ 3 * h ∧ |y| ≤ 3 * h ∧ (full = true → h ≤ |r| + s ∨ h ≤ |y| + s)
private theorem apLower_good_list_end {m : ℕ} (h s : ℝ) {cap M k : ℕ}
    (hk : 0 < (k : ℝ)) (hh : h = 1 / k) (hm : m ≤ M * k)
    {full : Bool} {z : Fin (m + 1) → ℝ × ℝ} (hz : apLowerGoodList h s cap full z) :
    |1 - (z (Fin.last m)).1| ≤ 3 * (M : ℝ) + 1 ∧ |(z (Fin.last m)).2| ≤ 3 * (M : ℝ) := by
  have hm' : (m : ℝ) ≤ (M : ℝ) * k := by exact_mod_cast hm
  have hL : (m : ℝ) * (3 * h) ≤ 3 * (M : ℝ) := by
    rw [hh]
    have hb := mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ 3 * (1 / (k : ℝ)))
    rwa [show (M : ℝ) * (k : ℝ) * (3 * (1 / (k : ℝ))) = 3 * M by field_simp] at hb
  have h₁ := apLower_range_bound (fun i => (z i).1) (congrArg Prod.fst hz.1) (fun i => (hz.2.2 i).1)
    (Fin.last m)
  have h₂ := apLower_range_bound (fun i => (z i).2) (congrArg Prod.snd hz.1) (fun i =>
    (hz.2.2 i).2.1)
    (Fin.last m)
  simp only [Fin.val_last] at h₁ h₂
  exact ⟨(abs_sub _ _).trans (by rw [abs_one]; linarith only [hL, h₁]), h₂.trans hL⟩
private theorem apLower_list_loss {m cap : ℕ} (c : ApertureChart) (μ : PtNorm 1)
    {x y : Vertex 1} (p : (latticeGraph 1).Walk x y) (hp : p.IsPath) (ω : Config 1)
    (cut : Fin (m + 1) → ℕ) (hcut : StrictMono cut) (hzero : cut 0 = 0)
    (z : Fin (m + 1) → ℝ × ℝ) (b C s h A ε D d : ℝ) (full : Bool)
    (hA : 0 < A) (hε : 0 ≤ ε) (hm : m ≤ cap)
    (hz : ∀ i, p.getVert (cut i) ∈ c.cell μ (z i) s)
    (hc : c.reduced μ b x y (walkCost ω p : ℝ) < -d)
    (hdet : A * (D + (cap : ℝ) * ε) - d ≤
      (∑ i : Fin m, apLowerStepBound full C s h ((z i.succ).1 - (z i.castSucc).1)) +
        c.reduced μ b (p.getVert (cut (Fin.last m))) y
          (walkCost ω (p.drop (cut (Fin.last m))) : ℝ)) :
    ∃ w, apLowerCertificate (fun i : Fin m => c.cell μ (z i.castSucc) s)
      (fun i => c.cell μ (z i.succ) s)
      (fun i u v => c.linear μ b u v + c.Q * apLowerStepBound full C s h
        ((z i.succ).1 - (z i.castSucc).1)) w ∧
      D ≤ ∑ i, apLowerLoss (c.Q * A) ε ω (w i) := by
  let p' (i : Fin m) :=
    apertureWalkPiece p (cut i.castSucc) (cut i.succ) (hcut Fin.castSucc_lt_succ).le
  have hp' (i) := apertureWalkPiece_isPath hp (hcut (Fin.castSucc_lt_succ (i := i))).le
  let L (i : Fin m) := apLowerStepBound full C s h ((z i.succ).1 - (z i.castSucc).1)
  let w (i : Fin m) := (CurvatureVariance.Infra.FPP.walkEdgeFinset (p' i),
    c.linear μ b (p.getVert (cut i.castSucc)) (p.getVert (cut i.succ)) + c.Q * L i)
  refine ⟨w, ⟨?_, fun i => apertureCheapWitness_of_path (p' i) (hp' i) (hz _) (hz _)⟩, ?_⟩
  · have hpair : ∀ i j : Fin m, i < j → Disjoint (w i).1 (w j).1 := by
      intro i j hij
      exact apertureWalkPiece_disjoint_finset hp (hcut Fin.castSucc_lt_succ).le
        (hcut.monotone (show i.succ ≤ j.castSucc from Nat.succ_le_of_lt hij)) (hcut
          Fin.castSucc_lt_succ).le
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hpair i j hlt
    · exact (hpair j i hgt).symm
  · let arg (i : Fin m) := c.reduced μ b (p.getVert (cut i.castSucc)) (p.getVert (cut i.succ))
      (walkCost ω (p' i) : ℝ)
    have hsum : ∑ i, arg i + c.reduced μ b (p.getVert (cut (Fin.last m))) y
        (walkCost ω (p.drop (cut (Fin.last m))) : ℝ) = _ :=
      apLower_sum_reduced c μ b p ω cut hcut hzero
    have H (i : Fin m) : L i - arg i ≤ A * (apLowerLoss (c.Q * A) ε ω (w i) + ε) := by
      have hh := le_max_right 0 (((w i).2 - ∑ e ∈ (w i).1, (ω e : ℝ)) / (c.Q * A) - ε)
      have hh' := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp hh) hA.le
      change A * (((w i).2 - ∑ e ∈ (w i).1, (ω e : ℝ)) / (c.Q * A)) ≤ _ at hh'
      refine le_trans ?_ hh'
      dsimp only [L, arg, w]
      rw [← CurvatureVariance.Infra.FPP.walkCost_eq_sum_walkEdgeFinset ω _ (hp' i)]
      unfold ApertureChart.reduced
      apply le_of_eq
      field_simp [c.Q_pos.ne', hA.ne']
      ring
    have Hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => H i)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at Hsum
    have hcap : (m : ℝ) ≤ cap := by exact_mod_cast hm
    have hε' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcap hε) hA.le
    change A * (D + (cap : ℝ) * ε) - d ≤ (∑ i, L i) + _ at hdet
    apply (le_of_mul_le_mul_left ?_ hA)
    linarith only [hdet, Hsum, hsum, hc, hε']


/-- Multiplicative factor accounting for the lower-profile parameter in the tail estimate. -/
noncomputable def apertureLowerTailFactor (C : ℝ) : ℝ := C * (1 + apLowerProfile)

theorem apertureLowerTailFactor_pos {C : ℝ} (hC : 0 < C) : 0 < apertureLowerTailFactor C := by
  unfold apertureLowerTailFactor apLowerProfile
  positivity

private noncomputable def apLowerLists (M k : ℕ) (s : ℝ) :=
  Σ m : Fin (M * k + 1), Bool × (Fin (m.val + 1) → apLowerGrid s ⌈2 * (M : ℝ) / s + 1⌉)

private noncomputable instance (M k : ℕ) (s : ℝ) : Fintype (apLowerLists M k s) := by
  unfold apLowerLists
  infer_instance

/-- Number of admissible aperture lists for the specified mesh and size parameters. -/
noncomputable def apertureLowerListCount (M k : ℕ) (s : ℝ) : ℕ :=
  Fintype.card (apLowerLists M k s)

private theorem apLower_tail_at_four {x : ℝ} (hx : 1 ≤ x) : apertureCellTail (4 * x / x) = 4 := by
  rw [mul_div_cancel_right₀ _ (ne_of_gt (zero_lt_one.trans_le hx)), apertureCellTail,
    max_eq_right (by simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
        (by norm_num : (7 : ℝ) / 10 ≤ 1)))]

private theorem apLower_path_of_cheap (c : ApertureChart) (μ : PtNorm 1) {b d : ℝ}
    {u w : Vertex 1} {ω : Config 1}
    (hω : c.reduced μ b u w (passageTime ω u w : ℝ) < -d) :
    ∃ p : (latticeGraph 1).Walk u w, p.IsPath ∧
      c.reduced μ b u w (walkCost ω p : ℝ) < -d := by
  let B₀ : Vertex 1 → Vertex 1 → ℝ := fun x y => c.linear μ b x y - c.Q * d
  have hc₀ : ω ∈ witnessEvent (apertureCheapWitness {u} {w} B₀) := by
    rw [apertureCheapWitness_eq]
    refine ⟨u, rfl, w, rfl, ?_⟩
    change c.reduced μ b u w (passageTime ω u w : ℝ) < -d at hω
    have hh' := (div_lt_iff₀ c.Q_pos).mp hω
    dsimp [B₀]
    linarith only [hh']
  obtain ⟨w₀, ⟨x₀, hx₀, x₁, hx₁, p, hp, he, hB₀⟩, hcost⟩ := hc₀
  change x₀ = u at hx₀
  change x₁ = w at hx₁
  subst x₀ x₁
  have he' : w₀.1 = CurvatureVariance.Infra.FPP.walkEdgeFinset p := by
    apply Finset.ext
    intro e
    rw [he e]
    simp only [CurvatureVariance.Infra.FPP.walkEdgeFinset, SimpleGraph.Walk.edges,
      List.mem_toFinset, List.mem_map, Subtype.ext_iff]
  rw [he', hB₀, ← CurvatureVariance.Infra.FPP.walkCost_eq_sum_walkEdgeFinset ω p hp] at hcost
  refine ⟨p, hp, (div_lt_iff₀ c.Q_pos).mpr ?_⟩
  dsimp [B₀] at hcost
  linarith only [hcost]

private theorem apLower_range_grid {q M : ℕ} {h : ℝ} (hh : 0 < h)
    {k : ℕ} (hq : q ≤ M * k) (hk : 0 < (k : ℝ)) (hdef : h = 1 / (k : ℝ))
    (f : Fin (q + 1) → ℝ × ℝ) (hf₀ : f 0 = (0, 0))
    (hδ : ∀ j : Fin q, |(f j.succ - f j.castSucc).1| ≤ 2 * h ∧
      |(f j.succ - f j.castSucc).2| ≤ 2 * h) (j : Fin (q + 1)) :
    |(f j).1| ≤ 2 * M ∧ |(f j).2| ≤ 2 * M := by
  have hcM : (q : ℝ) * (2 * h) ≤ 2 * (M : ℝ) := by
    have hq' : (q : ℝ) ≤ (M : ℝ) * k := by exact_mod_cast hq
    refine (mul_le_mul_of_nonneg_right hq' (by positivity)).trans_eq ?_
    rw [hdef]
    field_simp
  have hj : (j.val : ℝ) ≤ q := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
  have hbound := (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 2 * h)).trans hcM
  exact ⟨(apLower_range_bound (fun j => (f j).1) (congrArg Prod.fst hf₀)
      (fun j => (hδ j).1) j).trans hbound,
    (apLower_range_bound (fun j => (f j).2) (congrArg Prod.snd hf₀)
      (fun j => (hδ j).2) j).trans hbound⟩

private theorem apLower_abs_transfer {u w s : ℝ} (he : |u - w| ≤ s) :
    |w| ≤ |u| + s ∧ |u| ≤ |w| + s := by
  have h₁ := abs_add_le (w - u) u
  have h₂ := abs_add_le (u - w) w
  rw [sub_add_cancel, abs_sub_comm w u] at h₁
  rw [sub_add_cancel] at h₂
  exact ⟨by linarith only [h₁, he], by linarith only [h₂, he]⟩

private theorem apLower_full_budget {M C T cap s A D ε d r Rcost : ℝ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hcap : 0 ≤ cap) (hs : 0 ≤ s)
    (hbig : 30 + 21 * C * T ^ ((4 : ℝ) / 5) ≤ M / 10)
    (hsmall : A * (D + cap * ε) + cap * (C * s) ≤ d)
    (hr : apLowerRemainderBound (21 * C) T r ≤ Rcost) :
    A * (D + cap * ε) - d ≤ M / 10 - 14 * (1 - r) + Rcost := by
  have hnon := mul_nonneg hcap (mul_nonneg hC hs)
  by_cases hback : r < -1
  · rw [apLowerRemainderBound, ite_eq_left hback] at hr
    linarith only [hr, hsmall, hnon, hM]
  · rw [apLowerRemainderBound, ite_eq_right hback] at hr
    linarith only [hr, hsmall, hnon, hbig, le_of_not_gt hback]

private theorem apLower_empty_remainder (c : ApertureChart) (μ : PtNorm 1) (b : ℝ)
    {u w : Vertex 1} (p : (latticeGraph 1).Walk u w) (ω : Config 1) {j : ℕ}
    (hend : j = p.length) :
    c.reduced μ b (p.getVert j) w (walkCost ω (p.drop j) : ℝ) = 0 := by
  have hn : (p.drop j).darts = [] := by
    rw [SimpleGraph.Walk.darts_drop, List.drop_eq_nil_of_le]
    simpa using hend.ge
  simp [ApertureChart.reduced, ApertureChart.linear, walkCost, hn, hend]

private theorem apLower_end_mem (c : ApertureChart) (μ : PtNorm 1)
    {w : Vertex 1} {s : ℝ} (hw : c.coords μ w = (1, 0)) (hs : 0 ≤ s) :
    w ∈ c.cell μ (1, 0) s := by
  have hwidth : 0 ≤ s / 2 := by positivity
  simpa only [ApertureChart.cell, Set.mem_ofPred_eq, hw, sub_self, abs_zero, and_self] using hwidth

open scoped Classical in
private theorem measure_aperture_lower_of_cuts_hcover (c : ApertureChart) (μ : PtNorm (1 : ℕ))
    (b₀ C s ε D d : ℝ) (M k : ℕ) (hC : (0 : ℝ) < C) (hk : (4 : ℕ) ≤ k) (hs : (0 : ℝ) < s)
    (hsk : s ≤ (1 : ℝ) / (↑k : ℝ) / (100 : ℝ)) (hε : (0 : ℝ) ≤ ε)
    (hε₁ : (1 : ℝ) / c.length ≤ (1 : ℝ) / (↑k : ℝ) / (40 : ℝ))
    (hε₂ : ((1 : ℝ) + |c.slope|) / c.width μ ≤ (1 : ℝ) / (↑k : ℝ) / (40 : ℝ))
    (hbig : (30 : ℝ) + (21 : ℝ) * C * ((3 : ℝ) * (↑M : ℝ) + (6 : ℝ)) ^ (4 / 5 : ℝ) ≤ (↑M : ℝ) /
        (10 : ℝ))
    (hsmall : apertureLowerTailFactor C * (D + (↑(M * k) : ℝ) * ε) + (↑(M * k) : ℝ) * (C * s) ≤ d)
    {u w : Vertex (1 : ℕ)} (hu : c.coords μ u = ((0 : ℝ), (0 : ℝ)))
    (hw' : c.coords μ w = ((1 : ℝ), (0 : ℝ))) :
    let h : ℝ := (1 : ℝ) / (↑k : ℝ)
    let cap : ℕ := M * k
    let T : ℝ := (3 : ℝ) * (↑M : ℝ) + (6 : ℝ)
    let A : ℝ := apertureLowerTailFactor C
    ∀ (_hA : (0 : ℝ) < apertureLowerTailFactor C) (_hkR : (0 : ℝ) < (↑k : ℝ)) (_hh : (0 : ℝ) < h)
      (_hh₁ : h ≤ (1 / 4 : ℝ)),
    let b : Bool → ℝ := fun (full : Bool) ↦ if full = true then c.secant μ else b₀
    let I : Type := apLowerLists M k s
    let m : I → ℕ := fun (i : I) ↦ (↑i.fst : ℕ)
    let full : I → Bool := fun (i : I) ↦ i.snd.1
    let z : (i : I) → Fin (m i + (1 : ℕ)) → ℝ × ℝ := fun (i : I) (j : Fin (m i + (1 : ℕ))) ↦
        (↑(i.snd.2 j) : ℝ × ℝ)
    let L : (i : I) → Fin (m i) → ℝ := fun (i : I) (j : Fin (m i)) ↦ apLowerStepBound (full i) C s
        h ((z i j.succ).1 - (z i j.castSucc).1)
    let B : (i : I) → Fin (m i) → Vertex (1 : ℕ) → Vertex (1 : ℕ) → ℝ := fun (i : I) (j : Fin (m
        i)) (u w : Vertex (1 : ℕ)) ↦ c.linear μ (b (full i)) u w + c.Q * L i j
    let r : I → ℝ := fun (i : I) ↦ (1 : ℝ) - (z i (Fin.last (m i))).1
    let G : I → Set (Config (1 : ℕ)) := fun (i : I) ↦ {ω : Config (1 : ℕ) | ∃ (w : Fin (m i) →
        Finset (Edge (1 : ℕ)) × ℝ), apLowerCertificate (fun (j : Fin (m i)) ↦ c.cell μ (z i
        j.castSucc) s) (fun (j : Fin (m i)) ↦ c.cell μ (z i j.succ) s) (B i) w ∧ D ≤ ∑ j : Fin (m
        i), apLowerLoss (c.Q * A) ε ω (w j)}
    let R : I → Set (Config (1 : ℕ)) := fun (i : I) ↦ if full i = true then apLowerCheap c μ
        (c.secant μ) s (z i (Fin.last (m i))) ((1 : ℝ), (0 : ℝ)) (apLowerRemainderBound ((21 : ℝ)
        * C) T (r i)) else ∅
    let E : I → Set (Config (1 : ℕ)) := fun (i : I) ↦ if apLowerGoodList h s cap (full i) (z i)
        then G i ∪ R i else ∅
    {ω : Config (1 : ℕ) | c.reduced μ (c.secant μ) u w (↑(passageTime ω u w) : ℝ) < -d} ⊆ ⋃ (i :
        I), E i := by
  intro h cap T A hA hkR hh hh₁ b I m full z L B r G R E ω hω
  obtain ⟨p, hp, hcost⟩ := apLower_path_of_cheap c μ hω
  obtain ⟨q, hq, cut, hm, hzero, hlast, hstop, hstep⟩ := exists_aperture_cuts μ c h h hh hh cap p
  have hR : max 1 |c.slope| / c.width μ ≤ h := by
    refine (div_le_div_of_nonneg_right ?_ (c.width_pos μ).le).trans (hε₂.trans (by linarith only
      [hh]))
    exact max_le (by linarith only [abs_nonneg c.slope]) (by linarith)
  have hstep' (j : Fin q) := hstep j
  let f (j : Fin (q + 1)) := c.coords μ (p.getVert (cut j))
  have hf₀ : f 0 = (0, 0) := by simp [f, hzero, hu]
  have hδ (j : Fin q) : |(f j.succ - f j.castSucc).1| ≤ 2 * h ∧ |(f j.succ - f j.castSucc).2| ≤
    2 * h :=
    ⟨(hstep' j).2.2.1.trans (by linarith only [hε₁, hh]), (hstep' j).2.2.2.trans (by linarith
      only [hR])⟩
  have hzGrid := apLower_range_grid hh hq hkR rfl f hf₀ hδ
  let i : I := ⟨⟨q, Nat.lt_succ_of_le hq⟩, decide (cut (Fin.last q) < p.length),
    fun j => ⟨apLowerCenter s (f j), apLower_center_grid hs (hzGrid j).1 (hzGrid j).2⟩⟩
  have hcell (j : Fin (q + 1)) : p.getVert (cut j) ∈ c.cell μ (z i j) s := apLower_center_mem c μ
    hs _
  have hi : apLowerGoodList h s cap (full i) (z i) := by
    refine ⟨by change apLowerCenter s (f 0) = _; simp [hf₀, apLowerCenter], ?_, ?_⟩
    · intro hf
      exact hstop.resolve_right (ne_of_lt (of_decide_eq_true hf))
    · intro j
      have hdist := apLower_cell_delta c μ (hcell j.castSucc) (hcell j.succ)
      refine ⟨by linarith only [(apLower_abs_transfer hdist.1).1, (hδ j).1, hsk, hh],
        by linarith only [(apLower_abs_transfer hdist.2).1, (hδ j).2, hsk, hh], fun hf => ?_⟩
      have hlt : cut j.succ < p.length := (hm.monotone (Fin.le_last _)).trans_lt
        (of_decide_eq_true hf)
      exact ((hstep' j).2.1.resolve_left hlt.ne).imp
        (fun h => h.trans (apLower_abs_transfer hdist.1).2)
        (fun h => h.trans (apLower_abs_transfer hdist.2).2)
  apply Set.mem_iUnion.mpr
  refine ⟨i, ?_⟩
  simp only [E, ite_eq_left hi]
  by_cases hbad : ω ∈ R i
  · exact Or.inr hbad
  left
  have hcost' : c.reduced μ (b (full i)) u w (walkCost ω p : ℝ) < -d := by
    rw [apLower_reduced_eq, hu, hw']
    simpa only [apLower_reduced_eq, hu, hw', Prod.fst_sub, Prod.snd_sub, sub_zero, mul_one,
      mul_zero, add_zero] using hcost
  apply apLower_list_loss c μ p hp ω cut hm hzero (z i) _ C s h A ε D d (full i)
    hA hε hq hcell hcost'
  let Rcost := c.reduced μ (b (full i)) (p.getVert (cut (Fin.last q))) w
    (walkCost ω (p.drop (cut (Fin.last q))) : ℝ)
  change A * (D + (cap : ℝ) * ε) - d ≤ (∑ j, L i j) + Rcost
  by_cases hf : full i = true
  · have hnot := hbad
    simp only [R, hf, ite_true] at hnot
    have hr : apLowerRemainderBound (21 * C) T (r i) ≤ Rcost := by
      by_contra! hlt
      apply hnot
      refine ⟨_, hcell (Fin.last q), w, apLower_end_mem c μ hw' (by positivity), ?_⟩
      have hp' := CurvatureVariance.Infra.FPP.passageTime_le_walkCost ω (p.drop (cut (Fin.last
        q)))
      have hle : c.reduced μ (b (full i)) _ w (passageTime ω _ w : ℝ) ≤ Rcost :=
        div_le_div_of_nonneg_right (sub_le_sub_right (by exact_mod_cast hp') _) c.Q_pos.le
      simpa only [b, hf, ite_true] using hle.trans_lt hlt
    have hsum : (∑ j, L i j) = (M : ℝ) / 10 - 14 * (1 - r i) := by
      simp only [L, apLowerStepBound, hf, ite_true, Finset.sum_sub_distrib, ← Finset.mul_sum,
        apLower_telescope (fun j => (z i j).1), hi.1, sub_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hi.2.1 hf, cap, Nat.cast_mul, h, r]
      field_simp
      ring
    rw [hsum]
    exact apLower_full_budget (Nat.cast_nonneg M) hC.le (Nat.cast_nonneg cap) hs.le hbig hsmall hr
  · have hend : cut (Fin.last q) = p.length := hlast.antisymm
      (le_of_not_gt (fun h => hf (decide_eq_true h)))
    have hr : Rcost = 0 := apLower_empty_remainder c μ (b (full i)) p ω hend
    rw [hr, add_zero]
    simp only [L, apLowerStepBound, ite_eq_right hf, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hq' : (q : ℝ) ≤ cap := by exact_mod_cast hq
    linarith only [hsmall, mul_le_mul_of_nonneg_right hq' (mul_nonneg hC.le hs.le)]

/-- Fixed-scale lower-deviation bound obtained by summing the BK estimates over the cut lists. -/
theorem measure_aperture_lower_of_cuts {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (c : ApertureChart) (μ : PtNorm 1) (b₀ C s ε D d x K rate : ℝ) (M k : ℕ)
    (hC : 0 < C) (hM : 1 ≤ M) (hk : 4 ≤ k)
    (hs : 0 < s) (hsk : s ≤ (1 / (k : ℝ)) / 100) (hCs : C * s ≤ (1 / (k : ℝ)) / 20)
    (hε : 0 ≤ ε) (hx : 1 ≤ x)
    (hv₀ : 1 ≤ x * apertureLowerRate k ε) (hK : 0 ≤ K)
    (ht : |c.slope| ≤ 3 / 2)
    (hw : c.widthSlope μ * (3 * (M : ℝ) + 6) ≤ (1 / (k : ℝ)) / 80)
    (hε₁ : 1 / c.length ≤ (1 / (k : ℝ)) / 40)
    (hε₂ : (1 + |c.slope|) / c.width μ ≤ (1 / (k : ℝ)) / 40)
    (hα : ∀ b, |b - c.secant μ| * c.width μ ≤ c.Q →
      2000 * (3 * (M : ℝ) + 6) * (|b * c.width μ / c.Q| + 1) ≤
        c.length * slopeCost μ c.slope / c.Q)
    (hb₀ : ∀ t, slopeCost μ c.slope + b₀ * (t - c.slope) ≤ slopeCost μ t)
    (hbig : 30 + 21 * C * (3 * (M : ℝ) + 6) ^ ((4 : ℝ) / 5) ≤ (M : ℝ) / 10)
    (hsmall : apertureLowerTailFactor C * (D + ((M * k : ℕ) : ℝ) * ε) +
      ((M * k : ℕ) : ℝ) * (C * s) ≤ d)
    (hExt : ∀ (a : ℝ), (a = 1 / (k : ℝ) / 20 ∨ a = 1) →
      ∀ (z z' : ℝ × ℝ) (v b : ℝ), 1 ≤ v → |b - c.secant μ| * c.width μ ≤ c.Q →
        let x₀ := c.anchor μ (z.1 - a, z.2)
        let x₁ := c.anchor μ (z'.1 + a, z'.2)
        let Δ := c.coords μ x₁ - c.coords μ x₀
        x₀.1 < x₁.1 →
        |((vtxY x₁ : ℝ) - vtxY x₀)| ≤ 2 * ((x₁.1 : ℝ) - x₀.1) →
        P {ω | ∃ u ∈ c.cell μ z s, ∃ w ∈ c.cell μ z' s,
          c.reduced μ b u w (passageTime ω u w : ℝ) <
            c.shape μ b Δ - C * (s + apertureCellTail (v / x) *
              (a ^ ((1 : ℝ) / 3) + aperturePairFactor Δ.1 Δ.2))} ≤
          ENNReal.ofReal (C * Real.exp (-v)))
    (hsum : ∀ m ≤ M * k, ∀ Z : Fin m → Config 1 → ℝ,
      (∀ i ω, 0 ≤ Z i ω) →
      (∀ u : Fin m → ℝ, P {ω | ∀ i, 0 < u i → u i < Z i ω} ≤
        ENNReal.ofReal (∏ i, if 0 < u i then max 1 C * Real.exp (-(x * apertureLowerRate k (u i)))
          else 1)) →
      P {ω | D ≤ ∑ i, Z i ω} ≤ ENNReal.ofReal (K * Real.exp (-(rate * x))))
    {u w : Vertex 1} (hu : c.coords μ u = (0, 0)) (hw' : c.coords μ w = (1, 0)) :
    P {ω | c.reduced μ (c.secant μ) u w (passageTime ω u w : ℝ) < -d} ≤
      ENNReal.ofReal ((apertureLowerListCount M k s : ℝ) *
        (K * Real.exp (-(rate * x)) + C * Real.exp (-(4 * x)))) := by
  classical
  let h : ℝ := 1 / (k : ℝ)
  let cap := M * k
  let T := 3 * (M : ℝ) + 6
  let A := apertureLowerTailFactor C
  have hA := apertureLowerTailFactor_pos hC
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hh : 0 < h := one_div_pos.mpr hkR
  have hh₁ : h ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)
  have hT : 3 ≤ T :=
    (le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 3) (by exact_mod_cast hM)).trans
      (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 6))
  have hB := (apertureChart_shape_bounds μ c).2.2.2.2.2 b₀ hb₀
  let b (full : Bool) := if full then c.secant μ else b₀
  have hb (full) : |b full - c.secant μ| * c.width μ ≤ c.Q := by
    cases full
    · exact hB.1
    · simp [b, c.Q_pos.le]
  let I := apLowerLists M k s
  let m (i : I) := i.1.val
  let full (i : I) := i.2.1
  let z (i : I) (j : Fin (m i + 1)) : ℝ × ℝ := (i.2.2 j).val
  let L (i : I) (j : Fin (m i)) := apLowerStepBound (full i) C s h ((z i j.succ).1 - (z i
    j.castSucc).1)
  let B (i : I) (j : Fin (m i)) (u w : Vertex 1) := c.linear μ (b (full i)) u w + c.Q * L i j
  let r (i : I) := 1 - (z i (Fin.last (m i))).1
  let G (i : I) := {ω | ∃ w, apLowerCertificate (fun j => c.cell μ (z i j.castSucc) s)
      (fun j => c.cell μ (z i j.succ) s) (B i) w ∧
        D ≤ ∑ j, apLowerLoss (c.Q * A) ε ω (w j)}
  let R (i : I) := if full i then apLowerCheap c μ (c.secant μ) s (z i (Fin.last (m i))) (1, 0)
    (apLowerRemainderBound (21 * C) T (r i)) else ∅
  let E (i : I) := if apLowerGoodList h s cap (full i) (z i) then G i ∪ R i else ∅
  have hbound (i : I) : P (E i) ≤ ENNReal.ofReal
      (K * Real.exp (-(rate * x)) + C * Real.exp (-(4 * x))) := by
    by_cases hi : apLowerGoodList h s cap (full i) (z i)
    · have hmi : m i ≤ cap := Nat.le_of_lt_succ i.1.isLt
      have h2000 := hα _ (hb (full i))
      have hsmallα : 2000 * (|b (full i) * c.width μ / c.Q| + 1) ≤
          c.length * slopeCost μ c.slope / c.Q :=
        (mul_le_mul_of_nonneg_right (by linarith only [hT]) (by positivity)).trans h2000
      have hwr : 0 ≤ c.widthSlope μ := by
        have hp := c.width_pos μ
        unfold ApertureChart.width at hp
        exact (pos_of_mul_pos_right hp c.length_pos.le).le
      have hw₁ : c.widthSlope μ * (4 * h) ≤ (h / 20) / 4 := by
        have hhT : 4 * h ≤ T := by linarith only [hh₁, hT]
        exact (mul_le_mul_of_nonneg_left hhT hwr).trans (by convert hw using 1; ring)
      obtain ⟨Z, hZ, hsub, htail⟩ := apLower_sum_certificate hP
        (fun j => c.cell μ (z i j.castSucc) s) (fun j => c.cell μ (z i j.succ) s)
        (B i) (c.Q * A) ε D (mul_pos c.Q_pos hA) (fun a => max 1 C * Real.exp (-(x *
          apertureLowerRate k a)))
        (fun _ => by positivity) (fun j a ha => by
          let v := x * apertureLowerRate k (a + ε)
          have hv : 1 ≤ v := hv₀.trans (mul_le_mul_of_nonneg_left
            (apLower_rate_mono k hε (by linarith only [ha])) (zero_le_one.trans hx))
          have hx₀ := zero_lt_one.trans_le hx
          have hvx : v / x = apertureLowerRate k (a + ε) := by dsimp [v]; field_simp
          have hpow : h ^ ((1 : ℝ) / 3) * apertureCellTail (v / x) ≤ a + ε := by
            rw [hvx, show h = (k : ℝ)⁻¹ by simp [h, one_div], Real.inv_rpow hkR.le]
            refine (mul_le_mul_of_nonneg_left (apLower_tail_rate k (by positivity))
              (by positivity)).trans_eq ?_
            field_simp [Real.rpow_pos_of_pos hkR ((1 : ℝ) / 3) |>.ne']
          have hmode : if full i then b (full i) = c.secant μ else ∀ z, 0 ≤ c.shape μ (b (full i))
            z := by
            generalize full i = f
            cases f <;> simp [b, hB.2]
          have hp := apLower_step_tail c μ P (b (full i)) C s h (full i)
            (z i j.castSucc) (z i j.succ) hh hh₁ hs.le hsk hC.le hCs ht hw₁ hsmallα hε₁ hε₂
            (hi.2.2 j).1 (hi.2.2 j).2.1 hmode (hi.2.2 j).2.2 (apertureCellTail (v / x))
            (apertureCellTail_nonneg (div_nonneg (zero_le_one.trans hv) hx₀.le)) _
            (hExt _ (Or.inl rfl) _ _ v _ hv (hb _))
          refine (measure_mono (t := apLowerCheap c μ (b (full i)) s _ _ _) ?_).trans (hp.trans ?_)
          · rw [apLower_cheap_eq]
            rintro ω ⟨u, hu', w, hw'', hc⟩
            refine ⟨u, hu', w, hw'', hc.trans_le ?_⟩
            dsimp only [B, L]
            have H := mul_le_mul_of_nonneg_left hpow hA.le
            change A * (h ^ ((1 : ℝ) / 3) * apertureCellTail (v / x)) ≤ A * (a + ε) at H
            have H' := mul_le_mul_of_nonneg_left H c.Q_pos.le
            dsimp only [A, apertureLowerTailFactor] at H' ⊢
            linarith only [H']
          · apply ENNReal.ofReal_le_ofReal
            refine mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (neg_le_neg ?_))
              (Real.exp_nonneg _) (zero_le_one.trans (le_max_left _ _))
            exact mul_le_mul_of_nonneg_left (apLower_rate_mono k ha.le (by linarith only [hε]))
              hx₀.le)
      have hr : P (R i) ≤ ENNReal.ofReal (C * Real.exp (-(4 * x))) := by
        by_cases hf : full i = true
        · have hz := apLower_good_list_end h s (M := M) (k := k) hkR rfl hmi hi
          have hrr : |1 - (z i (Fin.last (m i))).1| ≤ T - 3 := by dsimp [T]; linarith only [hz.1]
          have hry : |0 - (z i (Fin.last (m i))).2| ≤ T - 3 := by
            rw [zero_sub, abs_neg]
            dsimp [T]
            linarith only [hz.2]
          have hαr := hα (c.secant μ) (by simp [c.Q_pos.le])
          have hαr' : 640 * T * (|c.secant μ * c.width μ / c.Q| + 1) ≤
              c.length * slopeCost μ c.slope / c.Q :=
            (mul_le_mul_of_nonneg_right (by linarith only [hT]) (by positivity)).trans hαr
          simp only [R, hf, ite_true]
          apply apLower_remainder_tail c μ P C s T _ (1, 0) hT (by linarith only [hsk, hh₁])
            hC.le ht (hw.trans (by linarith only [hh₁])) hαr'
            (hε₁.trans (by linarith only [hh₁])) (hε₂.trans (by linarith only [hh₁])) hrr hry
          have hfour := apLower_tail_at_four hx
          simpa only [Real.one_rpow, hfour, apLowerCheap] using
            hExt 1 (Or.inr rfl) _ (1, 0) (4 * x) _ (by linarith only [hx]) (by simp [c.Q_pos.le])
        · simp only [R, ite_eq_right hf, measure_empty, zero_le]
      change P (if apLowerGoodList h s cap (full i) (z i) then G i ∪ R i else ∅) ≤ _
      rw [ite_eq_left hi]
      refine (measure_union_le _ _).trans ((add_le_add
        ((measure_mono hsub).trans (hsum _ hmi Z hZ htail)) hr).trans_eq ?_)
      exact (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    · simp only [E, ite_eq_right hi, measure_empty, zero_le]
  have hcover : {ω | c.reduced μ (c.secant μ) u w (passageTime ω u w : ℝ) < -d} ⊆ ⋃ i, E i := by
    exact measure_aperture_lower_of_cuts_hcover c μ b₀ C s ε D d M k hC hk hs hsk hε hε₁ hε₂ hbig
      hsmall hu hw' hA hkR hh hh₁
  calc
    _ ≤ P (⋃ i, E i) := measure_mono hcover
    _ ≤ ∑' i, P (E i) := measure_iUnion_le _
    _ ≤ ∑' _ : I, ENNReal.ofReal (K * Real.exp (-(rate * x)) + C * Real.exp (-(4 * x))) :=
      tsum_le_tsum hbound
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      rfl

end FPPLattice

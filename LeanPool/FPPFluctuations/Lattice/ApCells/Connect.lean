/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.ApCells.Pair
import LeanPool.FPPFluctuations.Lattice.ApCells.Size
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.ApGeom.Width
import LeanPool.FPPFluctuations.Lattice.Convex.Defs
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-!
# Dyadic aperture connectors

Dyadic cell centers, a bounded physical cutoff, and upper connector costs as
in aperture.tex, lines 406–418.
-/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

private noncomputable def apCellScale (a : ℝ) (k : ℕ) : ℝ := a * (1 / 2 : ℝ) ^ k
private theorem apCellScale_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < apCellScale a k := by
  unfold apCellScale
  positivity
private theorem apCellScale_succ (a : ℝ) (k : ℕ) :
    apCellScale a (k + 1) = apCellScale a k / 2 := by
  unfold apCellScale
  rw [pow_succ]
  ring
private theorem apCellScale_le {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : apCellScale a k ≤ a := by
  unfold apCellScale
  exact mul_le_of_le_one_right ha (pow_le_one₀ (by norm_num) (by norm_num))
private theorem apCellScale_antitone {a : ℝ} (ha : 0 ≤ a) : Antitone (apCellScale a) :=
  antitone_nat_of_succ_le fun k => by
    rw [apCellScale_succ]
    exact div_le_self (mul_nonneg ha (by positivity)) (by norm_num)

private def apCellSign (b : Bool) : ℝ := if b then 1 else -1
private theorem apCellSign_abs (b : Bool) : |apCellSign b| = 1 := by cases b <;> norm_num
  [apCellSign]

private abbrev ApCellBranch := Bool × Bool

private noncomputable def apCellCenter (a θ : ℝ) (z : ℝ × ℝ) :
    (k : ℕ) → (Fin k → ApCellBranch) → ℝ × ℝ
  | 0, _ => z
  | k + 1, p =>
    let q := apCellCenter a θ z k (Fin.init p)
    let e := p (Fin.last k)
    (q.1 + apCellSign e.1 * (θ * apCellScale a k / 4),
      q.2 + apCellSign e.2 * (θ * apCellScale a k / 4))

private theorem apCell_choose_sign (x q s : ℝ) (_hs : 0 ≤ s)
    (hx : |x - q| ≤ s / 2) :
    ∃ b : Bool, |x - (q + apCellSign b * (s / 4))| ≤ s / 4 := by
  rw [abs_le] at hx
  by_cases h : q ≤ x
  · refine ⟨true, abs_le.mpr ⟨?_, ?_⟩⟩ <;> simp only [apCellSign, ite_true, one_mul] <;> linarith
  · refine ⟨false, abs_le.mpr ⟨?_, ?_⟩⟩ <;> simp only [apCellSign, Bool.false_eq_true, ite_false,
      neg_mul, one_mul] <;> linarith
private theorem apCellCenter_cover {a θ : ℝ} (ha : 0 < a) (hθ : 0 ≤ θ)
    (z w : ℝ × ℝ) (h₁ : |w.1 - z.1| ≤ θ * a / 2) (h₂ : |w.2 - z.2| ≤ θ * a / 2)
    (k : ℕ) :
    ∃ p : Fin k → ApCellBranch,
      |w.1 - (apCellCenter a θ z k p).1| ≤ θ * apCellScale a k / 2 ∧
      |w.2 - (apCellCenter a θ z k p).2| ≤ θ * apCellScale a k / 2 := by
  induction k with
  | zero =>
    exact ⟨fun _ => (false, false), by simpa [apCellCenter, apCellScale] using h₁,
      by simpa [apCellCenter, apCellScale] using h₂⟩
  | succ k ih =>
    obtain ⟨p, hp₁, hp₂⟩ := ih
    obtain ⟨e, he⟩ := apCell_choose_sign _ _ _ (mul_nonneg hθ (apCellScale_pos ha k).le) hp₁
    obtain ⟨f, hf⟩ := apCell_choose_sign _ _ _ (mul_nonneg hθ (apCellScale_pos ha k).le) hp₂
    refine ⟨Fin.snoc p (e, f), ?_⟩
    simp only [apCellCenter, Fin.init_snoc, Fin.snoc_last, apCellScale_succ]
    exact ⟨by linarith only [he], by linarith only [hf]⟩

private noncomputable def apCellNode (a θ : ℝ)
    (z : ℝ × ℝ) (e : Bool) (k : ℕ) (p : Fin k → ApCellBranch) : ℝ × ℝ :=
  let q := apCellCenter a θ z k p
  (q.1 - apCellSign e * apCellScale a k, q.2)

private def apCellFirst {α : Type*} (e : Bool) (x y : α) : α := if e then x else y
private def apCellLast {α : Type*} (e : Bool) (x y : α) : α := if e then y else x

private theorem apCell_ideal_chord {a θ : ℝ} (ha : 0 < a) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1 / 4)
    (z : ℝ × ℝ) (e : Bool) (k : ℕ)
    (p : Fin (k + 1) → ApCellBranch) :
    let x := apCellNode a θ z e k (Fin.init p)
    let y := apCellNode a θ z e (k + 1) p
    let d := apCellLast e x y - apCellFirst e x y
    apCellScale a k / 3 ≤ d.1 ∧ d.1 ≤ 2 * apCellScale a k / 3 ∧
      |d.2| ≤ θ * apCellScale a k / 4 := by
  have h₀ := (apCellScale_pos ha k).le
  have hbound := mul_le_mul_of_nonneg_right hθ₁ h₀
  have hh (b : Bool) : |apCellSign b * (θ * apCellScale a k / 4)| ≤ θ * apCellScale a k / 4 := by
    rw [abs_mul, apCellSign_abs, one_mul, abs_of_nonneg (by positivity)]
  have h₁ := abs_le.mp (hh (p (Fin.last k)).1)
  have h₂ := hh (p (Fin.last k)).2
  cases e <;> simp only [apCellNode, apCellFirst, apCellLast, apCellCenter, apCellScale_succ,
    apCellSign, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_mul, Prod.fst_sub,
      Prod.snd_sub] at *
  · refine ⟨by linarith only [h₁.2, hbound, h₀], by linarith only [h₁.1, hbound, h₀], ?_⟩
    rw [show (apCellCenter a θ z k (Fin.init p)).2 -
        ((apCellCenter a θ z k (Fin.init p)).2 +
          (if (p (Fin.last k)).2 = true then 1 else -1) * (θ * apCellScale a k / 4)) =
        -((if (p (Fin.last k)).2 = true then (1 : ℝ) else -1) * (θ * apCellScale a k / 4)) by ring,
      abs_neg]
    exact h₂
  · refine ⟨by linarith only [h₁.1, hbound, h₀], by linarith only [h₁.2, hbound, h₀], ?_⟩
    rwa [add_sub_cancel_left]

private theorem apCell_anchor_errors (c : ApertureChart) (μ : PtNorm 1) (z : ℝ × ℝ) :
    |((c.anchor μ z).1 : ℝ) - c.length * z.1| ≤ 1 / 2 ∧
    |(vtxY (c.anchor μ z) : ℝ) - (c.slope * c.length * z.1 + c.width μ * z.2)| ≤ 1 / 2 := by
  constructor
  · exact (abs_sub_comm _ _).trans_le (abs_sub_round _)
  · exact (abs_sub_comm _ _).trans_le (abs_sub_round _)
private theorem apCell_chord_errors (c : ApertureChart) (μ : PtNorm 1) (z z' : ℝ × ℝ) :
    |((c.anchor μ z').1 : ℝ) - (c.anchor μ z).1 - c.length * (z'.1 - z.1)| ≤ 1 ∧
    |((vtxY (c.anchor μ z') : ℝ) - vtxY (c.anchor μ z)) -
      (c.slope * (c.length * (z'.1 - z.1)) + c.width μ * (z'.2 - z.2))| ≤ 1 := by
  have h := apCell_anchor_errors c μ z
  have h' := apCell_anchor_errors c μ z'
  constructor
  · rw [show ((c.anchor μ z').1 : ℝ) - (c.anchor μ z).1 - c.length * (z'.1 - z.1) =
      (((c.anchor μ z').1 : ℝ) - c.length * z'.1) -
        (((c.anchor μ z).1 : ℝ) - c.length * z.1) by ring]
    exact (abs_sub _ _).trans (by linarith only [h.1, h'.1])
  · rw [show ((vtxY (c.anchor μ z') : ℝ) - vtxY (c.anchor μ z)) -
        (c.slope * (c.length * (z'.1 - z.1)) + c.width μ * (z'.2 - z.2)) =
      ((vtxY (c.anchor μ z') : ℝ) - (c.slope * c.length * z'.1 + c.width μ * z'.2)) -
        ((vtxY (c.anchor μ z) : ℝ) - (c.slope * c.length * z.1 + c.width μ * z.2)) by ring]
    exact (abs_sub _ _).trans (by linarith only [h.2, h'.2])

private theorem apCell_pt2_add (x y u v : ℝ) :
    pt2 x y + pt2 u v = pt2 (x + u) (y + v) := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · apply PiLp.ext
    intro i
    rfl
private theorem apCell_norm_le (μ : PtNorm 1) (x y : ℝ) :
    μ.val (pt2 x y) ≤ μ.val (pt2 1 0) * |x| + μ.val (pt2 0 1) * |y| := by
  have he : x • pt2 1 0 + y • pt2 0 1 = pt2 x y := by
    rw [apGeom_pt2_smul, apGeom_pt2_smul, apCell_pt2_add]
    simp only [mul_zero, mul_one, add_zero, zero_add]
  rw [← he]
  simpa only [map_smul_eq_mul, Real.norm_eq_abs, mul_comm |x|, mul_comm |y|]
    using map_add_le_add μ.val (x • pt2 1 0) (y • pt2 0 1)

private theorem apCell_shape_small (c : ApertureChart) (μ : PtNorm 1) {b R Y : ℝ}
    (hb : |b - c.secant μ| * c.width μ ≤ c.Q) (hR : 0 < R) (hY : |Y| ≤ R) :
    c.shape μ b (R, Y) ≤ 2 * |Y| := by
  have hsmall := (apertureChart_shape_bounds μ c).2.2.2.1 (Y / R)
    (by rw [abs_div, abs_of_pos hR, div_le_one hR]; exact hY)
  have he : c.shape μ (c.secant μ) (R, Y) =
      R * c.shape μ (c.secant μ) (1, Y / R) := by
    unfold ApertureChart.shape
    simp only [mul_one]
    rw [show pt2 (c.length * R) (c.slope * c.length * R + c.width μ * Y) =
        R • pt2 c.length (c.slope * c.length + c.width μ * (Y / R)) by
      rw [apGeom_pt2_smul]
      congr 1 <;> field_simp]
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hR]
    field_simp
  have hsec : c.shape μ (c.secant μ) (R, Y) ≤ |Y| := by
    rw [he]
    have h := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hsmall) hR.le
    rwa [abs_div, abs_of_pos hR, mul_div_cancel₀ _ hR.ne'] at h
  have hb' : (c.secant μ - b) * c.width μ * Y ≤ c.Q * |Y| := calc
    _ ≤ |(c.secant μ - b) * c.width μ * Y| := le_abs_self _
    _ = |b - c.secant μ| * c.width μ * |Y| := by
      rw [abs_mul, abs_mul, abs_sub_comm, abs_of_pos (c.width_pos μ)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have he' : c.shape μ b (R, Y) = c.shape μ (c.secant μ) (R, Y) +
      ((c.secant μ - b) * c.width μ * Y) / c.Q := by
    unfold ApertureChart.shape
    rw [← add_div]
    congr 1
    ring
  rw [he']
  linarith only [hsec, (div_le_iff₀ c.Q_pos).2 (by simpa only [mul_comm c.Q] using hb')]

private theorem apCell_b_bound (c : ApertureChart) (μ : PtNorm 1) {b : ℝ}
    (hb : |b - c.secant μ| * c.width μ ≤ c.Q) :
    |b| ≤ 2 * μ.val (pt2 0 1) := by
  let u := c.widthSlope μ
  have hu : 0 < u := (symWidth_spec μ c.slope (div_pos c.Q_pos c.length_pos)).1
  have he : secondDiff μ c.slope u = c.Q / c.length :=
    (symWidth_spec μ c.slope (div_pos c.Q_pos c.length_pos)).2
  have hq : c.Q ≤ μ.val (pt2 0 1) * c.width μ := by
    have hh := secondDiff_le_mul_abs μ c.slope u
    rw [he, abs_of_pos hu, div_le_iff₀ c.length_pos] at hh
    change c.Q ≤ μ.val (pt2 0 1) * (c.length * u)
    linarith only [hh]
  have hp : |c.secant μ| ≤ μ.val (pt2 0 1) := by
    have hh := abs_slopeCost_sub_le μ (c.slope + u) (c.slope - u)
    change |(slopeCost μ (c.slope + u) - slopeCost μ (c.slope - u)) / (2 * u)| ≤ _
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * u), div_le_iff₀ (by positivity : 0 < 2 * u)]
    rwa [show c.slope + u - (c.slope - u) = 2 * u by ring,
      abs_of_pos (by positivity : 0 < 2 * u)] at hh
  have hb' := le_of_mul_le_mul_right (hb.trans hq) (c.width_pos μ)
  have ht := abs_sub_le b (c.secant μ) 0
  simp only [sub_zero] at ht
  linarith only [ht, hp, hb']

private theorem apCell_shape_round (c : ApertureChart) (μ : PtNorm 1) (b : ℝ)
    (ht : |c.slope| ≤ 3 / 2) (hb : |b - c.secant μ| * c.width μ ≤ c.Q) (z z' : ℝ × ℝ) :
    c.shape μ b (c.coords μ (c.anchor μ z') - c.coords μ (c.anchor μ z)) ≤
      c.shape μ b (z' - z) + (2 * μ.val (pt2 1 0) + 8 * μ.val (pt2 0 1)) / c.Q := by
  let x := c.anchor μ z
  let y := c.anchor μ z'
  let X := (y.1 : ℝ) - x.1
  let Y := (vtxY y : ℝ) - vtxY x
  let H := c.length * (z'.1 - z.1)
  let V := c.slope * H + c.width μ * (z'.2 - z.2)
  let A := μ.val (pt2 1 0)
  let B := μ.val (pt2 0 1)
  have hA : 0 ≤ A := apply_nonneg _ _
  have hB : 0 ≤ B := apply_nonneg _ _
  have hr : |X - H| ≤ 1 ∧ |Y - V| ≤ 1 := apCell_chord_errors c μ z z'
  have hg : |slopeCost μ c.slope| ≤ A + 3 / 2 * B := by
    change |μ.val (pt2 1 c.slope)| ≤ _
    rw [abs_of_nonneg (apply_nonneg μ.val (pt2 1 c.slope))]
    have h := apCell_norm_le μ 1 c.slope
    rw [abs_one, mul_one] at h
    linarith only [h, mul_le_mul_of_nonneg_right ht hB]
  have hbr := apCell_b_bound c μ hb
  have hn : μ.val (pt2 X Y) ≤ μ.val (pt2 H V) + (A + B) := by
    have he : pt2 H V + pt2 (X - H) (Y - V) = pt2 X Y := by rw [apCell_pt2_add]; congr 1 <;> ring
    rw [← he]
    exact (map_add_le_add μ.val _ _).trans (add_le_add le_rfl
      ((apCell_norm_le μ (X - H) (Y - V)).trans (by
        dsimp only [A, B] at hA hB ⊢
        simpa only [mul_one] using add_le_add (mul_le_mul_of_nonneg_left hr.1 hA)
          (mul_le_mul_of_nonneg_left hr.2 hB))))
  have hlin : (H - X) * slopeCost μ c.slope + b * ((V - Y) - c.slope * (H - X)) ≤ A + 13 / 2 * B :=
    by
    have hx : |H - X| ≤ 1 := (abs_sub_comm _ _).trans_le hr.1
    have hy : |V - Y| ≤ 1 := (abs_sub_comm _ _).trans_le hr.2
    have hres : |(V - Y) - c.slope * (H - X)| ≤ 5 / 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      linarith only [hy, mul_le_mul ht hx (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    have h₁ : (H - X) * slopeCost μ c.slope ≤ 1 * (A + 3 / 2 * B) :=
      (le_abs_self ((H - X) * slopeCost μ c.slope)).trans
      (by rw [abs_mul]; exact mul_le_mul hx hg (abs_nonneg _) zero_le_one)
    have h₂ : b * ((V - Y) - c.slope * (H - X)) ≤ (2 * B) * (5 / 2) :=
      (le_abs_self (b * ((V - Y) - c.slope * (H - X)))).trans
      (by rw [abs_mul]; exact mul_le_mul hbr hres (abs_nonneg _) (by positivity))
    linarith only [h₁, h₂]
  have hshape := aperture_reduced_eq_shape_add c μ b x y (μ.val (point y - point x))
  rw [sub_self, zero_div, add_zero] at hshape
  change c.shape μ b (c.coords μ y - c.coords μ x) ≤ _
  rw [← hshape, ApertureChart.reduced, aperture_point_sub, ApertureChart.linear,
    ApertureChart.shape, ← add_div]
  rw [Prod.fst_sub, Prod.snd_sub, mul_assoc c.slope]
  change (μ.val (pt2 X Y) - (X * slopeCost μ c.slope + b * (Y - c.slope * X))) / c.Q ≤
    ((μ.val (pt2 H V) - (H * slopeCost μ c.slope + b * c.width μ * (z'.2 - z.2))) +
      (2 * A + 8 * B)) / c.Q
  apply (div_le_div_iff_of_pos_right c.Q_pos).2
  have he : V - c.slope * H = c.width μ * (z'.2 - z.2) := by dsimp [V]; ring
  rw [mul_assoc b, ← he]
  nlinarith only [hn, hlin, hB]

private theorem apCell_pair_small {R Y : ℝ} (hR : 0 < R) (hR₁ : R ≤ 1) (hY : 0 ≤ Y) (hYR : Y ≤ R) :
    aperturePairFactor R Y + (3 : ℝ) ^ ((3 : ℝ) / 5) * R ^ ((1 : ℝ) / 3) *
      max 1 (R ^ ((7 : ℝ) / 40)) ≤ 6 * R ^ ((1 : ℝ) / 3) := by
  have hmax (p : ℝ) (hp : 0 ≤ p) : max 1 (R ^ p) = 1 :=
    max_eq_left (by simpa only [Real.one_rpow] using Real.rpow_le_rpow hR.le hR₁ hp)
  have h₁ := Real.rpow_le_rpow_of_exponent_ge hR hR₁ (by norm_num : (1 / 3 : ℝ) ≤ 8 / 15)
  have h₂ : R ^ (-(1 : ℝ) / 15) * Y ^ ((3 : ℝ) / 5) ≤ R ^ ((8 : ℝ) / 15) := calc
    _ ≤ R ^ (-(1 : ℝ) / 15) * R ^ ((3 : ℝ) / 5) := by gcongr
    _ = _ := by rw [← Real.rpow_add hR]; norm_num
  have h₃ : (3 : ℝ) ^ ((3 : ℝ) / 5) ≤ 3 := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) / 5 ≤ 1))
  have h₄ := mul_le_mul_of_nonneg_right h₃ (Real.rpow_nonneg hR.le (1 / 3 : ℝ))
  unfold aperturePairFactor
  rw [hmax _ (by norm_num), hmax _ (by norm_num), abs_of_nonneg hY]
  simp only [mul_one]
  linarith only [h₁, h₂, h₄]

private theorem apCell_rounded_chord (c : ApertureChart) (μ : PtNorm 1)
    (ht : |c.slope| ≤ 3 / 2) (hu : c.widthSlope μ ≤ 1 / 4) {l Y : ℝ} (hl : 0 < l)
    (hnl : 32 ≤ c.length * l) (hY : 0 ≤ Y) (hYl : Y ≤ l / 16) (z z' : ℝ × ℝ)
    (hz₁ : l / 3 ≤ z'.1 - z.1) (hz₂ : z'.1 - z.1 ≤ 2 * l / 3) (hz₃ : |z'.2 - z.2| ≤ Y) :
    let x := c.anchor μ z
    let y := c.anchor μ z'
    let R := (c.coords μ y - c.coords μ x).1
    x.1 < y.1 ∧ |(vtxY y : ℝ) - vtxY x| ≤ 2 * ((y.1 : ℝ) - x.1) ∧
      l / 4 ≤ R ∧ R ≤ l ∧
      |(vtxY y : ℝ) - vtxY x - c.slope * ((y.1 : ℝ) - x.1)| ≤ c.width μ * Y + 3 := by
  dsimp only
  let x := c.anchor μ z
  let y := c.anchor μ z'
  let X := (y.1 : ℝ) - x.1
  let V := (vtxY y : ℝ) - vtxY x
  let H := c.length * (z'.1 - z.1)
  let W := c.width μ
  have hn := c.length_pos
  have hw := (c.width_pos μ).le
  have hr : |X - H| ≤ 1 ∧ |V - (c.slope * H + W * (z'.2 - z.2))| ≤ 1 :=
    apCell_chord_errors c μ z z'
  have hlow : c.length * l / 4 ≤ X := by
    linarith only [(abs_le.mp hr.1).1, hnl, mul_le_mul_of_nonneg_left hz₁ hn.le]
  have hhigh : X ≤ c.length * l := by
    linarith only [(abs_le.mp hr.1).2, hnl, mul_le_mul_of_nonneg_left hz₂ hn.le]
  have hX : 0 < X := (by positivity : 0 < c.length * l / 4).trans_le hlow
  have hres : |V - c.slope * X| ≤ W * Y + 3 := by
    rw [show V - c.slope * X = (V - (c.slope * H + W * (z'.2 - z.2))) +
      (W * (z'.2 - z.2) + c.slope * (H - X)) by ring]
    have hDiff : |H - X| ≤ 1 := (abs_sub_comm _ _).trans_le hr.1
    have hh := mul_le_mul ht hDiff (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have hLast := abs_add_le (W * (z'.2 - z.2)) (c.slope * (H - X))
    rw [abs_mul, abs_mul, abs_of_nonneg hw] at hLast
    linarith only [abs_add_le (V - (c.slope * H + W * (z'.2 - z.2)))
      (W * (z'.2 - z.2) + c.slope * (H - X)), hLast, hr.2, hh,
      mul_le_mul_of_nonneg_left hz₃ hw]
  have hWY : W * Y ≤ c.length * l / 64 := calc
    _ ≤ (c.length * (1 / 4)) * (l / 16) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hu hn.le) hYl hY (by positivity)
    _ = _ := by ring
  have hV : |V| ≤ 2 * X := by
    calc
      _ ≤ |V - c.slope * X| + |c.slope * X| := by
        simpa only [sub_add_cancel] using abs_add_le (V - c.slope * X) (c.slope * X)
      _ ≤ _ := by
        rw [abs_mul, abs_of_pos hX]
        linarith only [hres, hWY, mul_le_mul_of_nonneg_right ht hX.le, hlow, hnl]
  refine ⟨?_, hV, ?_, ?_, hres⟩
  · have hh : (x.1 : ℝ) < y.1 := sub_pos.mp hX
    exact_mod_cast hh
  · rw [aperture_coords_sub_fst, le_div_iff₀ hn]
    linarith only [hlow]
  · rw [aperture_coords_sub_fst, div_le_iff₀ hn, mul_comm l]
    exact hhigh

private theorem apCell_cutoff (c : ApertureChart) {a : ℝ} (hla : 32 ≤ c.length * a) :
    ∃ k : ℕ, 32 ≤ c.length * apCellScale a k ∧ c.length * apCellScale a k < 64 := by
  have hlim : Tendsto (fun k : ℕ => c.length * apCellScale a k) atTop (𝓝 0) := by
    simpa only [apCellScale, ← mul_assoc, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (c.length * a)
  have he : ∃ k : ℕ, c.length * apCellScale a k < 64 :=
    (hlim.eventually (gt_mem_nhds (by norm_num))).exists
  classical
  refine ⟨Nat.find he, ?_, Nat.find_spec he⟩
  cases h : Nat.find he with
  | zero => simpa only [apCellScale, pow_zero, mul_one] using hla
  | succ k =>
    have hh : k < Nat.find he := by omega
    have hbound := le_of_not_gt (Nat.find_min he hh)
    rw [apCellScale_succ]
    linarith only [hbound]

private theorem apCell_terminal_distance (c : ApertureChart) (μ : PtNorm 1) {l θ : ℝ}
    (hl : 0 < l) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1 / 4)
    (ht : |c.slope| ≤ 3 / 2) (hu : c.widthSlope μ ≤ 1 / 4) (hnl : c.length * l ≤ 64)
    (z : ℝ × ℝ) (e : Bool) (x : Vertex 1)
    (hx : |(c.coords μ x).1 - z.1| ≤ θ * l / 2)
    (hy : |(c.coords μ x).2 - z.2| ≤ θ * l / 2) :
    let y := c.anchor μ (z.1 - apCellSign e * l, z.2)
    |(x.1 : ℝ) - y.1| ≤ 256 ∧ |(vtxY x : ℝ) - vtxY y| ≤ 256 := by
  let w := (z.1 - apCellSign e * l, z.2)
  let y := c.anchor μ w
  have hn := c.length_pos
  have hw := c.width_pos μ
  have hr := apCell_anchor_errors c μ w
  have hx' : |(c.coords μ x).1 - w.1| ≤ 9 * l / 8 := by
    change |(c.coords μ x).1 - (z.1 - apCellSign e * l)| ≤ _
    rw [show (c.coords μ x).1 - (z.1 - apCellSign e * l) =
      (c.coords μ x).1 - z.1 + apCellSign e * l by ring]
    have hh := abs_add_le ((c.coords μ x).1 - z.1) (apCellSign e * l)
    rw [abs_mul, apCellSign_abs, abs_of_pos hl, one_mul] at hh
    linarith only [hh, hx, mul_le_mul_of_nonneg_right hθ₁ hl.le]
  have htX : |(x.1 : ℝ) - c.length * w.1| ≤ 72 := by
    have he : (x.1 : ℝ) - c.length * w.1 = c.length * ((c.coords μ x).1 - w.1) := by
      change _ = c.length * ((x.1 : ℝ) / c.length - w.1)
      field_simp
    rw [he, abs_mul, abs_of_pos hn]
    linarith only [mul_le_mul_of_nonneg_left hx' hn.le, hnl]
  have hwY : c.width μ * (θ * l / 2) ≤ 2 := calc
    _ ≤ (c.length * (1 / 4)) * ((1 / 4) * l / 2) := mul_le_mul
      (mul_le_mul_of_nonneg_left hu hn.le) (by linarith only [mul_le_mul_of_nonneg_right hθ₁ hl.le])
      (by positivity) (by positivity)
    _ ≤ _ := by linarith only [hnl]
  have htY : |(vtxY x : ℝ) - (c.slope * c.length * w.1 + c.width μ * w.2)| ≤ 110 := by
    have he : (vtxY x : ℝ) - (c.slope * c.length * w.1 + c.width μ * w.2) =
        c.slope * ((x.1 : ℝ) - c.length * w.1) +
          c.width μ * ((c.coords μ x).2 - w.2) := by
      change _ = _ + c.width μ * (((vtxY x : ℝ) - c.slope * x.1) / c.width μ - w.2)
      field_simp
      ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hw]
    linarith only [mul_le_mul ht htX (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3 / 2),
      mul_le_mul_of_nonneg_left hy hw.le, hwY]
  change |(x.1 : ℝ) - y.1| ≤ _ ∧ |(vtxY x : ℝ) - vtxY y| ≤ _
  constructor
  · linarith only [abs_sub_le (x.1 : ℝ) (c.length * w.1) y.1, htX,
      (abs_sub_comm _ _).trans_le hr.1]
  · linarith only [abs_sub_le (vtxY x : ℝ) (c.slope * c.length * w.1 + c.width μ * w.2) (vtxY y),
      htY, (abs_sub_comm _ _).trans_le hr.2]

private abbrev ApCellOffset := Fin 513 × Fin 513
private def apCellOffset (x : Vertex 1) (p : ApCellOffset) : Vertex 1 :=
  vtx (x.1 + (p.1.val : ℤ) - 256) (vtxY x + (p.2.val : ℤ) - 256)
private theorem apCellOffset_distance (x : Vertex 1) (p : ApCellOffset) :
    |((apCellOffset x p).1 : ℝ) - x.1| ≤ 256 ∧
      |(vtxY (apCellOffset x p) : ℝ) - vtxY x| ≤ 256 := by
  have hp₁ := p.1.isLt
  have hp₂ := p.2.isLt
  have h₁ : |x.1 + (p.1.val : ℤ) - 256 - x.1| ≤ 256 := by rw [abs_le]; omega
  have h₂ : |vtxY x + (p.2.val : ℤ) - 256 - vtxY x| ≤ 256 := by rw [abs_le]; omega
  constructor
  · change |((x.1 + (p.1.val : ℤ) - 256 : ℤ) : ℝ) - x.1| ≤ 256
    exact_mod_cast h₁
  · change |((vtxY x + (p.2.val : ℤ) - 256 : ℤ) : ℝ) - vtxY x| ≤ 256
    exact_mod_cast h₂
private theorem apCellOffset_cover (x y : Vertex 1)
    (hx : |(y.1 : ℝ) - x.1| ≤ 256) (hy : |(vtxY y : ℝ) - vtxY x| ≤ 256) :
    ∃ p : ApCellOffset, apCellOffset x p = y := by
  have hi : |y.1 - x.1| ≤ 256 := by exact_mod_cast hx
  have hj : |vtxY y - vtxY x| ≤ 256 := by exact_mod_cast hy
  rw [abs_le] at hi hj
  let i := y.1 - x.1 + 256
  let j := vtxY y - vtxY x + 256
  have hi' : (i.toNat : ℤ) = i := Int.toNat_of_nonneg (by dsimp [i]; omega)
  have hj' : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by dsimp [j]; omega)
  refine ⟨(⟨i.toNat, by dsimp [i] at hi'; omega⟩, ⟨j.toNat, by dsimp [j] at hj'; omega⟩), ?_⟩
  apply Prod.ext
  · change x.1 + (i.toNat : ℤ) - 256 = y.1
    rw [hi']
    dsimp [i]
    omega
  · funext u
    have he : u = 0 := Subsingleton.elim _ _
    subst u
    change vtxY x + (j.toNat : ℤ) - 256 = vtxY y
    rw [hj']
    dsimp [j]
    omega

private theorem apCell_terminal_tail (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) :
    ∃ J L : ℝ, 0 < J ∧ 0 < L ∧ ∀ x y : Vertex 1,
      |(y.1 : ℝ) - x.1| ≤ 256 → |(vtxY y : ℝ) - vtxY x| ≤ 256 →
      ∀ v : ℝ, 1 ≤ v →
        P {ω | J * v < (passageTime ω x y : ℝ)} ≤ ENNReal.ofReal (L * Real.exp (-v)) := by
  obtain ⟨L, κ, hL, hκ, htail⟩ := measure_walkCost_gt_le F hexp
  refine ⟨512 * L + 1 / κ, L, by positivity, hL, fun x y hx hy v hv => ?_⟩
  obtain ⟨γ, hγ, _⟩ := exists_coordinate_walk x y
  classical
  let p := γ.bypass
  have hp : p.IsTrail := γ.bypass_isPath.isTrail
  have hl : γ.length ≤ 512 := by
    have h₁ : |x.1 - y.1| ≤ 256 := by rw [abs_sub_comm]; exact_mod_cast hx
    have h₂ : |vtxY x - vtxY y| ≤ 256 := by rw [abs_sub_comm]; exact_mod_cast hy
    rw [Fin.sum_univ_one] at hγ
    change (γ.length : ℤ) = |x.1 - y.1| + |vtxY x - vtxY y| at hγ
    omega
  have hpl : (p.length : ℝ) ≤ 512 := by
    exact_mod_cast γ.length_bypass_le_length.trans hl
  have hv₀ := zero_le_one.trans hv
  have h := htail P hP p hp (v / κ) (div_nonneg hv₀ hκ.le)
  refine (measure_mono ?_).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro ω hω
    have hw : (passageTime ω x y : ℝ) ≤ (walkCost ω p : ℝ) := by
      exact_mod_cast passageTime_le_walkCost (ω := ω) p
    have hb := mul_le_mul_of_nonneg_left hpl hL.le
    have hb' := mul_le_mul_of_nonneg_left hv (show 0 ≤ 512 * L from by positivity)
    change (512 * L + 1 / κ) * v < (passageTime ω x y : ℝ) at hω
    change L * p.length + v / κ < (walkCost ω p : ℝ)
    rw [add_mul, one_div_mul_eq_div] at hω
    linarith only [hw, hb, hb', hω]
  · apply mul_le_mul_of_nonneg_left _ hL.le
    apply Real.exp_le_exp.mpr
    rw [mul_add, mul_div_cancel₀ _ hκ.ne']
    linarith only [mul_nonneg hκ.le (Nat.cast_nonneg p.length : 0 ≤ (p.length : ℝ))]
private theorem apCell_terminal_reduced (c : ApertureChart) (μ : PtNorm 1) {b : ℝ}
    (ht : |c.slope| ≤ 3 / 2) (hb : |b - c.secant μ| * c.width μ ≤ c.Q) (x y : Vertex 1)
    (hx : |(y.1 : ℝ) - x.1| ≤ 256) (hy : |(vtxY y : ℝ) - vtxY x| ≤ 256)
    {cost J v : ℝ} (hv : 1 ≤ v) (hc : cost ≤ J * v) :
    c.reduced μ b x y cost ≤
      (J + 256 * μ.val (pt2 1 0) + 1664 * μ.val (pt2 0 1)) * (v / c.Q) := by
  let A := μ.val (pt2 1 0)
  let B := μ.val (pt2 0 1)
  let X := (y.1 : ℝ) - x.1
  let Y := (vtxY y : ℝ) - vtxY x
  have hA : 0 ≤ A := apply_nonneg _ _
  have hB : 0 ≤ B := apply_nonneg _ _
  have hg : |slopeCost μ c.slope| ≤ A + 3 / 2 * B := by
    change |μ.val (pt2 1 c.slope)| ≤ _
    rw [abs_of_nonneg (apply_nonneg μ.val _)]
    have h := apCell_norm_le μ 1 c.slope
    rw [abs_one, mul_one] at h
    linarith only [h, mul_le_mul_of_nonneg_right ht hB]
  have hres : |Y - c.slope * X| ≤ 640 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    linarith only [hy, mul_le_mul ht hx (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have h₁ : -(X * slopeCost μ c.slope) ≤ 256 * (A + 3 / 2 * B) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hx hg (abs_nonneg _) (by norm_num)
  have h₂ : -(b * (Y - c.slope * X)) ≤ (2 * B) * 640 := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (apCell_b_bound c μ hb) hres (abs_nonneg _) (by positivity)
  unfold ApertureChart.reduced ApertureChart.linear
  rw [← mul_div_assoc]
  apply (div_le_div_iff_of_pos_right c.Q_pos).2
  change cost - (X * slopeCost μ c.slope + b * (Y - c.slope * X)) ≤ (J + 256 * A + 1664 * B) * v
  nlinarith only [hc, h₁, h₂,
    mul_le_mul_of_nonneg_left hv (show 0 ≤ 256 * A + 1664 * B from by positivity)]

private theorem apCell_absorb (c : ApertureChart) {x v l : ℝ} (hx : 0 < x) (hv : 0 ≤ v)
    (hl : 0 < l) (hnl : 1 ≤ c.length * l) (hQ : c.length ^ ((1 : ℝ) / 3) * x ≤ c.Q) :
    v / c.Q ≤ l ^ ((1 : ℝ) / 3) * apertureCellTail (v / x) := calc
  _ ≤ v / (c.length ^ ((1 : ℝ) / 3) * x) :=
    div_le_div_of_nonneg_left hv (mul_pos (Real.rpow_pos_of_pos c.length_pos _) hx) hQ
  _ ≤ v / x * (c.length * l) ^ ((1 : ℝ) / 3) / c.length ^ ((1 : ℝ) / 3) := by
    rw [div_mul_eq_div_div_swap]
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (div_nonneg hv hx.le) (Real.one_le_rpow hnl (by norm_num)))
      (Real.rpow_nonneg c.length_pos.le _)
  _ = l ^ ((1 : ℝ) / 3) * (v / x) := by
    rw [Real.mul_rpow c.length_pos.le hl.le]
    rw [show v / x * (c.length ^ ((1 : ℝ) / 3) * l ^ ((1 : ℝ) / 3)) =
      (l ^ ((1 : ℝ) / 3) * (v / x)) * c.length ^ ((1 : ℝ) / 3) by ac_rfl,
      mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos c.length_pos (1 / 3 : ℝ)).ne']
  _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

private def apCellLevelTail (v : ℝ) (k : ℕ) : ℝ := v + 4 * (k + 1)
private theorem apCellLevelTail_ge {v : ℝ} (hv : 1 ≤ v) (k : ℕ) : 1 ≤ apCellLevelTail v k := by
  unfold apCellLevelTail
  linarith only [hv, (Nat.cast_nonneg k : 0 ≤ (k : ℝ))]
private theorem apCell_level_probability (v : ℝ) (k : ℕ) :
    ENNReal.ofReal (Real.exp (-(apCellLevelTail v k))) ≤
      ENNReal.ofReal (Real.exp (-v)) * (1 / 8 : ℝ≥0∞) ^ (k + 1) := by
  have h : Real.exp (-4) ≤ 1 / 8 := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have h2 := Real.add_one_le_exp 1
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h4]
    linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith only [h2]) 4]
  have he : -(apCellLevelTail v k) = -v + ((k + 1 : ℕ) : ℝ) * (-4) := by
    unfold apCellLevelTail
    push_cast
    ring
  rw [he, Real.exp_add, Real.exp_natCast_mul, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  refine mul_le_mul le_rfl ?_ (by positivity) (by positivity)
  have hh : ENNReal.ofReal (1 / 8 : ℝ) = (1 / 8 : ℝ≥0∞) := by
    norm_num [ENNReal.ofReal_div_of_pos]
  rw [← hh, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Real.exp_nonneg _) h _)
private theorem apCell_level_union {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) (E : I → Set Ω) (k m : ℕ) (v L : ℝ) (hL : 0 ≤ L)
    (hcard : Fintype.card I ≤ m * 4 ^ (k + 1))
    (hE : ∀ i, P (E i) ≤ ENNReal.ofReal (L * Real.exp (-(apCellLevelTail v k)))) :
    P (⋃ i, E i) ≤ (m : ℝ≥0∞) * ENNReal.ofReal (L * Real.exp (-v)) * (1 / 2 : ℝ≥0∞) ^ (k + 1) := by
  classical
  have he : ∀ i, P (E i) ≤ ENNReal.ofReal (L * Real.exp (-v)) * (1 / 8 : ℝ≥0∞) ^ (k + 1) := by
    intro i
    refine (hE i).trans ?_
    rw [ENNReal.ofReal_mul hL, ENNReal.ofReal_mul hL, mul_assoc]
    exact mul_le_mul le_rfl (apCell_level_probability v k) (by positivity) (by positivity)
  calc
    _ ≤ ∑' i, P (E i) := measure_iUnion_le E
    _ ≤ _ := by
      rw [tsum_fintype]
      refine (Finset.sum_le_sum fun i _ => he i).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h : (Fintype.card I : ℝ≥0∞) ≤ (m : ℝ≥0∞) * (4 : ℝ≥0∞) ^ (k + 1) := by
        exact_mod_cast hcard
      refine (mul_le_mul h le_rfl (by positivity) (by positivity)).trans_eq ?_
      calc
        _ = (m : ℝ≥0∞) * ENNReal.ofReal (L * Real.exp (-v)) *
            ((4 : ℝ≥0∞) ^ (k + 1) * (1 / 8 : ℝ≥0∞) ^ (k + 1)) := by ac_rfl
        _ = _ := by
          have he : (4 : ℝ≥0∞) * (1 / 8) = 1 / 2 := by
            have hh := ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4) (q := (1 / 8 : ℝ))
            norm_num [ENNReal.ofReal_div_of_pos] at hh
            simpa only [one_div] using hh.symm
          rw [← mul_pow, he]

private theorem apCell_budget_sum :
    ∃ B : ℝ, 0 < B ∧ ∀ {a θ T : ℝ}, 0 < a → 0 ≤ θ → 0 ≤ T → ∀ N : ℕ,
      (∑ k ∈ Finset.range N, (θ * apCellScale a k +
        apCellScale a k ^ ((1 : ℝ) / 3) * (5 * (k + 1) * T))) ≤
        B * (θ * a + a ^ ((1 : ℝ) / 3) * T) := by
  let q := (1 / 2 : ℝ) ^ ((1 : ℝ) / 3)
  have hq : 0 ≤ q := by positivity
  have hq₁ : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hs : Summable (fun k : ℕ => ((k : ℝ) + 1) * q ^ k) := by
    simpa only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one] using
      summable_choose_mul_geometric_of_norm_lt_one 1 hq₁
  let H := ∑' k : ℕ, ((k : ℝ) + 1) * q ^ k
  have hH : 0 ≤ H := tsum_nonneg fun _ => by positivity
  refine ⟨2 + 5 * H, by linarith only [hH], fun {a θ T} ha hθ hT N => ?_⟩
  have hgeom : (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k) ≤ 2 := calc
    _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k :=
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).sum_le_tsum
        (Finset.range N) fun _ _ => by positivity
    _ = _ := tsum_geometric_two
  have hsum : (∑ k ∈ Finset.range N, ((k : ℝ) + 1) * q ^ k) ≤ H :=
    hs.sum_le_tsum (Finset.range N) fun _ _ => by positivity
  have he (k : ℕ) : apCellScale a k ^ ((1 : ℝ) / 3) = a ^ ((1 : ℝ) / 3) * q ^ k := by
    unfold apCellScale
    rw [Real.mul_rpow ha.le (by positivity), ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤
      1 / 2),
      mul_comm (k : ℝ), Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  simp only [he, Finset.sum_add_distrib]
  calc
    _ = (θ * a) * (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k) +
        (5 * a ^ ((1 : ℝ) / 3) * T) * (∑ k ∈ Finset.range N, ((k : ℝ) + 1) * q ^ k) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun k _ => by unfold apCellScale; ring
      · exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (θ * a) * 2 + (5 * a ^ ((1 : ℝ) / 3) * T) * H :=
      add_le_add (mul_le_mul_of_nonneg_left hgeom (by positivity))
        (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ ≤ _ := by nlinarith only [mul_nonneg hH (show 0 ≤ θ * a by positivity),
      show 0 ≤ a ^ ((1 : ℝ) / 3) * T by positivity]
private theorem apCell_level_tail_le {v x : ℝ} (hv : 1 ≤ v) (hx : 0 < x) (k : ℕ) :
    apertureCellTail (apCellLevelTail v k / x) ≤ 5 * ((k : ℝ) + 1) * apertureCellTail (v / x) := by
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have h₀ : 1 ≤ 5 * ((k : ℝ) + 1) := by linarith only [hk]
  have h₁ : apCellLevelTail v k / x ≤ (5 * ((k : ℝ) + 1)) * (v / x) := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hx.le
    unfold apCellLevelTail
    nlinarith only [mul_nonneg hk (sub_nonneg.mpr hv), hv]
  refine le_trans ?_ (apertureCellTail_mul_le h₀ (div_nonneg (by linarith only [hv]) hx.le))
  unfold apertureCellTail
  exact max_le_max (Real.rpow_le_rpow (div_nonneg (zero_le_one.trans (apCellLevelTail_ge hv k))
    hx.le)
    h₁ (by norm_num)) h₁

private theorem aperture_step_probability (P : Measure (Config 1)) (μ : PtNorm 1)
    (cj : ApertureChart) {a θ b v xj A D : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1 / 4) (hv : 1 ≤ v) (hxj : 0 < xj)
    (hA : 0 < A) (hD : 1 ≤ D)
    (hD' : 6 * A + 2 * μ.val (pt2 1 0) + 8 * μ.val (pt2 0 1) ≤ D)
    (htj : |cj.slope| ≤ 3 / 2) (huj : cj.widthSlope μ ≤ 1 / 4)
    (hQj : cj.length ^ ((1 : ℝ) / 3) * xj ≤ cj.Q)
    (hb : |b - cj.secant μ| * cj.width μ ≤ cj.Q)
    (hpair : ∀ (x y : Vertex 1), x.1 < y.1 →
      |(vtxY y : ℝ) - vtxY x| ≤ 2 * ((y.1 : ℝ) - x.1) →
      ∀ v Y E : ℝ, 1 ≤ v → 0 ≤ Y → 0 ≤ E →
      let R := (cj.coords μ y - cj.coords μ x).1
      |(vtxY y : ℝ) - vtxY x - cj.slope * ((y.1 : ℝ) - x.1)| ≤ cj.width μ * Y + E →
      P {ω | A * apertureCellTail (v / xj) *
        (aperturePairFactor R Y + E ^ (3 / 5 : ℝ) * R ^ (1 / 3 : ℝ) * max 1 (R ^ (7 / 40 : ℝ))) <
        |((passageTime ω x y : ℝ) - μ.val (point y - point x)) / cj.Q|} ≤
        ENNReal.ofReal (Real.exp (-v)))
    (z : ℝ × ℝ) (e : Bool) (k : ℕ) (p : Fin (k + 1) → ApCellBranch) :
    let W (k : ℕ) := apCellScale a k ^ ((1 : ℝ) / 3) * apertureCellTail (apCellLevelTail v k / xj)
    let G (k : ℕ) := D * (θ * apCellScale a k + W k)
    let n (e : Bool) (k : ℕ) (p : Fin k → ApCellBranch) := cj.anchor μ (apCellNode a θ z e k p)
    let cost (ω : Config 1) (x y : Vertex 1) := cj.reduced μ b x y (passageTime ω x y : ℝ)
    let forward (ω : Config 1) (e : Bool) (x y : Vertex 1) :=
      cost ω (apCellFirst e x y) (apCellLast e x y)
    let E (e : Bool) (k : ℕ) (p : Fin (k + 1) → ApCellBranch) : Set (Config 1) :=
      {ω | 32 ≤ cj.length * apCellScale a k ∧
        G k < forward ω e (n e k (Fin.init p)) (n e (k + 1) p)}
    P (E e k p) ≤ ENNReal.ofReal (Real.exp (-apCellLevelTail v k)) := by
  intro W G n cost forward E
  by_cases hcut : 32 ≤ cj.length * apCellScale a k
  · let l := apCellScale a k
    let z₀ := apCellNode a θ z e k (Fin.init p)
    let z₁ := apCellNode a θ z e (k + 1) p
    let left := apCellFirst e z₀ z₁
    let right := apCellLast e z₀ z₁
    let x := cj.anchor μ left
    let y := cj.anchor μ right
    let R := (cj.coords μ y - cj.coords μ x).1
    let Y := θ * l / 4
    have hl := apCellScale_pos ha k
    have hY : 0 ≤ Y := by dsimp [Y]; positivity
    have hYl : Y ≤ l / 16 := by
      dsimp [Y]
      linarith only [mul_le_mul_of_nonneg_right hθ₁ hl.le]
    obtain ⟨h₁, h₂, h₃⟩ := apCell_ideal_chord ha hθ.le hθ₁ z e k p
    change l / 3 ≤ (right - left).1 at h₁
    change |(right - left).2| ≤ Y at h₃
    obtain ⟨hxy, hs, hR, hRl, hres⟩ :=
      apCell_rounded_chord cj μ htj huj hl hcut hY hYl left right h₁ h₂ h₃
    have hRs : 0 < R := by linarith only [hl, hR]
    have hR₁ : R ≤ 1 := hRl.trans ((apCellScale_le ha.le k).trans ha₁)
    have hYR : Y ≤ R := by linarith only [hl, hYl, hR]
    have hvk := apCellLevelTail_ge hv k
    have hprob := hpair x y hxy hs (apCellLevelTail v k) Y 3 hvk hY (by norm_num) hres
    refine (measure_mono ?_).trans hprob
    intro ω hω
    by_contra hn
    let err := ((passageTime ω x y : ℝ) - μ.val (point y - point x)) / cj.Q
    have herr : err ≤ 6 * A * W k := by
      have h₀ := (le_abs_self err).trans (le_of_not_gt hn)
      have hle := (apCell_pair_small hRs hR₁ hY hYR).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hRs.le hRl (by norm_num)) (by norm_num))
      have h := mul_le_mul_of_nonneg_left hle
        (mul_nonneg hA.le (apertureCellTail_nonneg (div_nonneg (zero_le_one.trans hvk) hxj.le)))
      dsimp only [W]
      linarith only [h₀, h]
    have hshape := apCell_shape_round cj μ b htj hb left right
    have hsmall : cj.shape μ b (right - left) ≤ 2 * Y := by
      have hdt : 0 < (right - left).1 := by linarith only [hl, h₁]
      have hdy : |(right - left).2| ≤ (right - left).1 := by linarith only [h₃, h₁, hYl, hl]
      have he : right - left = ((right - left).1, (right - left).2) := rfl
      calc
        _ ≤ 2 * |(right - left).2| := he ▸ apCell_shape_small cj μ hb hdt hdy
        _ ≤ _ := by linarith only [h₃]
    have hW : 1 / cj.Q ≤ W k :=
      (div_le_div_of_nonneg_right hvk cj.Q_pos.le).trans (apCell_absorb cj hxj
        (zero_le_one.trans hvk) hl (by linarith only [hcut]) hQj)
    have hround := mul_le_mul_of_nonneg_left hW
      (show 0 ≤ 2 * μ.val (pt2 1 0) + 8 * μ.val (pt2 0 1) by positivity)
    rw [mul_one_div] at hround
    have he : forward ω e (n e k (Fin.init p)) (n e (k + 1) p) = cost ω x y := by
      cases e <;> rfl
    have hω' : G k < cost ω x y := he ▸ hω.2
    dsimp only [cost] at hω'
    rw [aperture_reduced_eq_shape_add] at hω'
    change G k < cj.shape μ b (cj.coords μ y - cj.coords μ x) + err at hω'
    have hW₀ : 0 ≤ W k := (div_nonneg zero_le_one cj.Q_pos.le).trans hW
    have hθl : 0 ≤ θ * l := by positivity
    dsimp only [Y] at hsmall
    change cj.shape μ b (cj.coords μ y - cj.coords μ x) ≤ _ at hshape
    have htotal : cj.shape μ b (cj.coords μ y - cj.coords μ x) + err ≤
        θ * l + (6 * A + 2 * μ.val (pt2 1 0) + 8 * μ.val (pt2 0 1)) * W k := by
      linarith only [herr, hshape, hsmall, hround, hθl]
    have hbound : θ * l + (6 * A + 2 * μ.val (pt2 1 0) + 8 * μ.val (pt2 0 1)) * W k ≤ G k := by
      change _ ≤ D * (θ * l + W k)
      rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left hθl hD) (mul_le_mul_of_nonneg_right hD' hW₀)
    exact (not_lt_of_ge (htotal.trans hbound)) hω'
  · have he : E e k p = ∅ := by ext ω; simp [E, hcut]
    rw [he, measure_empty]
    exact bot_le

/-- Dyadic connectors in either orientation, uniform over the translated physical anchors.
A reflected right connector is traversed from x to the later anchor. -/
theorem exists_measure_aperture_connect_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (t₀ : ℝ) (ht₀ : |t₀| ≤ 1) (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ)
    (hδ₁ : δ ≤ 1) (hr : 0 < r) (hG : ∀ v : ℝ, |v| ≤ r → d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) -
    slopeCost μ t₀ - b₀ * v ∧ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ))
    : ∃ C θ₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ ∀ (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j)
    (a θ : ℝ), 0 < a → a ≤ 1 → 0 < θ → θ ≤ θ₀ → ∀ᶠ j in atTop, ∀ (z : ℝ × ℝ) (v b : ℝ), 1 ≤ v →
        let c := S.chart hQ j
        |b - c.secant μ| * c.width μ ≤ c.Q →
        let x₀ := c.anchor μ (z.1 - a, z.2)
        let x₁ := c.anchor μ (z.1 + a, z.2)
        P {ω | ∃ x ∈ c.cell μ z (θ * a),
          C * (θ * a + a ^ ((1 : ℝ) / 3) * apertureCellTail (v / S.x j)) <
            max (c.reduced μ b x₀ x (passageTime ω x₀ x : ℝ))
                (c.reduced μ b x x₁ (passageTime ω x x₁ : ℝ))} ≤
          ENNReal.ofReal (C * Real.exp (-v)) := by
  obtain ⟨A, hA, hpair⟩ := exists_measure_aperture_pair_residual_le F hexp hzero P hP μ hμ t₀ ht₀
      d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  obtain ⟨_, _, hsize⟩ :=
    apertureRecord_sizes_of_bounds F hexp hzero P hP μ hμ t₀ ht₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  obtain ⟨J, L, hJ, hL, hterminal⟩ := apCell_terminal_tail F hexp P hP
  obtain ⟨B, hB, hbudget⟩ := apCell_budget_sum
  let M := (513 : ℕ) * 513
  let D := 1 + 6 * A + J + 258 * μ.val (pt2 1 0) + 1672 * μ.val (pt2 0 1)
  have hμ₁ : 0 ≤ μ.val (pt2 1 0) := apply_nonneg _ _
  have hμ₂ : 0 ≤ μ.val (pt2 0 1) := apply_nonneg _ _
  have hD : 1 ≤ D := by dsimp [D]; linarith only [hA, hJ, hμ₁, hμ₂]
  let C := D * B + 2 * (1 + M * L)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, 1 / 4, hC, by norm_num, fun S hQ a θ ha ha₁ hθ hθ₁ => ?_⟩
  let c := S.chart hQ
  obtain ⟨_, _, ht, _, _, hu, _⟩ := hsize S hQ
  have hte : ∀ᶠ j in atTop, |(c j).slope| ≤ 3 / 2 := by
    filter_upwards [Metric.tendsto_nhds.mp ht (1 / 2) (by norm_num)] with j hj
    rw [Real.dist_eq] at hj
    have hh := abs_sub_le (c j).slope t₀ 0
    rw [sub_zero, sub_zero] at hh
    linarith only [hh, ht₀, hj]
  have hue : ∀ᶠ j in atTop, (c j).widthSlope μ ≤ 1 / 4 :=
    ((tendsto_order.1 hu).2 (1 / 4) (by norm_num)).mono fun _ h => h.le
  have hne : ∀ᶠ j in atTop, 32 ≤ (c j).length * a := by
    have hn : Tendsto (fun j => (c j).length) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp S.strictMono.tendsto_atTop
    filter_upwards [hn.eventually_ge_atTop (32 / a)] with j hj
    exact (div_le_iff₀ ha).mp hj
  have hAe : ∀ᶠ j in atTop, 1 ≤ apertureA P μ t₀ (S.n j) := S.tendsto.eventually_ge_atTop 1
  filter_upwards [hpair S hQ, hte, hue, hne, hAe] with j hj htj huj hnj hArec
  intro z v b hv
  dsimp only
  intro hb
  let cj := c j
  let xj := S.x j
  have hxj : 0 < xj := zero_lt_one.trans_le (S.one_le_x j)
  have hQj : cj.length ^ ((1 : ℝ) / 3) * xj ≤ cj.Q := by
    have hz : xj ≤ S.z j := le_mul_of_one_le_left hxj.le hArec
    refine (mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg cj.length_pos.le _)).trans ?_
    exact le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg cj.length_pos.le _) (Real.rpow_nonneg (abs_nonneg _) _))
      (Real.rpow_nonneg (hxj.le.trans hz) _))
  obtain ⟨K, hK, hK'⟩ := apCell_cutoff cj hnj
  let T := apertureCellTail (v / xj)
  have hT : 0 ≤ T := apertureCellTail_nonneg (div_nonneg (zero_le_one.trans hv) hxj.le)
  let W (k : ℕ) := apCellScale a k ^ ((1 : ℝ) / 3) * apertureCellTail (apCellLevelTail v k / xj)
  let G (k : ℕ) := D * (θ * apCellScale a k + W k)
  let U := D * B * (θ * a + a ^ ((1 : ℝ) / 3) * T)
  have hGsum : (∑ k ∈ Finset.range (K + 1), G k) ≤ U := by
    dsimp only [U, G]
    rw [← Finset.mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun k _ => ?_).trans
      (hbudget ha hθ.le hT (K + 1))) (zero_le_one.trans hD)
    dsimp only [W]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (apCell_level_tail_le hv hxj k)
      (Real.rpow_nonneg (apCellScale_pos ha k).le _))
  have hCbig : U ≤ C * (θ * a + a ^ ((1 : ℝ) / 3) * T) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp only [C]
    exact le_add_of_nonneg_right (by positivity)
  let n (e : Bool) (k : ℕ) (p : Fin k → ApCellBranch) := cj.anchor μ (apCellNode a θ z e k p)
  let root (e : Bool) := cj.anchor μ (z.1 - apCellSign e * a, z.2)
  let cost (ω : Config 1) (x y : Vertex 1) := cj.reduced μ b x y (passageTime ω x y : ℝ)
  let forward (ω : Config 1) (e : Bool) (x y : Vertex 1) :=
    cost ω (apCellFirst e x y) (apCellLast e x y)
  let E (e : Bool) (k : ℕ) (p : Fin (k + 1) → ApCellBranch) : Set (Config 1) := {ω | 32 ≤
    cj.length * apCellScale a k ∧ G k < forward ω e (n e k (Fin.init p)) (n e (k + 1) p)}
  let H (e : Bool) (i : (Fin K → ApCellBranch) × ApCellOffset) : Set (Config 1) :=
    {ω | J * apCellLevelTail v K < (passageTime ω (n e K i.1) (apCellOffset (n e K i.1) i.2) : ℝ)}
  have hD' : 6 * A + 2 * μ.val (pt2 1 0) + 8 * μ.val (pt2 0 1) ≤ D := by
    dsimp only [D]
    linarith only [hJ, hμ₁, hμ₂]
  have hstep (e : Bool) (k : ℕ) (p : Fin (k + 1) → ApCellBranch) :
      P (E e k p) ≤ ENNReal.ofReal (Real.exp (-apCellLevelTail v k)) :=
    aperture_step_probability P μ cj ha ha₁ hθ hθ₁ hv hxj hA hD hD' htj huj hQj hb hj z e k p
  have hlast (e : Bool) (i : (Fin K → ApCellBranch) × ApCellOffset) : P (H e i) ≤ ENNReal.ofReal
    (L * Real.exp (-(apCellLevelTail v K))) := hterminal _ _ (apCellOffset_distance _ _).1
    (apCellOffset_distance _ _).2 _ (apCellLevelTail_ge hv K)
  let Bad (e : Bool) := (⋃ k, ⋃ p, E e k p) ∪ ⋃ i, H e i
  have hBad (e : Bool) : P (Bad e) ≤ ENNReal.ofReal ((1 + M * L) * Real.exp (-v)) := by
    have hE (k : ℕ) : P (⋃ p, E e k p) ≤ ENNReal.ofReal (Real.exp (-v)) * (1 / 2 : ℝ≥0∞) ^ (k + 1)
    := by
      have hc : Fintype.card (Fin (k + 1) → ApCellBranch) ≤ 1 * 4 ^ (k + 1) := by
        simp [ApCellBranch, Fintype.card_prod]
      simpa only [Nat.cast_one, one_mul] using
        apCell_level_union P (E e k) k 1 v 1 zero_le_one hc (fun p => by
          simpa only [one_mul] using hstep e k p)
    have hEs : P (⋃ k, ⋃ p, E e k p) ≤ ENNReal.ofReal (Real.exp (-v)) := calc
      _ ≤ ∑' k, ENNReal.ofReal (Real.exp (-v)) * (1 / 2 : ℝ≥0∞) ^ (k + 1) :=
        (measure_iUnion_le _).trans (tsum_le_tsum hE)
      _ = _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one]
        have he : (1 / 2 : ℝ≥0∞) * (1 - 1 / 2)⁻¹ = 1 := by
          rw [show (1 - 1 / 2 : ℝ≥0∞) = 1 / 2 by
            rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) by norm_num
            [ENNReal.ofReal_div_of_pos]]
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            norm_num]
          exact ENNReal.mul_inv_cancel (by norm_num) (by finiteness)
        rw [he, mul_one]
    have hc : Fintype.card ((Fin K → ApCellBranch) × ApCellOffset) ≤ M * 4 ^ (K + 1) := by
      simp only [ApCellBranch, ApCellOffset, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin, M, pow_succ]
      norm_num
      nlinarith only [Nat.zero_le ((4 : ℕ) ^ K)]
    have hHs := apCell_level_union P (H e) K M v L hL.le hc (hlast e)
    have hpow : (1 / 2 : ℝ≥0∞) ^ (K + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hHs' := hHs.trans (mul_le_mul le_rfl hpow (by positivity) (by positivity))
    refine (measure_union_le _ _).trans ((add_le_add hEs hHs').trans_eq ?_)
    rw [mul_one, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg M),
      ← ENNReal.ofReal_add (Real.exp_nonneg _) (by positivity)]
    congr 1
    ring
  have hgood (ω : Config 1) (e : Bool) (hω : ω ∉ Bad e) (x : Vertex 1)
      (hx : x ∈ cj.cell μ z (θ * a)) : forward ω e (root e) x ≤ U := by
    have htri (u w y : Vertex 1) : forward ω e u y ≤ forward ω e u w + forward ω e w y := by
      cases e
      · simpa only [forward, apCellFirst, apCellLast, Bool.false_eq_true, ite_false, add_comm]
          using aperture_reduced_triangle cj μ b ω y w u
      · exact aperture_reduced_triangle cj μ b ω u w y
    have hchain : ∀ k ≤ K, ∀ p : Fin k → ApCellBranch,
        forward ω e (root e) (n e k p) ≤ ∑ i ∈ Finset.range k, G i := by
      intro k
      induction k with
      | zero =>
        intro _ p
        have he : n e 0 p = root e := by simp [n, root, apCellNode, apCellCenter, apCellScale]
        rw [he, Finset.range_zero, Finset.sum_empty]
        cases e <;> simp [forward, apCellFirst, apCellLast, cost, ApertureChart.reduced,
        ApertureChart.linear]
      | succ k ih =>
        intro hk p
        have hcut : 32 ≤ cj.length * apCellScale a k := hK.trans
          (mul_le_mul_of_nonneg_left (apCellScale_antitone ha.le (by omega)) cj.length_pos.le)
        have hstep' : forward ω e (n e k (Fin.init p)) (n e (k + 1) p) ≤ G k :=
          le_of_not_gt fun h => hω (Or.inl (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨p, hcut, h⟩⟩))
        rw [Finset.sum_range_succ]
        exact (htri _ _ _).trans (add_le_add (ih (by omega) (Fin.init p)) hstep')
    obtain ⟨p, hp₁, hp₂⟩ := apCellCenter_cover ha hθ.le z (cj.coords μ x) hx.1 hx.2 K
    have hd := apCell_terminal_distance cj μ (apCellScale_pos ha K) hθ.le hθ₁ htj huj hK'.le
      (apCellCenter a θ z K p) e x hp₁ hp₂
    obtain ⟨q, hq⟩ := apCellOffset_cover (n e K p) x hd.1 hd.2
    have hraw : (passageTime ω (n e K p) x : ℝ) ≤ J * apCellLevelTail v K := by
      rw [← hq]
      exact le_of_not_gt fun h => hω (Or.inr (mem_iUnion.2 ⟨(p, q), h⟩))
    have hlast' : forward ω e (n e K p) x ≤ G K := by
      let Z := J + 256 * μ.val (pt2 1 0) + 1664 * μ.val (pt2 0 1)
      have hraw' : forward ω e (n e K p) x ≤ Z * (apCellLevelTail v K / cj.Q) := by
        cases e
        · apply apCell_terminal_reduced cj μ htj hb _ _ ((abs_sub_comm _ _).trans_le hd.1)
            ((abs_sub_comm _ _).trans_le hd.2) (apCellLevelTail_ge hv K)
          rwa [passageTime_symm]
        · exact apCell_terminal_reduced cj μ htj hb _ _ hd.1 hd.2 (apCellLevelTail_ge hv K) hraw
      have hw : apCellLevelTail v K / cj.Q ≤ W K :=
        apCell_absorb cj hxj (zero_le_one.trans (apCellLevelTail_ge hv K))
          (apCellScale_pos ha K) (by linarith only [hK]) hQj
      have hZD : Z ≤ D := by dsimp [Z, D]; linarith only [hA, hμ₁, hμ₂]
      exact hraw'.trans ((mul_le_mul hZD hw (div_nonneg
        (zero_le_one.trans (apCellLevelTail_ge hv K)) cj.Q_pos.le) (zero_le_one.trans hD)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
          (mul_nonneg hθ.le (apCellScale_pos ha K).le)) (zero_le_one.trans hD)))
    refine (htri _ _ _).trans ((add_le_add (hchain K le_rfl p) hlast').trans ?_)
    rwa [← Finset.sum_range_succ]
  refine (measure_mono (t := Bad true ∪ Bad false) ?_).trans ?_
  · rintro ω ⟨x, hx, hbad⟩
    by_contra hn
    have h₀ := hgood ω true (fun he => hn (Or.inl he)) x hx
    have h₁ := hgood ω false (fun he => hn (Or.inr he)) x hx
    have he := max_le (h₀.trans hCbig) (h₁.trans hCbig)
    apply not_lt_of_ge _ hbad
    simpa only [root, forward, apCellFirst, apCellLast, apCellSign, ite_true, ite_false,
      Bool.false_eq_true, one_mul, neg_mul, sub_neg_eq_add, cost] using he
  · refine (measure_union_le _ _).trans ((add_le_add (hBad true) (hBad false)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [C]
    nlinarith only [mul_nonneg (mul_nonneg (zero_le_one.trans hD) hB.le) (Real.exp_nonneg (-v))]

end FPPLattice

/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Bellman's lost-in-a-forest problem — the 80-80-20 triangle

A hiker knows the map of the forest but neither where they stand nor which
way they face. They follow a fixed plan, a path `γ` starting at `0`, laid
from an unknown start `p` turned by an unknown unit complex `u`. The plan
escapes when, for every start and every heading, it reaches the edge.

Forest: base `[-1/2, 1/2]` on the real axis, apex `i·h`, `h = tan 80° / 2`,
written as the triangle `0 ≤ y`, `2h|x| + y ≤ h`; the hiker is still lost
while strictly inside.

Gibbs' conjecture: the shortest plan that always escapes has length `2`
(one unit, a 120° turn, one more unit).
-/

@[expose] public section


open Complex Real

noncomputable section

namespace BellmanForest

/-- Height of the forest: unit base, base angles of 80°. -/
def height : ℝ := Real.tan (80 * π / 180) / 2

/-- The forest, edge included. -/
def forest : Set ℂ := {z | 0 ≤ z.im ∧ 2 * height * |z.re| + z.im ≤ height}

/-- Strictly inside the forest: the hiker has not reached the edge yet. -/
def openForest : Set ℂ := {z | 0 < z.im ∧ 2 * height * |z.re| + z.im < height}

/-- Walking `γ` on `[0, L]` from start `p` with heading `u` always reaches the
edge. -/
def Escapes (γ : ℝ → ℂ) (L : ℝ) : Prop :=
  ∀ p ∈ forest, ∀ u : ℂ, ‖u‖ = 1 →
    ∃ t ∈ Set.Icc 0 L, p + u * γ t ∉ openForest

/-- Some plan of length at most `L` always escapes: a 1-Lipschitz path walked
for time `L` has length at most `L`. -/
def EscapeLength (L : ℝ) : Prop :=
  ∃ γ : ℝ → ℂ, LipschitzWith 1 γ ∧ γ 0 = 0 ∧ Escapes γ L

/-- Length of the shortest plan that always escapes. -/
def bellmanConstant : ℝ := sInf {L | 0 ≤ L ∧ EscapeLength L}

/-! ## Gibbs' path -/

/-- Heading after the 120° left turn. -/
def turn : ℂ := Complex.exp (↑(2 * π / 3) * I)

/-- Rotation by 60°: Gibbs' path ends at `sixth`, one unit from both its
start and its corner. -/
def sixth : ℂ := Complex.exp (↑(π / 3) * I)

/-- Time spent on a unit leg starting at time `0`, after walking for `t`. -/
def leg (t : ℝ) : ℝ := max 0 (min 1 t)

/-- One unit along the real axis, then one unit along `turn`. -/
def gibbsPath (t : ℝ) : ℂ := (leg t : ℂ) + (leg (t - 1) : ℂ) * turn

theorem leg_mono : Monotone leg := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

/-- Both legs together never advance faster than time. -/
theorem legs_le {x y : ℝ} (h : x ≤ y) :
    (leg y - leg x) + (leg (y - 1) - leg (x - 1)) ≤ y - x := by
  unfold leg
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem norm_turn : ‖turn‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem gibbsPath_dist_le {x y : ℝ} (h : x ≤ y) :
    dist (gibbsPath x) (gibbsPath y) ≤ dist x y := by
  have first := leg_mono h
  have second := leg_mono (sub_le_sub_right h 1)
  rw [dist_comm, Complex.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)]
  calc ‖gibbsPath y - gibbsPath x‖
      = ‖((leg y - leg x : ℝ) : ℂ) + ((leg (y - 1) - leg (x - 1) : ℝ) : ℂ) * turn‖ := by
        unfold gibbsPath; push_cast; ring_nf
    _ ≤ ‖((leg y - leg x : ℝ) : ℂ)‖ + ‖((leg (y - 1) - leg (x - 1) : ℝ) : ℂ) * turn‖ :=
        norm_add_le _ _
    _ = (leg y - leg x) + (leg (y - 1) - leg (x - 1)) := by
        rw [norm_mul, norm_turn, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
    _ ≤ y - x := legs_le h
    _ = -(x - y) := by ring

theorem gibbsPath_lipschitz : LipschitzWith 1 gibbsPath := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  rcases le_total x y with h | h
  · exact gibbsPath_dist_le h
  · rw [dist_comm, dist_comm x]
    exact gibbsPath_dist_le h

theorem one_add_turn : 1 + turn = sixth := by
  have third : 2 * π / 3 = π - π / 3 := by ring
  apply Complex.ext
  · rw [Complex.add_re, Complex.one_re, turn, sixth, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_re, third, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  · rw [Complex.add_im, Complex.one_im, turn, sixth, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_im, third, Real.sin_pi_sub, zero_add]

theorem gibbsPath_zero : gibbsPath 0 = 0 := by simp [gibbsPath, leg]

theorem gibbsPath_one : gibbsPath 1 = 1 := by simp [gibbsPath, leg]

theorem gibbsPath_two : gibbsPath 2 = sixth := by
  rw [← one_add_turn]
  norm_num [gibbsPath, leg]

/-! ## No unit equilateral triangle fits strictly inside

Orientation `φ` of the triangle `p, p + u, p + u·sixth` (`u = e^{iφ}`): on each
of ten arcs, one positive combination of the nine "strictly inside"
inequalities (base for one vertex, each long side for one vertex) cancels `p`
and leaves `A cos φ + B sin φ < 2·height`. At both ends of the arc that form
equals `2·height` exactly, hence on the whole arc (`arc_lower_bound`):
contradiction. The exact values reduce to `cos 10°`, `sin 10°`, `√3`. -/

/-- cos 10°. -/
def cos10 : ℝ := Real.cos (π / 18)

/-- sin 10°. -/
def sin10 : ℝ := Real.sin (π / 18)

theorem sin10_pos : 0 < sin10 :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

theorem cos10_pos : 0 < cos10 :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem pythagoras : cos10 ^ 2 + sin10 ^ 2 = 1 := by
  unfold cos10 sin10
  rw [add_comm]
  exact Real.sin_sq_add_cos_sq _

theorem triple_cos : 4 * cos10 ^ 3 - 3 * cos10 = √3 / 2 := by
  unfold cos10
  rw [← Real.cos_three_mul, show 3 * (π / 18) = π / 6 by ring, Real.cos_pi_div_six]

theorem triple_sin : 3 * sin10 - 4 * sin10 ^ 3 = 1 / 2 := by
  unfold sin10
  rw [← Real.sin_three_mul, show 3 * (π / 18) = π / 6 by ring, Real.sin_pi_div_six]

/-- `height = cot 10° / 2`. -/
theorem two_height_mul : 2 * height * sin10 = cos10 := by
  have nonzero : Real.sin (π / 18) ≠ 0 := sin10_pos.ne'
  unfold height cos10 sin10
  rw [show 80 * π / 180 = π / 2 - π / 18 by ring, Real.tan_eq_sin_div_cos,
    Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  field_simp

theorem height_pos : 0 < height := by
  have := two_height_mul
  have := sin10_pos
  have := cos10_pos
  nlinarith

theorem two_height_nonneg : 0 ≤ 2 * height := by linarith [height_pos]

theorem cos_ninth : Real.cos (π / 9) = 2 * cos10 ^ 2 - 1 := by
  unfold cos10
  rw [show π / 9 = 2 * (π / 18) by ring, Real.cos_two_mul]

theorem sin_ninth : Real.sin (π / 9) = 2 * sin10 * cos10 := by
  unfold cos10 sin10
  rw [show π / 9 = 2 * (π / 18) by ring, Real.sin_two_mul]

theorem cos_two_thirds : Real.cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

theorem sin_two_thirds : Real.sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

theorem cos_four_thirds : Real.cos (4 * π / 3) = -1 / 2 := by
  rw [show 4 * π / 3 = π / 3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]
  norm_num

theorem sin_four_thirds : Real.sin (4 * π / 3) = -(√3 / 2) := by
  rw [show 4 * π / 3 = π / 3 + π by ring, Real.sin_add_pi, Real.sin_pi_div_three]

theorem sixth_re : sixth.re = 1 / 2 := by
  rw [sixth, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]

theorem sixth_im : sixth.im = √3 / 2 := by
  rw [sixth, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]

/-- A sinusoid at least `K ≥ 0` at both ends of an arc shorter than `π` is at
least `K` on the whole arc. -/
theorem arc_lower_bound {A B K θa θb φ : ℝ} (hK : 0 ≤ K) (ha : θa ≤ φ) (hb : φ ≤ θb)
    (hpos : 0 < θb - θa) (harc : θb - θa < π)
    (hKa : K ≤ A * Real.cos θa + B * Real.sin θa)
    (hKb : K ≤ A * Real.cos θb + B * Real.sin θb) :
    K ≤ A * Real.cos φ + B * Real.sin φ := by
  obtain ⟨x, hx, rfl⟩ : ∃ x, 0 ≤ x ∧ θb = φ + x := ⟨θb - φ, by linarith, by ring⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y, 0 ≤ y ∧ θa = φ - y := ⟨φ - θa, by linarith, by ring⟩
  have hsx : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith)
  have hsy : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy (by linarith)
  have hS : 0 < Real.sin (x + y) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsum : Real.sin (x + y) ≤ Real.sin x + Real.sin y := by
    rw [Real.sin_add]
    nlinarith [Real.cos_le_one x, Real.cos_le_one y]
  have key : (A * Real.cos φ + B * Real.sin φ) * Real.sin (x + y) =
      (A * Real.cos (φ - y) + B * Real.sin (φ - y)) * Real.sin x +
        (A * Real.cos (φ + x) + B * Real.sin (φ + x)) * Real.sin y := by
    simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add]
    ring
  nlinarith [mul_le_mul_of_nonneg_right hKa hsx, mul_le_mul_of_nonneg_right hKb hsy,
    mul_le_mul_of_nonneg_left hsum hK]

/-- The three linear inequalities saying `z` is strictly inside. -/
theorem inside_facts {z : ℂ} (hz : z ∈ openForest) :
    0 < z.im ∧ 2 * height * z.re + z.im < height ∧ -(2 * height * z.re) + z.im < height := by
  obtain ⟨him, hside⟩ := hz
  have nonneg : 0 ≤ 2 * height := by linarith [height_pos]
  have up := mul_le_mul_of_nonneg_left (le_abs_self z.re) nonneg
  have down := mul_le_mul_of_nonneg_left (neg_le_abs z.re) nonneg
  exact ⟨him, by linarith, by linarith⟩

/-! ### Exact values at the arc ends -/

-- Polynomial certificate generated with SymPy.
/-- Sector 0, ray -1·π/9. -/
theorem ray_0_a :
    (2*height) * Real.cos (-(π / 9)) +
      (-1) * Real.sin (-(π / 9)) = 2 * height := by
  apply mul_left_cancel₀ sin10_pos.ne'
  simp only [Real.cos_neg, Real.sin_neg, cos_ninth, sin_ninth]
  linear_combination (2*cos10^2 - 2) * two_height_mul
    + (0) * triple_cos
    + (2*cos10) * pythagoras
    + (0) * triple_sin

-- Polynomial certificate generated with SymPy.
/-- Sector 0, ray 0·π/9. -/
theorem ray_0_b :
    (2*height) * Real.cos (0) +
      (-1) * Real.sin (0) = 2 * height := by
  apply mul_left_cancel₀ sin10_pos.ne'
  simp only [Real.cos_zero, Real.sin_zero]
  linear_combination (0) * two_height_mul
    + (0) * triple_cos
    + (0) * pythagoras
    + (0) * triple_sin

-- Polynomial certificate generated with SymPy.
/-- Sector 1, ray 0·π/9. -/
theorem ray_1_a :
    (2*height) * Real.cos (0) +
      (1) * Real.sin (0) = 2 * height := by
  apply mul_left_cancel₀ sin10_pos.ne'
  simp only [Real.cos_zero, Real.sin_zero]
  linear_combination (0) * two_height_mul
    + (0) * triple_cos
    + (0) * pythagoras
    + (0) * triple_sin

-- Polynomial certificate generated with SymPy.
/-- Sector 1, ray 1·π/9. -/
theorem ray_1_b :
    (2*height) * Real.cos (π / 9) +
      (1) * Real.sin (π / 9) = 2 * height := by
  apply mul_left_cancel₀ sin10_pos.ne'
  simp only [cos_ninth, sin_ninth]
  linear_combination (2*cos10^2 - 2) * two_height_mul
    + (0) * triple_cos
    + (2*cos10) * pythagoras
    + (0) * triple_sin

-- Polynomial certificate generated with SymPy.
/-- Sector 2, ray 1·π/9. -/
theorem ray_2_a :
    (height + √3/2) * Real.cos (π / 9) +
      (height*√3 + 3/2) * Real.sin (π / 9) = 2 * height := by
  apply mul_left_cancel₀ sin10_pos.ne'
  simp only [cos_ninth, sin_ninth]
  linear_combination (cos10^2 + cos10*√3*sin10 - 3/2) * two_height_mul
    + (-4*cos10^2*sin10 + sin10) * triple_cos
    + (16*cos10^3*sin10 - 16*cos10*sin10^3 + cos10) * pythagoras
    + (-4*cos10*sin10^2 + cos10) * triple_sin

-- Polynomial certificate generated with SymPy.
/-- Sector 2, ray 5·π/9. -/
theorem ray_2_b :
    (height + √3/2) * Real.cos (2 * π / 3 - π / 9) +
      (height*√3 + 3/2) * Real.sin (2 * π / 3 - π / 9) = 2 * height := by
  apply mul_left_cancel₀ sin10_pos.ne'
  simp only [Real.cos_sub, Real.sin_sub, cos_two_thirds, sin_two_thirds, cos_ninth, sin_ninth]
  linear_combination (cos10^2*√3^2/2 - cos10^2/2 + cos10*√3*sin10 - √3^2/4 - 3/4) * two_height_mul
    + (-8*cos10^6 - 8*cos10^4*sin10^2 + 10*cos10^4 - cos10^3*√3 + 6*cos10^2*sin10^2 -
        4*cos10^2*sin10 - 3*cos10^2 - cos10*√3*sin10^2 + cos10*√3/2 + sin10) * triple_cos
    + (32*cos10^7 - 32*cos10^5 - 16*cos10^3*sin10^2 + 16*cos10^3*sin10 + 10*cos10^3 +
        16*cos10*sin10^4 - 16*cos10*sin10^3 - 8*cos10*sin10^2 + cos10/2) * pythagoras
    + (4*cos10*sin10^3 - 4*cos10*sin10^2 - 3*cos10*sin10 + cos10/2) * triple_sin

-- Polynomial certificate generated with SymPy.
/-- Sector 3, ray 5·π/9. -/
theorem ray_3_a :
    (-height + √3/2) * Real.cos (2 * π / 3 - π / 9) +
      (height*√3 + 1/2) * Real.sin (2 * π / 3 - π / 9) = 2 * height := by
  apply mul_left_cancel₀ sin10_pos.ne'
  simp only [Real.cos_sub, Real.sin_sub, cos_two_thirds, sin_two_thirds, cos_ninth, sin_ninth]
  linear_combination (cos10^2*√3^2/2 + cos10^2/2 - √3^2/4 - 5/4) * two_height_mul
    + (-8*cos10^6 - 8*cos10^4*sin10^2 + 10*cos10^4 - cos10^3*√3 + 6*cos10^2*sin10^2 - 3*cos10^2 -
        cos10*√3*sin10^2 + cos10*√3/2) * triple_cos
    + (32*cos10^7 - 32*cos10^5 - 16*cos10^3*sin10^2 + 10*cos10^3 + 16*cos10*sin10^4 -
        8*cos10*sin10^2 + 3*cos10/2) * pythagoras
    + (4*cos10*sin10^3 - 3*cos10*sin10 - cos10/2) * triple_sin

-- Polynomial certificate generated with SymPy.
/-- Sector 3, ray 6·π/9. -/
theorem ray_3_b :
    (-height + √3/2) * Real.cos (2 * π / 3) +
      (height*√3 + 1/2) * Real.sin (2 * π / 3) = 2 * height := by
  apply mul_left_cancel₀ sin10_pos.ne'
  simp only [cos_two_thirds, sin_two_thirds]
  linear_combination (√3^2/4 - 3/4) * two_height_mul
    + (-4*cos10^4 + 3*cos10^2 - cos10*√3/2) * triple_cos
    + (16*cos10^5 - 16*cos10^3*sin10^2 - 8*cos10^3 + 16*cos10*sin10^4 - 8*cos10*sin10^2 + cos10) *
        pythagoras
    + (4*cos10*sin10^3 - 3*cos10*sin10 - cos10/2) * triple_sin

-- Polynomial certificate generated with SymPy.
/-- Sector 4, ray 6·π/9. -/
theorem ray_4_a :
    (-height - √3/2) * Real.cos (2 * π / 3) +
      (height*√3 - 1/2) * Real.sin (2 * π / 3) = 2 * height := by
  apply mul_left_cancel₀ sin10_pos.ne'
  simp only [cos_two_thirds, sin_two_thirds]
  linear_combination (√3^2/4 - 3/4) * two_height_mul
    + (-4*cos10^4 + 3*cos10^2 - cos10*√3/2) * triple_cos
    + (16*cos10^5 - 16*cos10^3*sin10^2 - 8*cos10^3 + 16*cos10*sin10^4 - 8*cos10*sin10^2 + cos10) *
        pythagoras
    + (4*cos10*sin10^3 - 3*cos10*sin10 - cos10/2) * triple_sin

-- Polynomial certificate generated with SymPy.
/-- Sector 4, ray 7·π/9. -/
theorem ray_4_b :
    (-height - √3/2) * Real.cos (2 * π / 3 + π / 9) +
      (height*√3 - 1/2) * Real.sin (2 * π / 3 + π / 9) = 2 * height := by
  apply mul_left_cancel₀ sin10_pos.ne'
  simp only [Real.cos_add, Real.sin_add, cos_two_thirds, sin_two_thirds, cos_ninth, sin_ninth]
  linear_combination (cos10^2*√3^2/2 + cos10^2/2 - √3^2/4 - 5/4) * two_height_mul
    + (-8*cos10^6 - 8*cos10^4*sin10^2 + 10*cos10^4 - cos10^3*√3 + 6*cos10^2*sin10^2 - 3*cos10^2 -
        cos10*√3*sin10^2 + cos10*√3/2) * triple_cos
    + (32*cos10^7 - 32*cos10^5 - 16*cos10^3*sin10^2 + 10*cos10^3 + 16*cos10*sin10^4 -
        8*cos10*sin10^2 + 3*cos10/2) * pythagoras
    + (4*cos10*sin10^3 - 3*cos10*sin10 - cos10/2) * triple_sin

-- Polynomial certificate generated with SymPy.
/-- Sector 5, ray 7·π/9. -/
theorem ray_5_a :
    (-2*height - √3) * Real.cos (2 * π / 3 + π / 9) +
      (0) * Real.sin (2 * π / 3 + π / 9) = 2 * height := by
  apply mul_left_cancel₀ sin10_pos.ne'
  simp only [Real.cos_add, Real.sin_add, cos_two_thirds, sin_two_thirds, cos_ninth, sin_ninth]
  linear_combination (cos10^2 + cos10*√3*sin10 - 3/2) * two_height_mul
    + (-16*cos10^4*sin10^2 + 12*cos10^2*sin10^2 - 4*cos10^2*sin10 - 2*cos10*√3*sin10^2 + sin10) *
        triple_cos
    + (64*cos10^5*sin10^2 - 64*cos10^3*sin10^4 - 32*cos10^3*sin10^2 + 16*cos10^3*sin10 +
        64*cos10*sin10^6 - 32*cos10*sin10^4 - 16*cos10*sin10^3 + 4*cos10*sin10^2 + cos10) *
        pythagoras
    + (16*cos10*sin10^5 - 12*cos10*sin10^3 - 6*cos10*sin10^2 + cos10) * triple_sin

-- Polynomial certificate generated with SymPy.
/-- Sector 5, ray 11·π/9. -/
theorem ray_5_b :
    (-2*height - √3) * Real.cos (4 * π / 3 - π / 9) +
      (0) * Real.sin (4 * π / 3 - π / 9) = 2 * height := by
  apply mul_left_cancel₀ sin10_pos.ne'
  simp only [Real.cos_sub, Real.sin_sub, cos_four_thirds, sin_four_thirds, cos_ninth, sin_ninth]
  linear_combination (cos10^2 + cos10*√3*sin10 - 3/2) * two_height_mul
    + (-16*cos10^4*sin10^2 + 12*cos10^2*sin10^2 - 4*cos10^2*sin10 - 2*cos10*√3*sin10^2 + sin10) *
        triple_cos
    + (64*cos10^5*sin10^2 - 64*cos10^3*sin10^4 - 32*cos10^3*sin10^2 + 16*cos10^3*sin10 +
        64*cos10*sin10^6 - 32*cos10*sin10^4 - 16*cos10*sin10^3 + 4*cos10*sin10^2 + cos10) *
        pythagoras
    + (16*cos10*sin10^5 - 12*cos10*sin10^3 - 6*cos10*sin10^2 + cos10) * triple_sin

-- Polynomial certificate generated with SymPy.
/-- Sector 6, ray -11·π/9. -/
theorem ray_6_a :
    (-2*height - √3) * Real.cos (-(4 * π / 3) + π / 9) +
      (0) * Real.sin (-(4 * π / 3) + π / 9) = 2 * height := by
  apply mul_left_cancel₀ sin10_pos.ne'
  simp only [Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, cos_four_thirds,
      sin_four_thirds, cos_ninth, sin_ninth]
  linear_combination (cos10^2 + cos10*√3*sin10 - 3/2) * two_height_mul
    + (-16*cos10^4*sin10^2 + 12*cos10^2*sin10^2 - 4*cos10^2*sin10 - 2*cos10*√3*sin10^2 + sin10) *
        triple_cos
    + (64*cos10^5*sin10^2 - 64*cos10^3*sin10^4 - 32*cos10^3*sin10^2 + 16*cos10^3*sin10 +
        64*cos10*sin10^6 - 32*cos10*sin10^4 - 16*cos10*sin10^3 + 4*cos10*sin10^2 + cos10) *
        pythagoras
    + (16*cos10*sin10^5 - 12*cos10*sin10^3 - 6*cos10*sin10^2 + cos10) * triple_sin

-- Polynomial certificate generated with SymPy.
/-- Sector 6, ray -7·π/9. -/
theorem ray_6_b :
    (-2*height - √3) * Real.cos (-(2 * π / 3) - π / 9) +
      (0) * Real.sin (-(2 * π / 3) - π / 9) = 2 * height := by
  apply mul_left_cancel₀ sin10_pos.ne'
  simp only [Real.cos_sub, Real.sin_sub, Real.cos_neg, Real.sin_neg, cos_two_thirds,
      sin_two_thirds, cos_ninth, sin_ninth]
  linear_combination (cos10^2 + cos10*√3*sin10 - 3/2) * two_height_mul
    + (-16*cos10^4*sin10^2 + 12*cos10^2*sin10^2 - 4*cos10^2*sin10 - 2*cos10*√3*sin10^2 + sin10) *
        triple_cos
    + (64*cos10^5*sin10^2 - 64*cos10^3*sin10^4 - 32*cos10^3*sin10^2 + 16*cos10^3*sin10 +
        64*cos10*sin10^6 - 32*cos10*sin10^4 - 16*cos10*sin10^3 + 4*cos10*sin10^2 + cos10) *
        pythagoras
    + (16*cos10*sin10^5 - 12*cos10*sin10^3 - 6*cos10*sin10^2 + cos10) * triple_sin

-- Polynomial certificate generated with SymPy.
/-- Sector 7, ray -7·π/9. -/
theorem ray_7_a :
    (-height - √3/2) * Real.cos (-(2 * π / 3) - π / 9) +
      (-height*√3 + 1/2) * Real.sin (-(2 * π / 3) - π / 9) = 2 * height := by
  apply mul_left_cancel₀ sin10_pos.ne'
  simp only [Real.cos_sub, Real.sin_sub, Real.cos_neg, Real.sin_neg, cos_two_thirds,
      sin_two_thirds, cos_ninth, sin_ninth]
  linear_combination (cos10^2*√3^2/2 + cos10^2/2 - √3^2/4 - 5/4) * two_height_mul
    + (-8*cos10^6 - 8*cos10^4*sin10^2 + 10*cos10^4 - cos10^3*√3 + 6*cos10^2*sin10^2 - 3*cos10^2 -
        cos10*√3*sin10^2 + cos10*√3/2) * triple_cos
    + (32*cos10^7 - 32*cos10^5 - 16*cos10^3*sin10^2 + 10*cos10^3 + 16*cos10*sin10^4 -
        8*cos10*sin10^2 + 3*cos10/2) * pythagoras
    + (4*cos10*sin10^3 - 3*cos10*sin10 - cos10/2) * triple_sin

-- Polynomial certificate generated with SymPy.
/-- Sector 7, ray -6·π/9. -/
theorem ray_7_b :
    (-height - √3/2) * Real.cos (-(2 * π / 3)) +
      (-height*√3 + 1/2) * Real.sin (-(2 * π / 3)) = 2 * height := by
  apply mul_left_cancel₀ sin10_pos.ne'
  simp only [Real.cos_neg, Real.sin_neg, cos_two_thirds, sin_two_thirds]
  linear_combination (√3^2/4 - 3/4) * two_height_mul
    + (-4*cos10^4 + 3*cos10^2 - cos10*√3/2) * triple_cos
    + (16*cos10^5 - 16*cos10^3*sin10^2 - 8*cos10^3 + 16*cos10*sin10^4 - 8*cos10*sin10^2 + cos10) *
        pythagoras
    + (4*cos10*sin10^3 - 3*cos10*sin10 - cos10/2) * triple_sin

-- Polynomial certificate generated with SymPy.
/-- Sector 8, ray -6·π/9. -/
theorem ray_8_a :
    (-height + √3/2) * Real.cos (-(2 * π / 3)) +
      (-height*√3 - 1/2) * Real.sin (-(2 * π / 3)) = 2 * height := by
  apply mul_left_cancel₀ sin10_pos.ne'
  simp only [Real.cos_neg, Real.sin_neg, cos_two_thirds, sin_two_thirds]
  linear_combination (√3^2/4 - 3/4) * two_height_mul
    + (-4*cos10^4 + 3*cos10^2 - cos10*√3/2) * triple_cos
    + (16*cos10^5 - 16*cos10^3*sin10^2 - 8*cos10^3 + 16*cos10*sin10^4 - 8*cos10*sin10^2 + cos10) *
        pythagoras
    + (4*cos10*sin10^3 - 3*cos10*sin10 - cos10/2) * triple_sin

-- Polynomial certificate generated with SymPy.
/-- Sector 8, ray -5·π/9. -/
theorem ray_8_b :
    (-height + √3/2) * Real.cos (-(2 * π / 3) + π / 9) +
      (-height*√3 - 1/2) * Real.sin (-(2 * π / 3) + π / 9) = 2 * height := by
  apply mul_left_cancel₀ sin10_pos.ne'
  simp only [Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, cos_two_thirds,
      sin_two_thirds, cos_ninth, sin_ninth]
  linear_combination (cos10^2*√3^2/2 + cos10^2/2 - √3^2/4 - 5/4) * two_height_mul
    + (-8*cos10^6 - 8*cos10^4*sin10^2 + 10*cos10^4 - cos10^3*√3 + 6*cos10^2*sin10^2 - 3*cos10^2 -
        cos10*√3*sin10^2 + cos10*√3/2) * triple_cos
    + (32*cos10^7 - 32*cos10^5 - 16*cos10^3*sin10^2 + 10*cos10^3 + 16*cos10*sin10^4 -
        8*cos10*sin10^2 + 3*cos10/2) * pythagoras
    + (4*cos10*sin10^3 - 3*cos10*sin10 - cos10/2) * triple_sin

-- Polynomial certificate generated with SymPy.
/-- Sector 9, ray -5·π/9. -/
theorem ray_9_a :
    (height + √3/2) * Real.cos (-(2 * π / 3) + π / 9) +
      (-height*√3 - 3/2) * Real.sin (-(2 * π / 3) + π / 9) = 2 * height := by
  apply mul_left_cancel₀ sin10_pos.ne'
  simp only [Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, cos_two_thirds,
      sin_two_thirds, cos_ninth, sin_ninth]
  linear_combination (cos10^2*√3^2/2 - cos10^2/2 + cos10*√3*sin10 - √3^2/4 - 3/4) * two_height_mul
    + (-8*cos10^6 - 8*cos10^4*sin10^2 + 10*cos10^4 - cos10^3*√3 + 6*cos10^2*sin10^2 -
        4*cos10^2*sin10 - 3*cos10^2 - cos10*√3*sin10^2 + cos10*√3/2 + sin10) * triple_cos
    + (32*cos10^7 - 32*cos10^5 - 16*cos10^3*sin10^2 + 16*cos10^3*sin10 + 10*cos10^3 +
        16*cos10*sin10^4 - 16*cos10*sin10^3 - 8*cos10*sin10^2 + cos10/2) * pythagoras
    + (4*cos10*sin10^3 - 4*cos10*sin10^2 - 3*cos10*sin10 + cos10/2) * triple_sin

-- Polynomial certificate generated with SymPy.
/-- Sector 9, ray -1·π/9. -/
theorem ray_9_b :
    (height + √3/2) * Real.cos (-(π / 9)) +
      (-height*√3 - 3/2) * Real.sin (-(π / 9)) = 2 * height := by
  apply mul_left_cancel₀ sin10_pos.ne'
  simp only [Real.cos_neg, Real.sin_neg, cos_ninth, sin_ninth]
  linear_combination (cos10^2 + cos10*√3*sin10 - 3/2) * two_height_mul
    + (-4*cos10^2*sin10 + sin10) * triple_cos
    + (16*cos10^3*sin10 - 16*cos10*sin10^3 + cos10) * pythagoras
    + (-4*cos10*sin10^2 + cos10) * triple_sin

/-- Core geometric fact, tight at exactly 80°: no unit equilateral triangle
fits strictly inside the forest. Numerically, base angles of 80.0000002° let
one fit. Cases on the orientation `φ = arg u`, one per arc. -/
theorem no_unit_equilateral_inside (p u : ℂ) (hu : ‖u‖ = 1) :
    p ∉ openForest ∨ p + u ∉ openForest ∨ p + u * sixth ∉ openForest := by
  by_contra hall
  simp only [not_or, not_not] at hall
  obtain ⟨hp, hq, hr⟩ := hall
  have hne : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hre : u.re = Real.cos (Complex.arg u) := by rw [Complex.cos_arg hne, hu, div_one]
  have him : u.im = Real.sin (Complex.arg u) := by rw [Complex.sin_arg, hu, div_one]
  obtain ⟨p0, p1, p2⟩ := inside_facts hp
  obtain ⟨q0, q1, q2⟩ := inside_facts hq
  obtain ⟨r0, r1, r2⟩ := inside_facts hr
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, sixth_re, sixth_im,
    hre, him] at q0 q1 q2 r0 r1 r2
  have lower := Complex.neg_pi_lt_arg u
  have upper := Complex.arg_le_pi u
  have pi_pos := Real.pi_pos
  generalize Complex.arg u = φ at *
  rcases le_or_gt φ (-(2 * π / 3) - π / 9) with h0 | h0
  · have bound := arc_lower_bound (φ := φ)
      (A := -2*height - √3) (B := 0)
      (θa := -(4 * π / 3) + π / 9) (θb := -(2 * π / 3) - π / 9)
      two_height_nonneg (by linarith) (by linarith) (by linarith) (by linarith)
      ray_6_a.ge ray_6_b.ge
    linarith [bound]
  · rcases le_or_gt φ (-(2 * π / 3)) with h1 | h1
    · have bound := arc_lower_bound (φ := φ)
        (A := -height - √3/2) (B := -height*√3 + 1/2)
        (θa := -(2 * π / 3) - π / 9) (θb := -(2 * π / 3))
        two_height_nonneg (by linarith) (by linarith) (by linarith) (by linarith)
        ray_7_a.ge ray_7_b.ge
      linarith [bound]
    · rcases le_or_gt φ (-(2 * π / 3) + π / 9) with h2 | h2
      · have bound := arc_lower_bound (φ := φ)
          (A := -height + √3/2) (B := -height*√3 - 1/2)
          (θa := -(2 * π / 3)) (θb := -(2 * π / 3) + π / 9)
          two_height_nonneg (by linarith) (by linarith) (by linarith) (by linarith)
          ray_8_a.ge ray_8_b.ge
        linarith [bound]
      · rcases le_or_gt φ (-(π / 9)) with h3 | h3
        · have bound := arc_lower_bound (φ := φ)
            (A := height + √3/2) (B := -height*√3 - 3/2)
            (θa := -(2 * π / 3) + π / 9) (θb := -(π / 9))
            two_height_nonneg (by linarith) (by linarith) (by linarith) (by linarith)
            ray_9_a.ge ray_9_b.ge
          linarith [bound]
        · rcases le_or_gt φ (0) with h4 | h4
          · have bound := arc_lower_bound (φ := φ)
              (A := 2*height) (B := -1)
              (θa := -(π / 9)) (θb := 0)
              two_height_nonneg (by linarith) (by linarith) (by linarith) (by linarith)
              ray_0_a.ge ray_0_b.ge
            linarith [bound]
          · rcases le_or_gt φ (π / 9) with h5 | h5
            · have bound := arc_lower_bound (φ := φ)
                (A := 2*height) (B := 1)
                (θa := 0) (θb := π / 9)
                two_height_nonneg (by linarith) (by linarith) (by linarith) (by linarith)
                ray_1_a.ge ray_1_b.ge
              linarith [bound]
            · rcases le_or_gt φ (2 * π / 3 - π / 9) with h6 | h6
              · have bound := arc_lower_bound (φ := φ)
                  (A := height + √3/2) (B := height*√3 + 3/2)
                  (θa := π / 9) (θb := 2 * π / 3 - π / 9)
                  two_height_nonneg (by linarith) (by linarith) (by linarith) (by linarith)
                  ray_2_a.ge ray_2_b.ge
                linarith [bound]
              · rcases le_or_gt φ (2 * π / 3) with h7 | h7
                · have bound := arc_lower_bound (φ := φ)
                    (A := -height + √3/2) (B := height*√3 + 1/2)
                    (θa := 2 * π / 3 - π / 9) (θb := 2 * π / 3)
                    two_height_nonneg (by linarith) (by linarith) (by linarith) (by linarith)
                    ray_3_a.ge ray_3_b.ge
                  linarith [bound]
                · rcases le_or_gt φ (2 * π / 3 + π / 9) with h8 | h8
                  · have bound := arc_lower_bound (φ := φ)
                      (A := -height - √3/2) (B := height*√3 - 1/2)
                      (θa := 2 * π / 3) (θb := 2 * π / 3 + π / 9)
                      two_height_nonneg (by linarith) (by linarith) (by linarith) (by linarith)
                      ray_4_a.ge ray_4_b.ge
                    linarith [bound]
                  · have bound := arc_lower_bound (φ := φ)
                      (A := -2*height - √3) (B := 0)
                      (θa := 2 * π / 3 + π / 9) (θb := 4 * π / 3 - π / 9)
                      two_height_nonneg (by linarith) (by linarith) (by linarith) (by linarith)
                      ray_5_a.ge ray_5_b.ge
                    linarith [bound]

/-- Gibbs' path always escapes: its start, corner and end form a unit
equilateral triangle, which never fits strictly inside. -/
theorem gibbs_escapes : Escapes gibbsPath 2 := by
  intro p _ u hu
  rcases no_unit_equilateral_inside p u hu with outside | outside | outside
  · exact ⟨0, by norm_num, by rwa [gibbsPath_zero, mul_zero, add_zero]⟩
  · exact ⟨1, by norm_num, by rwa [gibbsPath_one, mul_one]⟩
  · exact ⟨2, by norm_num, by rwa [gibbsPath_two]⟩

theorem escapeLength_two : EscapeLength 2 :=
  ⟨gibbsPath, gibbsPath_lipschitz, gibbsPath_zero, gibbs_escapes⟩

theorem bellmanConstant_le_two : bellmanConstant ≤ 2 :=
  csInf_le ⟨0, fun _ hL => hL.1⟩ ⟨by norm_num, escapeLength_two⟩

end BellmanForest

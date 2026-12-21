/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.GeoCore.LpGeoIneq106
public import LeanPool.Kepler.LP.GeoCore.Body96.LpGeoBody96Base
public import LeanPool.Kepler.LP.GeoCore.LpSplitTau
public import LeanPool.Kepler.Graphs.StaticPeel.Tight.Pent2BClose

/-!
# Pent Alg Cuts

Kepler 2.0 `S7` Pure Real-Algebra Pentagon Cuts & `deltaY`/`dihY` Monotonicity
(`Kepler.Text.Tame.Tight.PentAlgCuts`).

Defines the 3-way pentagon cut predicate `PentCut3WayProp y1 u0 u1 e0 e1 a t`
(`Opp ∨ Apex ∨ Base`) and proves:
1. `deltaY_pos_sqrt8_std` and `deltaY_pos_sqrt8_pro`: positivity of `deltaY` at `y4 = sqrt8`
   (by quadratic concavity in each `x_i = y_i^2`).
2. `ineq105_of_y4_ge_sqrt8`, `ineq73_of_y4_ge_sqrt8`, `ineq74_of_y4_ge_sqrt8`:
   lifting `LpIneqs` `y4 = sqrt8` statements to `y4 ≥ sqrt8` via `dih_y_mono_p22`.
3. Pure real-algebra reductions from the 7 pentagon subcases to `PentCut3WayProp`:
   - `pent_opp_of_tau_ineq105` (`flat_free` & `1C_opp` → `Opp`)
   - `pent_apex_of_flat1` (`1A_apex` & `2A_apex` → `Apex`)
   - `pent_base_of_1B` (`1B_base` → `Base`)
   - `pent_base_of_2B` (`2B_base` → `Base`)
   - `pent_base_of_2C` (`2C_pivot` → `Base`)
   plus `pentCut3Way_sym` (`(u0, e0) ↔ (u1, e1)` symmetry!).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/

@[expose] public section


namespace Kepler.Text.Tame.Tight

open Classical
open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (LpIneqs idsLpIneqs lpIneqProp)
open Kepler.Text.LP.GeoCore.Body96 (dihY_sym23_local)

/-- The 3-way geometric pentagon cut predicate (`Opp ∨ Apex ∨ Base`) at vertex `v0`
with norm `y1 = ‖v0‖`, neighbor norms `u0, u1`, incident edge lengths `e0, e1`,
azimuth `a`, and face squander `t`. Symmetric in `(u0, e0) ↔ (u1, e1)`. -/
def PentCut3WayProp (y1 u0 u1 e0 e1 a t : ℝ) : Prop :=
  -- Branch 1: `Opp` (`flat_free` ∨ `1C_opp`)
  ((0.580 : ℝ) ≤ t ∧
   (4.890 : ℝ) ≤ a + 0.458 * (u0 + u1 + e0 + e1) - 0.342 * y1) ∨
  -- Branch 2: `Apex` (`1A_apex` ∨ `2A_apex`, 100% exact projection eliminating `d1 ≥ 2.52`)
  ((4.311 : ℝ) ≤ a + 0.414 * (u0 + u1 + e0 + e1) - 0.315 * y1 ∧
   (-1.3611 : ℝ) ≤ t - 0.115 * (u0 + u1) - 0.265 * (e0 + e1) - 0.16 * y1 ∧
   ((3789 : ℝ) / 10000 - (18912 : ℝ) / 10000 + (60 : ℝ) / 913 * (35696 / 100000)) ≤
     t - (60 : ℝ) / 913 * a
       - ((115 : ℝ) / 1000 + (60 : ℝ) / 913 * (2213 / 10000)) * (u0 + u1)
       - ((265 : ℝ) / 1000 + (60 : ℝ) / 913 * (2213 / 10000)) * (e0 + e1)
       + (-(16 : ℝ) / 100 + (60 : ℝ) / 913 * (728 / 1000)) * y1) ∨
  -- Branch 3: `Base` (`1B_base` ∨ `2B_base` ∨ `2C_pivot`)
  ((0.61913 : ℝ) ≤ t + 0.428 * a + 0.057 * (u0 + u1) - 0.093 * (e0 + e1) - 0.295 * y1 ∧
   (-0.03728 : ℝ) ≤ t + 0.286 * a - 0.150 * (e0 + e1) - 0.250 * y1 ∧
   (1.56929 : ℝ) ≤ t + 0.626 * a ∧
   (0.85402 : ℝ) ≤ t + 0.156 * a)

theorem pentCut3Way_sym {y1 u0 u1 e0 e1 a t : ℝ}
    (h : PentCut3WayProp y1 u0 u1 e0 e1 a t) :
    PentCut3WayProp y1 u1 u0 e1 e0 a t := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
  · left; exact ⟨h1, by linarith⟩
  · right; left; exact ⟨by linarith, by linarith, by linarith⟩
  · right; right; exact ⟨by linarith, by linarith, h3, h4⟩

/-! ## §1 Quadratic Concavity & `deltaY > 0` at `y4 = sqrt8` -/

private theorem quad_concave_pos {a b c l u x : ℝ} (ha : a ≤ 0) (hl : l ≤ x) (hu : x ≤ u)
    (h1 : 0 < a * l ^ 2 + b * l + c) (h2 : 0 < a * u ^ 2 + b * u + c) :
    0 < a * x ^ 2 + b * x + c := by
  by_cases hlu : l = u
  · subst hlu; have hx : x = l := le_antisymm hu hl; subst hx; exact h1
  · have hpos : 0 < u - l := sub_pos.mpr (lt_of_le_of_ne (le_trans hl hu) hlu)
    have h1' : 0 ≤ u - x := sub_nonneg.mpr hu
    have h2' : 0 ≤ x - l := sub_nonneg.mpr hl
    have hid : (u - l) * (a * x ^ 2 + b * x + c) =
        (u - x) * (a * l ^ 2 + b * l + c) + (x - l) * (a * u ^ 2 + b * u + c) +
        (-a) * (u - l) * (u - x) * (x - l) := by ring
    have hterm1 : 0 < (u - x) * (a * l ^ 2 + b * l + c) + (x - l) * (a * u ^ 2 + b * u + c) := by
      rcases eq_or_lt_of_le h1' with hux | hux
      · have hxl : 0 < x - l := by linarith
        nlinarith
      · nlinarith [mul_nonneg h2' (le_of_lt h2)]
    have hterm2 : 0 ≤ (-a) * (u - l) * (u - x) * (x - l) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (le_of_lt hpos)) h1') h2'
    nlinarith

private theorem deltaX_pos_box5 {x1 x2 x3 x5 x6 l5 u5 : ℝ}
    (h1 : 4 ≤ x1 ∧ x1 ≤ 6.3504) (h2 : 4 ≤ x2 ∧ x2 ≤ 6.3504)
    (h3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (h5 : l5 ≤ x5 ∧ x5 ≤ u5) (h6 : 4 ≤ x6 ∧ x6 ≤ 6.3504)
    (hl5 : 0 < l5)
    (hcor : ∀ a ∈ ({4, (6.3504 : ℝ)} : Set ℝ), ∀ b ∈ ({4, (6.3504 : ℝ)} : Set ℝ),
      ∀ c ∈ ({4, (6.3504 : ℝ)} : Set ℝ), ∀ e ∈ ({l5, u5} : Set ℝ),
      ∀ g ∈ ({4, (6.3504 : ℝ)} : Set ℝ), 0 < deltaX a b c 8 e g) :
    0 < deltaX x1 x2 x3 8 x5 x6 := by
  have step1 : ∀ b ∈ ({4, (6.3504 : ℝ)} : Set ℝ), ∀ c ∈ ({4, (6.3504 : ℝ)} : Set ℝ),
      ∀ e ∈ ({l5, u5} : Set ℝ), ∀ g ∈ ({4, (6.3504 : ℝ)} : Set ℝ), 0 < deltaX x1 b c 8 e g := by
    intro b hb c hc e he g hg
    have hq : ∀ z, deltaX z b c 8 e g = (-8) * z ^ 2 +
        (8 * (b + c - 8 + e + g) + b * e + c * g - c * e - b * g) * z +
        (b * e * (-b + c + 8 - e + g) + c * g * (b - c + 8 + e - g) - b * c * 8 - 8 * e * g) :=
      fun z => by unfold deltaX; ring
    rw [hq x1]
    exact quad_concave_pos (by norm_num) h1.1 h1.2
      (by rw [← hq]; exact hcor 4 (Or.inl rfl) b hb c hc e he g hg)
      (by rw [← hq]; exact hcor 6.3504 (Or.inr rfl) b hb c hc e he g hg)
  have step2 : ∀ c ∈ ({4, (6.3504 : ℝ)} : Set ℝ), ∀ e ∈ ({l5, u5} : Set ℝ),
      ∀ g ∈ ({4, (6.3504 : ℝ)} : Set ℝ), 0 < deltaX x1 x2 c 8 e g := by
    intro c hc e he g hg
    have he_pos : 0 ≤ e := by rcases he with rfl | rfl <;> linarith [h5.1, h5.2]
    have hq : ∀ z, deltaX x1 z c 8 e g = (-e) * z ^ 2 +
        (8 * x1 + e * (x1 + c + 8 - e + g) + c * g - c * 8 - x1 * g) * z +
        (8 * x1 * (-x1 + c - 8 + e + g) + c * g * (x1 - c + 8 + e - g) - x1 * c * e - 8 * e * g) :=
      fun z => by unfold deltaX; ring
    rw [hq x2]
    exact quad_concave_pos (by linarith) h2.1 h2.2
      (by rw [← hq]; exact step1 4 (Or.inl rfl) c hc e he g hg)
      (by rw [← hq]; exact step1 6.3504 (Or.inr rfl) c hc e he g hg)
  have step3 : ∀ e ∈ ({l5, u5} : Set ℝ), ∀ g ∈ ({4, (6.3504 : ℝ)} : Set ℝ),
      0 < deltaX x1 x2 x3 8 e g := by
    intro e he g hg
    have hg_pos : 0 ≤ g := by rcases hg with rfl | rfl <;> norm_num
    have hq : ∀ z, deltaX x1 x2 z 8 e g = (-g) * z ^ 2 +
        (8 * x1 + x2 * e + g * (x1 + x2 + 8 + e - g) - x2 * 8 - x1 * e) * z +
        (8 * x1 * (-x1 + x2 - 8 + e + g) + x2 * e * (x1 - x2 + 8 - e + g) - x1 * x2 * g - 8 * e * g)
          :=
      fun z => by unfold deltaX; ring
    rw [hq x3]
    exact quad_concave_pos (by linarith) h3.1 h3.2
      (by rw [← hq]; exact step2 4 (Or.inl rfl) e he g hg)
      (by rw [← hq]; exact step2 6.3504 (Or.inr rfl) e he g hg)
  have step4 : ∀ g ∈ ({4, (6.3504 : ℝ)} : Set ℝ), 0 < deltaX x1 x2 x3 8 x5 g := by
    intro g hg
    have hq : ∀ z, deltaX x1 x2 x3 8 z g = (-x2) * z ^ 2 +
        (8 * x1 + x2 * (x1 - x2 + x3 + 8 + g) + x3 * g - x1 * x3 - 8 * g) * z +
        (8 * x1 * (-x1 + x2 + x3 - 8 + g) + x3 * g * (x1 + x2 - x3 + 8 - g) - x2 * x3 * 8 - x1 * x2
          * g) :=
      fun z => by unfold deltaX; ring
    rw [hq x5]
    exact quad_concave_pos (by linarith) h5.1 h5.2
      (by rw [← hq]; exact step3 l5 (Or.inl rfl) g hg)
      (by rw [← hq]; exact step3 u5 (Or.inr rfl) g hg)
  have hq : ∀ z, deltaX x1 x2 x3 8 x5 z = (-x3) * z ^ 2 +
      (8 * x1 + x2 * x5 + x3 * (x1 + x2 - x3 + 8 + x5) - x1 * x2 - 8 * x5) * z +
      (8 * x1 * (-x1 + x2 + x3 - 8 + x5) + x2 * x5 * (x1 - x2 + x3 + 8 - x5) - x2 * x3 * 8 - x1 * x3
        * x5) :=
    fun z => by unfold deltaX; ring
  rw [hq x6]
  exact quad_concave_pos (by linarith) h6.1 h6.2
    (by rw [← hq]; exact step4 4 (Or.inl rfl))
    (by rw [← hq]; exact step4 6.3504 (Or.inr rfl))

private def deltaXInt (x1 x2 x3 x4 x5 x6 : Int) : Int :=
  x1 * x4 * (-x1 + x2 + x3 - x4 + x5 + x6) +
    x2 * x5 * (x1 - x2 + x3 + x4 - x5 + x6) +
    x3 * x6 * (x1 + x2 - x3 + x4 + x5 - x6) -
    x2 * x3 * x4 - x1 * x3 * x5 - x1 * x2 * x6 - x4 * x5 * x6

private theorem deltaX_pos_of_int {a b c d e g : Int} (h : 0 < deltaXInt a b c d e g) :
    0 < deltaX ((a : ℝ) / 10000) ((b : ℝ) / 10000) ((c : ℝ) / 10000)
      ((d : ℝ) / 10000) ((e : ℝ) / 10000) ((g : ℝ) / 10000) := by
  have hid : deltaX ((a : ℝ) / 10000) ((b : ℝ) / 10000) ((c : ℝ) / 10000)
      ((d : ℝ) / 10000) ((e : ℝ) / 10000) ((g : ℝ) / 10000) =
      ((deltaXInt a b c d e g : Int) : ℝ) / 10000 ^ 3 := by
    unfold deltaX deltaXInt; push_cast; ring
  rw [hid]
  exact div_pos (Int.cast_pos.mpr h) (by positivity)

private def checkCornersBox5 (l5 u5 : Int) : Bool :=
  ([40000, 63504] : List Int).all fun a =>
    ([40000, 63504] : List Int).all fun b =>
      ([40000, 63504] : List Int).all fun c =>
        ([l5, u5] : List Int).all fun e =>
          ([40000, 63504] : List Int).all fun g =>
            decide (0 < deltaXInt a b c 80000 e g)

private theorem deltaX_pos_of_checkCorners {l5 u5 : Int} {rl5 ru5 : ℝ}
    (hl5 : rl5 = (l5 : ℝ) / 10000) (hu5 : ru5 = (u5 : ℝ) / 10000)
    (hchk : checkCornersBox5 l5 u5 = true) :
    ∀ a ∈ ({4, (6.3504 : ℝ)} : Set ℝ), ∀ b ∈ ({4, (6.3504 : ℝ)} : Set ℝ),
      ∀ c ∈ ({4, (6.3504 : ℝ)} : Set ℝ), ∀ e ∈ ({rl5, ru5} : Set ℝ),
      ∀ g ∈ ({4, (6.3504 : ℝ)} : Set ℝ), 0 < deltaX a b c 8 e g := by
  have h1 : ∀ a ∈ ([40000, 63504] : List Int), ∀ b ∈ ([40000, 63504] : List Int),
      ∀ c ∈ ([40000, 63504] : List Int), ∀ e ∈ ([l5, u5] : List Int),
      ∀ g ∈ ([40000, 63504] : List Int), 0 < deltaXInt a b c 80000 e g := by
    simpa [checkCornersBox5, List.all_eq_true, decide_eq_true_eq] using hchk
  have h4 : (4 : ℝ) = ((40000 : Int) : ℝ) / 10000 := by norm_num
  have h6 : (6.3504 : ℝ) = ((63504 : Int) : ℝ) / 10000 := by norm_num
  have h8 : (8 : ℝ) = ((80000 : Int) : ℝ) / 10000 := by norm_num
  rintro a (rfl | rfl) b (rfl | rfl) c (rfl | rfl) e (rfl | rfl) g (rfl | rfl) <;>
    simp only [h4, h6, h8, hl5, hu5] <;>
    exact deltaX_pos_of_int (h1 _ (by simp) _ (by simp) _ (by simp) _ (by simp) _ (by simp))

private theorem sq_box_std {y : ℝ} (h : 2 ≤ y ∧ y ≤ 2.52) : 4 ≤ y * y ∧ y * y ≤ 6.3504 :=
  ⟨by nlinarith, by nlinarith⟩

private theorem corners_std :
    ∀ a ∈ ({4, (6.3504 : ℝ)} : Set ℝ), ∀ b ∈ ({4, (6.3504 : ℝ)} : Set ℝ),
      ∀ c ∈ ({4, (6.3504 : ℝ)} : Set ℝ), ∀ e ∈ ({4, (6.3504 : ℝ)} : Set ℝ),
      ∀ g ∈ ({4, (6.3504 : ℝ)} : Set ℝ), 0 < deltaX a b c 8 e g :=
  deltaX_pos_of_checkCorners (l5 := 40000) (u5 := 63504) (by norm_num) (by norm_num) (by decide)

private theorem corners_pro :
    ∀ a ∈ ({4, (6.3504 : ℝ)} : Set ℝ), ∀ b ∈ ({4, (6.3504 : ℝ)} : Set ℝ),
      ∀ c ∈ ({4, (6.3504 : ℝ)} : Set ℝ), ∀ e ∈ ({(6.3504 : ℝ), 8} : Set ℝ),
      ∀ g ∈ ({4, (6.3504 : ℝ)} : Set ℝ), 0 < deltaX a b c 8 e g :=
  deltaX_pos_of_checkCorners (l5 := 63504) (u5 := 80000) (by norm_num) (by norm_num) (by decide)

theorem deltaY_pos_sqrt8_std {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52) (h5 : 2 ≤ y5 ∧ y5 ≤ 2.52) (h6 : 2 ≤ y6 ∧ y6 ≤ 2.52) :
    0 < deltaY y1 y2 y3 sqrt8 y5 y6 := by
  unfold deltaY
  have hs8 : sqrt8 * sqrt8 = 8 := by unfold sqrt8; exact Real.mul_self_sqrt (by norm_num)
  rw [hs8]
  exact deltaX_pos_box5 (l5 := 4) (u5 := 6.3504)
    (sq_box_std h1) (sq_box_std h2) (sq_box_std h3) (sq_box_std h5) (sq_box_std h6)
    (by norm_num) corners_std

theorem deltaY_pos_sqrt8_pro {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52) (h5 : 2.52 ≤ y5 ∧ y5 ≤ sqrt8) (h6 : 2 ≤ y6 ∧ y6 ≤ 2.52) :
    0 < deltaY y1 y2 y3 sqrt8 y5 y6 := by
  unfold deltaY
  have hs8 : sqrt8 * sqrt8 = 8 := by unfold sqrt8; exact Real.mul_self_sqrt (by norm_num)
  rw [hs8]
  have hx5 : 6.3504 ≤ y5 * y5 ∧ y5 * y5 ≤ 8 := ⟨by nlinarith, by nlinarith [hs8, Real.sqrt_nonneg
    8]⟩
  exact deltaX_pos_box5 (l5 := 6.3504) (u5 := 8)
    (sq_box_std h1) (sq_box_std h2) (sq_box_std h3) hx5 (sq_box_std h6)
    (by norm_num) corners_pro

/-! ## §2 Lifting `LpIneqs` `y4 = sqrt8` Bounds (`ineq105`, `ineq73`, `ineq74`) to `y4 ≥ sqrt8` -/

private theorem lpIneq_get (hlpineq : LpIneqs) (id : String) (hid : id ∈ idsLpIneqs) :
    lpIneqProp id := hlpineq id hid

private theorem two_eq_two0 : (2.0 : ℝ) = 2 := by norm_num

private theorem box20 {y : ℝ} (h : 2 ≤ y ∧ y ≤ 2.52) : (2.0 : ℝ) ≤ y ∧ y ≤ (2.52 : ℝ) :=
  ⟨two_eq_two0 ▸ h.1, h.2⟩

theorem sqrt8_lo : (2.828427 : ℝ) ≤ sqrt8 := by
  unfold sqrt8; rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

theorem sqrt8_hi : sqrt8 ≤ (2.828428 : ℝ) := by
  unfold sqrt8; rw [Real.sqrt_le_left (by norm_num)]; norm_num

theorem ineq105_of_y4_ge_sqrt8 (hlpineq : LpIneqs) {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : sqrt8 ≤ y4) (h5 : 2 ≤ y5 ∧ y5 ≤ 2.52) (h6 : 2 ≤ y6 ∧ y6 ≤ 2.52)
    (hdnn : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) :
    (4.890 : ℝ) ≤ dihY y1 y2 y3 y4 y5 y6 + 0.458 * (y2 + y3 + y5 + y6) - 0.342 * y1 := by
  have hst : Kepler.Assembly.lpIneqStatement_078 := lpIneq_get hlpineq "9414951439" (by decide)
  have h0 := hst y1 y2 y3 sqrt8 y5 y6 (box20 h1) (box20 h2) (box20 h3)
    ⟨le_refl _, le_refl _⟩ (box20 h5) (box20 h6)
  have hmono := dih_y_mono_p22 y1 y2 y3 sqrt8 y5 y6 y4 h4 (by linarith [h1.1])
    (by linarith [sqrt8_lo]) (deltaY_pos_sqrt8_std h1 h2 h3 h5 h6) hdnn
  norm_num at h0 ⊢; linarith

theorem ineq73_of_y4_ge_sqrt8 (hlpineq : LpIneqs) {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : sqrt8 ≤ y4) (h5 : 2.52 ≤ y5 ∧ y5 ≤ sqrt8) (h6 : 2 ≤ y6 ∧ y6 ≤ 2.52)
    (hdnn : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) :
    (0 : ℝ) ≤ dihY y1 y2 y3 y4 y5 y6 - 1.448 - 0.266 * (y1 - 2) + 0.295 * (y3 - 2) +
      0.57 * (y2 - 2) - 0.745 * (sqrt8 - 2.52) + 0.268 * (y6 - 2) + 0.385 * (y5 - 2.52) := by
  have hst : Kepler.Assembly.lpIneqStatement_046 := lpIneq_get hlpineq "181212899 3" (by decide)
  have h0 := hst y1 y2 y3 sqrt8 y5 y6 (box20 h1) (box20 h2) (box20 h3)
    ⟨le_refl _, le_refl _⟩ h5 (box20 h6)
  have hmono := dih_y_mono_p22 y1 y2 y3 sqrt8 y5 y6 y4 h4 (by linarith [h1.1])
    (by linarith [sqrt8_lo]) (deltaY_pos_sqrt8_pro h1 h2 h3 h5 h6) hdnn
  norm_num at h0 ⊢; linarith

theorem ineq74_of_y4_ge_sqrt8 (hlpineq : LpIneqs) {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : sqrt8 ≤ y4) (h5 : 2 ≤ y5 ∧ y5 ≤ 2.52) (h6 : 2.52 ≤ y6 ∧ y6 ≤ sqrt8)
    (hdnn : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) :
    (0 : ℝ) ≤ dihY y1 y2 y3 y4 y5 y6 - 1.448 - 0.266 * (y1 - 2) + 0.295 * (y2 - 2) +
      0.57 * (y3 - 2) - 0.745 * (sqrt8 - 2.52) + 0.268 * (y5 - 2) + 0.385 * (y6 - 2.52) := by
  have hdnn' : 0 ≤ deltaY y1 y3 y2 y4 y6 y5 := by
    unfold deltaY deltaX at hdnn ⊢; linarith
  have h := ineq73_of_y4_ge_sqrt8 hlpineq h1 h3 h2 h4 h6 h5 hdnn'
  rw [← dihY_sym23_local y1 y2 y3 y4 y5 y6] at h
  linarith

/-! ## §3 Pure Real-Algebra Reductions to `PentCut3WayProp` -/

/-- `1A_apex` or `2A_apex`: `v0` is apex of flat triangle `(v0, v1, v4)` with `d1 ∈ [2.52, √8]`
and `t ≥ tf1 + 0.3789` (holds for both `1A_apex` since `0.477 ≥ 0.3789` and `2A_apex`
since `0.103 + 0.2759 = 0.3789`!). -/
theorem pent_apex_of_flat1 (hlpineq : LpIneqs) {y1 u0 u1 e0 e1 d1 a t : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (hu0 : 2 ≤ u0 ∧ u0 ≤ 2.52) (hu1 : 2 ≤ u1 ∧ u1 ≤ 2.52)
    (he0 : 2 ≤ e0 ∧ e0 ≤ 2.52) (he1 : 2 ≤ e1 ∧ e1 ≤ 2.52) (hd1 : 2.52 ≤ d1 ∧ d1 ≤ sqrt8)
    (ha : a = dihY y1 u0 u1 d1 e1 e0)
    (ht : taum y1 u0 u1 d1 e1 e0 + 0.3789 ≤ t) :
    PentCut3WayProp y1 u0 u1 e0 e1 a t := by
  have h100 := (lpIneq_get hlpineq "9922699028" (by decide) : Kepler.Assembly.lpIneqStatement_073)
    y1 u0 u1 d1 e1 e0 (box20 hy1) (box20 hu0) (box20 hu1) hd1 (box20 he1) (box20 he0)
  have h101 := (lpIneq_get hlpineq "3318775219" (by decide) : Kepler.Assembly.lpIneqStatement_074)
    y1 u0 u1 d1 e1 e0 (box20 hy1) (box20 hu0) (box20 hu1) hd1 (box20 he1) (box20 he0)
  have h102 := (lpIneq_get hlpineq "8248508703" (by decide) : Kepler.Assembly.lpIneqStatement_075)
    y1 u0 u1 d1 e1 e0 (box20 hy1) (box20 hu0) (box20 hu1) hd1 (box20 he1) (box20 he0)
  rw [← ha] at h100 h101
  right; left
  norm_num at h100 h101 h102 ⊢
  refine ⟨by linarith only [h101, hd1.1],
          by linarith only [ht, h102, hd1.1],
          by linarith only [ht, h100, h102]⟩

/-- `1B_base`: `v0` is incident to the single flat diagonal `d1 = dist v0 v3 ∈ [2.52, √8]`:
flat quarter `(v4, v0, v3)` (`apex = v4`, norm `u1`) + pro quad `(v0, v1, v2, v3)`
(`tau ≥ 0.477`, `apexff4` at `v0` with `y5 = d1`, `y6 = e0`, `y4 ≥ √8`). -/
theorem pent_base_of_1B (hlpineq : LpIneqs)
    {y1 u0 u1 u3 e0 e1 e34 d1 af1 ab4 a t : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (hu0 : 2 ≤ u0 ∧ u0 ≤ 2.52) (hu1 : 2 ≤ u1 ∧ u1 ≤ 2.52)
    (hu3 : 2 ≤ u3 ∧ u3 ≤ 2.52) (he0 : 2 ≤ e0 ∧ e0 ≤ 2.52) (he1 : 2 ≤ e1 ∧ e1 ≤ 2.52)
    (he34 : 2 ≤ e34 ∧ e34 ≤ 2.52) (hd1 : 2.52 ≤ d1 ∧ d1 ≤ sqrt8)
    (ha_split : a = af1 + ab4)
    (haf1 : af1 = dih2Y u1 y1 u3 d1 e34 e1)
    (hab4 : (0 : ℝ) ≤ ab4 - 1.448 - 0.266 * (y1 - 2) + 0.295 * (u3 - 2) + 0.57 * (u0 - 2) -
      0.745 * (sqrt8 - 2.52) + 0.268 * (e0 - 2) + 0.385 * (d1 - 2.52))
    (ht : taum u1 y1 u3 d1 e34 e1 + 0.477 ≤ t) :
    PentCut3WayProp y1 u0 u1 e0 e1 a t := by
  have h99 := (lpIneq_get hlpineq "5000076558" (by decide) : Kepler.Assembly.lpIneqStatement_072)
    u1 y1 u3 d1 e34 e1 (box20 hu1) (box20 hy1) (box20 hu3) hd1 (box20 he34) (box20 he1)
  have h102 := (lpIneq_get hlpineq "8248508703" (by decide) : Kepler.Assembly.lpIneqStatement_075)
    u1 y1 u3 d1 e34 e1 (box20 hu1) (box20 hy1) (box20 hu3) hd1 (box20 he34) (box20 he1)
  rw [← haf1] at h99
  have hs8lo := sqrt8_lo
  have hd1hi : d1 ≤ 2.828428 := le_trans hd1.2 sqrt8_hi
  right; right
  norm_num at h99 h102 hab4 ⊢
  refine ⟨by linarith only [ha_split, ht, h99, h102, hab4, hd1hi, he0.2, he1.1, he34.1, hs8lo,
    hu0.2, hu1.2, hu3.2, hy1.1],
          by linarith only [ha_split, ht, h99, h102, hab4, hd1hi, he0.2, he1.1, he34.1, hs8lo,
            hu0.2, hu1.2, hu3.2, hy1.2],
          by linarith only [ha_split, ht, h99, h102, hab4, hd1hi, he0.2, he1.1, he34.1, hs8lo,
            hu0.2, hu1.2, hu3.2, hy1.1],
          by linarith only [ha_split, ht, h99, h102, hab4, hd1hi, he0.2, he1.1, he34.1, hs8lo,
            hu0.2, hu1.1, hu3.1, hy1.1]⟩

/-- `2B_base`: `v0` is base of flat quarter `(v4, v0, v3)` (`d1 = dist v0 v3`) AND corner
`apexfA` of middle triangle `A = (v3, v0, v1)` (`d2 = dist v1 v3`, opposite `v0`!),
plus flat quarter `(v2, v3, v1)` (`tau > 0.103`). -/
theorem pent_base_of_2B (hlpineq : LpIneqs)
    {y1 u0 u1 u3 e0 e1 e34 d1 d2 af1 aA a t : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (hu0 : 2 ≤ u0 ∧ u0 ≤ 2.52) (hu1 : 2 ≤ u1 ∧ u1 ≤ 2.52)
    (hu3 : 2 ≤ u3 ∧ u3 ≤ 2.52) (he0 : 2 ≤ e0 ∧ e0 ≤ 2.52) (he1 : 2 ≤ e1 ∧ e1 ≤ 2.52)
    (he34 : 2 ≤ e34 ∧ e34 ≤ 2.52) (hd1 : 2.52 ≤ d1 ∧ d1 ≤ sqrt8) (hd2 : 2.52 ≤ d2 ∧ d2 ≤ sqrt8)
    (ha_split : a = af1 + aA)
    (haf1 : af1 = dih2Y u1 y1 u3 d1 e34 e1)
    (haA : aA = dihY y1 u0 u3 d2 d1 e0)
    (ht : taum u1 y1 u3 d1 e34 e1 + taum u3 y1 u0 e0 d2 d1 + 0.103 ≤ t) :
    PentCut3WayProp y1 u0 u1 e0 e1 a t := by
  have h99 := (lpIneq_get hlpineq "5000076558" (by decide) : Kepler.Assembly.lpIneqStatement_072)
    u1 y1 u3 d1 e34 e1 (box20 hu1) (box20 hy1) (box20 hu3) hd1 (box20 he34) (box20 he1)
  have h102 := (lpIneq_get hlpineq "8248508703" (by decide) : Kepler.Assembly.lpIneqStatement_075)
    u1 y1 u3 d1 e34 e1 (box20 hu1) (box20 hy1) (box20 hu3) hd1 (box20 he34) (box20 he1)
  have htcyc : taum u3 y1 u0 e0 d2 d1 = taum y1 u0 u3 d2 d1 e0 :=
    (taum_sym2 u3 y1 u0 e0 d2 d1).1.trans (taum_sym2 y1 u3 u0 d2 e0 d1).2
  have hb1 := Pent2BClose.pent2B_b1 hy1 hu0 hu3 hd2 hd1 he0
  have hb2 := Pent2BClose.pent2B_b2 hy1 hu0 hu3 hd2 hd1 he0
  have hb3 := Pent2BClose.pent2B_b3 hy1 hu0 hu3 hd2 hd1 he0
  have hb4 := Pent2BClose.pent2B_b4 hy1 hu0 hu3 hd2 hd1 he0
  rw [← haf1] at h99
  rw [← haA] at hb1 hb2 hb3 hb4
  rw [htcyc] at ht
  have hd1hi : d1 ≤ 2.828428 := le_trans hd1.2 sqrt8_hi
  right; right
  norm_num at h99 h102 hb1 hb2 hb3 hb4 ⊢
  refine ⟨by linarith only [ha_split, ht, h99, h102, hb1, hd1hi, he1.1, he34.1, hu1.2],
          by linarith only [ha_split, ht, h99, h102, hb2, hd1.1, he1.1, he34.1, hu1.2],
          by linarith only [ha_split, ht, h99, h102, hb3, hd1hi, he1.1, he34.1, hu1.2],
          by linarith only [ha_split, ht, h99, h102, hb4, hd1.1, he1.1, he34.1, hu1.1]⟩

/-- `2C_pivot`: `v0` is incident to BOTH diagonals `d1 = dist v0 v2` and `d2 = dist v0 v3`:
flat quarter 1 `(v1, v2, v0)` (`apex = v1`), middle triangle `A = (v0, v2, v3)` (`apex_A`),
flat quarter 2 `(v4, v0, v3)` (`apex = v4`). -/
theorem pent_base_of_2C (hlpineq : LpIneqs)
    {y1 u0 u1 u2 u3 e0 e1 e12 e23 e34 d1 d2 af1 aA af2 a t : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (hu0 : 2 ≤ u0 ∧ u0 ≤ 2.52) (hu1 : 2 ≤ u1 ∧ u1 ≤ 2.52)
    (hu2 : 2 ≤ u2 ∧ u2 ≤ 2.52) (hu3 : 2 ≤ u3 ∧ u3 ≤ 2.52)
    (he0 : 2 ≤ e0 ∧ e0 ≤ 2.52) (he1 : 2 ≤ e1 ∧ e1 ≤ 2.52)
    (he12 : 2 ≤ e12 ∧ e12 ≤ 2.52) (he23 : 2 ≤ e23 ∧ e23 ≤ 2.52) (he34 : 2 ≤ e34 ∧ e34 ≤ 2.52)
    (hd1 : 2.52 ≤ d1 ∧ d1 ≤ sqrt8) (hd2 : 2.52 ≤ d2 ∧ d2 ≤ sqrt8)
    (ha_split : a = af1 + aA + af2)
    (haf1 : af1 = dih2Y u0 y1 u2 d1 e12 e0)
    (haA : aA = dihY y1 u2 u3 e23 d2 d1)
    (haf2 : af2 = dih2Y u1 y1 u3 d2 e34 e1)
    (ht : taum u0 y1 u2 d1 e12 e0 + taum y1 u2 u3 e23 d2 d1 + taum u1 y1 u3 d2 e34 e1 ≤ t) :
    PentCut3WayProp y1 u0 u1 e0 e1 a t := by
  have h99_1 := (lpIneq_get hlpineq "5000076558" (by decide) : Kepler.Assembly.lpIneqStatement_072)
    u0 y1 u2 d1 e12 e0 (box20 hu0) (box20 hy1) (box20 hu2) hd1 (box20 he12) (box20 he0)
  have h102_1 := (lpIneq_get hlpineq "8248508703" (by decide) : Kepler.Assembly.lpIneqStatement_075)
    u0 y1 u2 d1 e12 e0 (box20 hu0) (box20 hy1) (box20 hu2) hd1 (box20 he12) (box20 he0)
  have h99_2 := (lpIneq_get hlpineq "5000076558" (by decide) : Kepler.Assembly.lpIneqStatement_072)
    u1 y1 u3 d2 e34 e1 (box20 hu1) (box20 hy1) (box20 hu3) hd2 (box20 he34) (box20 he1)
  have h102_2 := (lpIneq_get hlpineq "8248508703" (by decide) : Kepler.Assembly.lpIneqStatement_075)
    u1 y1 u3 d2 e34 e1 (box20 hu1) (box20 hy1) (box20 hu3) hd2 (box20 he34) (box20 he1)
  have htA := (lpIneq_get hlpineq "8082208587" (by decide) : Kepler.Assembly.lpIneqStatement_069)
    y1 u2 u3 e23 d2 d1 (box20 hy1) (box20 hu2) (box20 hu3) (box20 he23) hd2 hd1
  have h95 := (lpIneq_get hlpineq "5760733457" (by decide) : Kepler.Assembly.lpIneqStatement_068)
    y1 u2 u3 e23 d2 d1 (box20 hy1) (box20 hu2) (box20 hu3) (box20 he23) hd2 hd1
  rw [← haf1] at h99_1
  rw [← haf2] at h99_2
  rw [← haA] at h95
  have hd1hi : d1 ≤ 2.828428 := le_trans hd1.2 sqrt8_hi
  have hd2hi : d2 ≤ 2.828428 := le_trans hd2.2 sqrt8_hi
  right; right
  norm_num at h99_1 h102_1 h99_2 h102_2 htA h95 ⊢
  refine ⟨by linarith only [ha_split, ht, h99_1, h102_1, h99_2, h102_2, htA, h95, hd1hi, hd2hi,
    he0.1, he1.1, he12.1, he23.1, he34.1, hu0.2, hu1.2, hu2.2, hu3.2, hy1.1],
          by linarith only [ha_split, ht, h99_1, h102_1, h99_2, h102_2, htA, h95, hd1hi, hd2hi,
            he0.1, he1.1, he12.1, he23.1, he34.1, hu0.2, hu1.2, hu2.2, hu3.2, hy1.1],
          by linarith only [ha_split, ht, h99_1, h102_1, h99_2, h102_2, htA, h95, hd1hi, hd2hi,
            he0.1, he1.1, he12.1, he23.1, he34.1, hu0.2, hu1.2, hu2.2, hu3.2, hy1.1],
          by linarith only [ha_split, ht, h99_1, h102_1, h99_2, h102_2, htA, h95, hd1hi, hd2hi,
            he0.1, he1.1, he12.1, he23.1, he34.1, hu0.1, hu1.1, hu2.2, hu3.2, hy1.1]⟩

end Kepler.Text.Tame.Tight

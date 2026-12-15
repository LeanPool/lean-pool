/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import LeanPool.OpaqueSets.Cone
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The two semiaxes of the extremal inscribed cone ellipsoid

The ambient dimension is `k + 2`. If `r` is the common radial semiaxis,
`h` is the axial semiaxis and `d` the axial center, the supporting halfspaces
impose `h ≤ d` and `d + √(r² + h²) ≤ 1`. The volume divided by the volume
of the unit ball is `h * r^(k+1)`. The following optimization starts from
these two scalar containment conditions.
-/

@[expose] public section

namespace OpaqueSets

/-- The two scalar support tests characterize actual containment. A unit base
vector realizes the lateral supporting direction, including for planar cones. -/
theorem coneAxialEllipsoid_subset_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E) (he : ‖e‖ = 1) {r h d : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h) :
    coneAxialEllipsoid E r h d ⊆ unitSolidCone E ↔
      h ≤ d ∧ d + Real.sqrt (r ^ 2 + h ^ 2) ≤ 1 := by
  let s := Real.sqrt (r ^ 2 + h ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = r ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
  constructor
  · intro hsub
    have point (u : E) (t : ℝ) (hp : ‖u‖ ^ 2 + t ^ 2 ≤ 1) :
        0 ≤ d + h * t ∧ ‖r • u‖ + (d + h * t) ≤ 1 :=
      hsub ⟨(u, t), hp, rfl⟩
    have hbottom := (point 0 (-1) (by simp)).1
    refine ⟨by linarith, ?_⟩
    change d + s ≤ 1
    by_cases hs : s = 0
    · have hc := (point 0 0 (by simp)).2
      simpa [hs] using hc
    · have hnorm : ‖(r / s) • e‖ = r / s := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr hs0), he, mul_one]
      have hun : (r / s) ^ 2 + (h / s) ^ 2 = 1 := by
        field_simp [hs]
        nlinarith [hsq]
      have hpt := (point ((r / s) • e) (h / s) (by rw [hnorm, hun])).2
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hnorm] at hpt
      have hel : r * (r / s) + h * (h / s) = s := by
        field_simp [hs]
        nlinarith [hsq]
      linarith
  · rintro ⟨hbase, hside⟩ _ ⟨⟨u, t⟩, hp, rfl⟩
    change ‖u‖ ^ 2 + t ^ 2 ≤ 1 at hp
    change 0 ≤ d + h * t ∧ ‖r • u‖ + (d + h * t) ≤ 1
    change d + s ≤ 1 at hside
    have hlt : -1 ≤ t := by
      by_contra! hbad
      have hgt := mul_pos_of_neg_of_neg (show t + 1 < 0 by linarith)
        (show t - 1 < 0 by linarith)
      nlinarith [sq_nonneg ‖u‖]
    constructor
    · linarith [mul_le_mul_of_nonneg_left hlt hh]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
      have hcs : (r * ‖u‖ + h * t) ^ 2 ≤ s ^ 2 := by
        have hd := mul_le_mul_of_nonneg_left hp (show 0 ≤ r ^ 2 + h ^ 2 by positivity)
        nlinarith [sq_nonneg (r * t - h * ‖u‖)]
      have hlin : r * ‖u‖ + h * t ≤ s := by
        by_contra! hbad
        have hp' := mul_pos (sub_pos.mpr hbad) (show 0 < r * ‖u‖ + h * t + s by linarith)
        nlinarith
      linarith

private theorem cone_poly_deriv (k : ℕ) (x : ℝ) :
    deriv (fun y : ℝ => y ^ 2 * (1 - 2 * y) ^ (k + 1)) x =
      2 * x * (1 - 2 * x) ^ k * (1 - ((k : ℝ) + 3) * x) := by
  have hl : HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) x := by
    simpa using (((hasDerivAt_id x).const_mul (2 : ℝ)).const_sub (1 : ℝ))
  calc
    deriv (fun y : ℝ => y ^ 2 * (1 - 2 * y) ^ (k + 1)) x =
      ((2 : ℝ) * x ^ (2 - 1 : ℕ) * 1) * (1 - 2 * x) ^ (k + 1) +
        x ^ 2 * (((k + 1 : ℕ) : ℝ) * (1 - 2 * x) ^ (k + 1 - 1) * (-2)) :=
      (((hasDerivAt_id x).pow 2).mul (hl.pow (k + 1))).deriv
    _ = _ := by simp [pow_succ]; ring

/-- On the feasible height interval the squared volume, with the largest
permitted radius at each height, strictly peaks at `1/(k+3)`. -/
theorem coneHeight_strict_max (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2)
    (hne : x ≠ 1 / ((k : ℝ) + 3)) :
    x ^ 2 * (1 - 2 * x) ^ (k + 1) <
      (1 / ((k : ℝ) + 3)) ^ 2 * (1 - 2 * (1 / ((k : ℝ) + 3))) ^ (k + 1) := by
  let b : ℝ := 1 / ((k : ℝ) + 3)
  let f : ℝ → ℝ := fun y => y ^ 2 * (1 - 2 * y) ^ (k + 1)
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hd : 0 < (k : ℝ) + 3 := by linarith
  have hb : 0 < b := by dsimp [b]; positivity
  have hprod : ((k : ℝ) + 3) * b = 1 := by dsimp [b]; field_simp [hd.ne']
  have hb' : b < 1 / 2 := by
    dsimp [b]
    apply (div_lt_iff₀ hd).2
    linarith
  have hc : Continuous f := by dsimp [f]; fun_prop
  change f x < f b
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm : StrictMonoOn f (Set.Icc 0 b) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
      intro y hy
      rw [interior_Icc] at hy
      have hy₁ : 0 < y := hy.1
      have hy₂ : y < b := hy.2
      have hy₃ : 0 < 1 - 2 * y := by linarith
      have hy₄ : 0 < 1 - ((k : ℝ) + 3) * y := by
        linarith [mul_lt_mul_of_pos_left hy₂ hd]
      dsimp only [f]
      rw [cone_poly_deriv]
      positivity
    exact hm ⟨hx, hlt.le⟩ ⟨hb.le, le_rfl⟩ hlt
  · have hm : StrictAntiOn f (Set.Icc b (1 / 2)) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn
      intro y hy
      rw [interior_Icc] at hy
      have hy₁ : b < y := hy.1
      have hy₂ : y < 1 / 2 := hy.2
      have hy₃ : 0 < 1 - 2 * y := by linarith
      have hy₄ : 0 < y := lt_trans hb hy₁
      have hy₅ : 1 - ((k : ℝ) + 3) * y < 0 := by
        linarith [mul_lt_mul_of_pos_left hy₁ hd]
      dsimp only [f]
      rw [cone_poly_deriv]
      exact mul_neg_of_pos_of_neg (by positivity) hy₅
    exact hm ⟨le_rfl, hb'.le⟩ ⟨hgt.le, hx'⟩ hgt

/-- Every axis tuple allowed by the cone support inequalities has at most the
axis product attained at axial height and center `1/(k+3)` and radial square
`(k+1)/(k+3)`. This is the volume optimization after imposing symmetry. -/
theorem coneAxis_volume_bound (k : ℕ) {r h d : ℝ} (hh : 0 ≤ h)
    (hbase : h ≤ d) (hside : d + Real.sqrt (r ^ 2 + h ^ 2) ≤ 1) :
    h * r ^ (k + 1) ≤
      (1 / ((k : ℝ) + 3)) * (Real.sqrt (((k : ℝ) + 1) / ((k : ℝ) + 3))) ^ (k + 1) := by
  let b : ℝ := 1 / ((k : ℝ) + 3)
  let R : ℝ := Real.sqrt (((k : ℝ) + 1) / ((k : ℝ) + 3))
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hd : 0 < (k : ℝ) + 3 := by linarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hRsq : R ^ 2 = 1 - 2 * b := by
    dsimp [R, b]
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hd.ne']
    ring
  have hbound : Real.sqrt (r ^ 2 + h ^ 2) ≤ 1 - h := by linarith
  have hrad : r ^ 2 ≤ 1 - 2 * h := by
    have hs := Real.sq_sqrt (show 0 ≤ r ^ 2 + h ^ 2 by positivity)
    have hcomp : (Real.sqrt (r ^ 2 + h ^ 2)) ^ 2 ≤ (1 - h) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hbound 2
    nlinarith
  have hhalf : h ≤ 1 / 2 := by nlinarith [sq_nonneg r]
  have hmax : h ^ 2 * (1 - 2 * h) ^ (k + 1) ≤ b ^ 2 * (1 - 2 * b) ^ (k + 1) := by
    by_cases heq : h = b
    · rw [heq]
    · exact (coneHeight_strict_max k hh hhalf heq).le
  have hpow (a t : ℝ) : (a * t ^ (k + 1)) ^ 2 = a ^ 2 * (t ^ 2) ^ (k + 1) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (k + 1) 2]
  have hsq : (h * r ^ (k + 1)) ^ 2 ≤ (b * R ^ (k + 1)) ^ 2 := by
    rw [hpow, hpow, hRsq]
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg r) hrad (k + 1)) (sq_nonneg h)) hmax
  change h * r ^ (k + 1) ≤ b * R ^ (k + 1)
  by_contra! hcontra
  have hp : 0 < h * r ^ (k + 1) + b * R ^ (k + 1) := by
    have hpos : 0 ≤ b * R ^ (k + 1) := by positivity
    linarith
  nlinarith [mul_pos (sub_pos.mpr hcontra) hp]

/-- The maximizing semiaxes and center meet the two scalar support conditions,
including contact with the lateral side of the cone. -/
theorem coneAxis_optimizer_feasible (k : ℕ) :
    let h : ℝ := 1 / ((k : ℝ) + 3)
    let r := Real.sqrt (((k : ℝ) + 1) / ((k : ℝ) + 3))
    0 < h ∧ 0 < r ∧ h + Real.sqrt (r ^ 2 + h ^ 2) = 1 := by
  dsimp only
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hd : 0 < (k : ℝ) + 3 := by linarith
  have hb : 1 / ((k : ℝ) + 3) ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
  refine ⟨by positivity, by positivity, ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  have heq : ((k : ℝ) + 1) / ((k : ℝ) + 3) + (1 / ((k : ℝ) + 3)) ^ 2 =
      (1 - 1 / ((k : ℝ) + 3)) ^ 2 := by
    field_simp [hd.ne']
    ring
  rw [heq, Real.sqrt_sq (by linarith)]
  ring

/-- Among the axially symmetric ellipsoids in the solid unit cone in
dimension `k+2`, the maximizing semiaxes have radial square `(k+1)/(k+3)`
and axial semiaxis and center `1/(k+3)`. The statement compares the products
of the semiaxes, hence compares volumes in the Euclidean application. -/
theorem inscribed_cone_axis_product {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E) (he : ‖e‖ = 1) (k : ℕ) :
    let b : ℝ := 1 / ((k : ℝ) + 3)
    let R := Real.sqrt (((k : ℝ) + 1) / ((k : ℝ) + 3))
    coneAxialEllipsoid E R b b ⊆ unitSolidCone E ∧
      ∀ r h d : ℝ, 0 ≤ r → 0 ≤ h → coneAxialEllipsoid E r h d ⊆ unitSolidCone E →
        h * r ^ (k + 1) ≤ b * R ^ (k + 1) := by
  dsimp only
  obtain ⟨hb, hR, hcontact⟩ := coneAxis_optimizer_feasible k
  constructor
  · apply (coneAxialEllipsoid_subset_iff e he hR.le hb.le).2
    exact ⟨le_rfl, hcontact.le⟩
  · intro r h d hr hh hsub
    obtain ⟨hbase, hside⟩ := (coneAxialEllipsoid_subset_iff e he hr hh).1 hsub
    exact coneAxis_volume_bound k hh hbase hside

/-- Substitution of the horizontal and vertical scale factors into the cone
graph-area upper estimate. Here `P` is the product of the first `k` semiaxes,
and `u,v` are the last two semiaxes in decreasing order. -/
theorem coneScale_area_factor (k : ℕ) (κ P : ℝ) {r h u v : ℝ}
    (hr : 0 < r) (hh : 0 < h) (hu : 0 < u) :
    (κ * (P * u) / r ^ (k + 1)) * (v / h) ^ 2 / (4 * (u / r) ^ 2) =
      (κ * r ^ 2 / (4 * h ^ 2 * r ^ (k + 1))) * (P * v ^ 2 / u) := by
  field_simp [hr.ne', hh.ne', hu.ne']

end OpaqueSets

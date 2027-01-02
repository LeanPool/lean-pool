/-
Copyright (c) 2027 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.HyperbolicTrigonometry.Hexagon
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Existence of the right-angled hexagons

## Main result

* `exists_hexagon`: for all positive `a`, `b`, `c` there is a right-angled hexagon with three
  alternate sides of lengths `a`, `b`, `c`.

Three vectors with the prescribed products give the geodesics of the three other sides, the feet of
their common perpendiculars are the vertices, and the cross products give the perpendiculars.
-/

@[expose] public section

namespace LeanPool.HyperbolicTrigonometry

open Real UpperHalfPlane

/-- The cross product for the form: it is orthogonal to the two vectors. -/
noncomputable def cross (u v : V) : V :=
  ((u.2.1 * v.2.2 - u.2.2 * v.2.1) / 2, u.1 * v.2.1 - u.2.1 * v.1, u.2.2 * v.1 - u.1 * v.2.2)

theorem bil_cross (u v w : V) : bil (cross u v) u = 0 ∧ bil (cross u v) v = 0 ∧
    bil (cross u v) (cross u v) = (bil u v ^ 2 - bil u u * bil v v) / 2 ∧
    bil (cross v w) u = bil (cross u v) w := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [bil_apply, cross] <;> ring

/-- Three geodesics in the position of the alternate sides of a right-angled hexagon. -/
theorem exists_triple {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ u v w : V, (bil u u = 2 ∧ bil v v = 2 ∧ bil w w = 2) ∧
      (bil u v = -2 * cosh a ∧ bil v w = -2 * cosh b ∧ bil w u = -2 * cosh c) ∧
      bil (cross u v) w < 0 ∧ -(v + cosh a • u) = sinh a • vec .I := by
  have hs := sinh_pos_iff.2 ha
  have hA := one_lt_cosh.2 ha.ne'
  have hB := one_lt_cosh.2 hb.ne'
  have hC := one_lt_cosh.2 hc.ne'
  have hs2 := cosh_sq a
  set k := (cosh b + cosh a * cosh c) / sinh a with hk
  have hk1 : k * sinh a = cosh b + cosh a * cosh c := div_mul_cancel₀ _ hs.ne'
  have hk2 : cosh c ≤ k := by
    rw [hk, le_div_iff₀ hs]
    nlinarith [sinh_lt_cosh a]
  have hr : 0 < k ^ 2 + 1 - cosh c ^ 2 := by nlinarith
  have hr2 := sq_sqrt hr.le
  have hr0 := sqrt_pos.2 hr
  set r := √(k ^ 2 + 1 - cosh c ^ 2)
  have hI : vec .I = (0, 1, -1) := by
    have h1 : (.I : ℍ).re = 0 := rfl
    have h2 : (.I : ℍ).im = 1 := rfl
    rw [vec, h1, h2]
    norm_num
  refine ⟨(1, 0, 0), (-cosh a, -sinh a, sinh a), (-cosh c, r - k, r + k), ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [bil_apply]
  · simp only [bil_apply]
    linear_combination 2 * hs2
  · simp only [bil_apply]
    linear_combination 2 * hr2
  · simp only [bil_apply]
    ring
  · simp only [bil_apply]
    linear_combination -2 * hk1
  · simp only [bil_apply]
    ring
  · simp only [bil_apply, cross]
    nlinarith [mul_pos hs hr0]
  · rw [hI]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

/-- The foot of the common perpendicular of two disjoint geodesics, on the sheet of the points. -/
theorem exists_foot {u v x : V} {a s : ℝ} (hu : bil u u = 2) (hv : bil v v = 2)
    (huv : bil u v = -2 * cosh a) (ha : 0 < a) (hs : 0 < s) {z₀ : ℍ} (hx : -x = s • vec z₀)
    (h : bil (v + cosh a • u) x < 0) : ∃ z, sinh a • vec z = -(v + cosh a • u) := by
  have hsh := sinh_pos_iff.2 ha
  have h1 := (bil_comm v u).trans huv
  have hc := cosh_sq a
  have hq : bil ((-(sinh a)⁻¹) • (v + cosh a • u)) ((-(sinh a)⁻¹) • (v + cosh a • u)) = -2 := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hu, hv,
      huv, h1]
    have := hsh.ne'
    field_simp
    linear_combination -hc
  have h3 : bil ((-(sinh a)⁻¹) • (v + cosh a • u)) (vec z₀) < 0 := by
    have h4 : bil (v + cosh a • u) (vec z₀) * s = -bil (v + cosh a • u) x := by
      rw [← map_neg, hx, map_smul, smul_eq_mul, mul_comm]
    have h5 : 0 < bil (v + cosh a • u) (vec z₀) :=
      pos_of_mul_pos_left (by rw [h4]; linarith) hs.le
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, neg_mul, neg_lt_zero]
    positivity
  refine ⟨_, (congrArg (sinh a • ·) (vec_point (neg_of_bil_neg hq h3) hq)).trans ?_⟩
  rw [smul_smul, mul_neg, mul_inv_cancel₀ hsh.ne', neg_one_smul]

section Foot

variable {p q x : V} {s : ℝ} {z : ℍ} (hs : 0 < s) (h : sinh s • vec z = -(q + cosh s • p))
include h

theorem foot_mul : sinh s * bil x (vec z) = -(bil x q + cosh s * bil x p) := by
  simpa using congrArg (bil x) h

include hs

theorem foot_zero (h' : bil x q + cosh s * bil x p = 0) : bil x (vec z) = 0 :=
  (mul_eq_zero.1 ((foot_mul h).trans (by rw [h', neg_zero]))).resolve_left
    (sinh_pos_iff.2 hs).ne'

theorem foot_pos (h' : bil x q + cosh s * bil x p < 0) : 0 < bil x (vec z) :=
  pos_of_mul_pos_right (by rw [foot_mul h]; linarith) (sinh_pos_iff.2 hs).le

end Foot

/-- The data of the alternate sides and of the vertices of a right-angled hexagon. -/
structure Frame (u v w : V) (a b c : ℝ) (P₀ P₁ P₂ P₃ P₄ P₅ : ℍ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hu : bil u u = 2
  huv : bil u v = -2 * cosh a
  hwu : bil w u = -2 * cosh c
  h0 : sinh c • vec P₀ = -(w + cosh c • u)
  h1 : sinh a • vec P₁ = -(v + cosh a • u)
  h2 : sinh a • vec P₂ = -(u + cosh a • v)
  h3 : sinh b • vec P₃ = -(w + cosh b • v)
  h4 : sinh b • vec P₄ = -(v + cosh b • w)
  h5 : sinh c • vec P₅ = -(u + cosh c • w)

namespace Frame

variable {u v w : V} {a b c : ℝ} {P₀ P₁ P₂ P₃ P₄ P₅ : ℍ}
  (F : Frame u v w a b c P₀ P₁ P₂ P₃ P₄ P₅)
include F

/-- The positions of the vertices with respect to one of the three given geodesics. -/
theorem side_even : bil u (vec P₀) = 0 ∧ bil u (vec P₁) = 0 ∧ 0 < bil u (vec P₂) ∧
    0 < bil u (vec P₃) ∧ 0 < bil u (vec P₄) ∧ 0 < bil u (vec P₅) := by
  have huw := (bil_comm u w).trans F.hwu
  have pa := one_lt_cosh.2 F.ha.ne'
  have pb := one_lt_cosh.2 F.hb.ne'
  have pc := one_lt_cosh.2 F.hc.ne'
  have hab : 0 < cosh b * cosh a := by positivity
  have hbc : 0 < cosh b * cosh c := by positivity
  refine ⟨foot_zero F.hc F.h0 ?_, foot_zero F.ha F.h1 ?_, foot_pos F.ha F.h2 ?_,
    foot_pos F.hb F.h3 ?_, foot_pos F.hb F.h4 ?_, foot_pos F.hc F.h5 ?_⟩ <;>
    simp only [F.hu, F.huv, huw] <;> nlinarith

/-- The positions of the vertices with respect to the common perpendicular of two of the three given
geodesics. -/
theorem side_odd {N : V} (hu : bil N u = 0) (hv : bil N v = 0) (hw : bil N w < 0) :
    bil N (vec P₁) = 0 ∧ bil N (vec P₂) = 0 ∧ 0 < bil N (vec P₃) ∧ 0 < bil N (vec P₄) ∧
      0 < bil N (vec P₅) ∧ 0 < bil N (vec P₀) := by
  have pb := mul_neg_of_pos_of_neg (cosh_pos b) hw
  have pc := mul_neg_of_pos_of_neg (cosh_pos c) hw
  refine ⟨foot_zero F.ha F.h1 ?_, foot_zero F.ha F.h2 ?_, foot_pos F.hb F.h3 ?_,
    foot_pos F.hb F.h4 ?_, foot_pos F.hc F.h5 ?_, foot_pos F.hc F.h0 ?_⟩ <;>
    simp only [hu, hv] <;> linarith

end Frame

theorem exists_frame {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ (u v w : V) (P₀ P₁ P₂ P₃ P₄ P₅ : ℍ), Frame u v w a b c P₀ P₁ P₂ P₃ P₄ P₅ ∧
      (bil v v = 2 ∧ bil w w = 2) ∧ bil v w = -2 * cosh b ∧ bil (cross u v) w < 0 := by
  obtain ⟨u, v, w, ⟨hu, hv, hw⟩, ⟨huv, hvw, hwu⟩, hτ, hI⟩ := exists_triple ha hb hc
  have sa := sinh_pos_iff.2 ha
  have hvu := (bil_comm v u).trans huv
  have hwv := (bil_comm w v).trans hvw
  have huw := (bil_comm u w).trans hwu
  have foot : ∀ {p q : V} {s : ℝ}, bil p p = 2 → bil q q = 2 → bil p q = -2 * cosh s → 0 < s →
      bil (q + cosh s • p) (v + cosh a • u) < 0 → ∃ z, sinh s • vec z = -(q + cosh s • p) :=
    fun h h' h'' h0 h3 => exists_foot h h' h'' h0 sa hI h3
  have pa := cosh_pos a
  have pb := cosh_pos b
  have pc := cosh_pos c
  have ca := cosh_sq a
  obtain ⟨P2, h2⟩ := foot hv hu hvu ha (by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hu, hv,
      huv, hvu]
    nlinarith [mul_pos pa (pow_pos sa 2)])
  obtain ⟨P3, h3⟩ := foot hv hw hvw hb (by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hv, hvu,
      hwv, hwu]
    have h4 : 0 < cosh a * cosh c := by positivity
    have h5 : 0 < cosh a ^ 2 * cosh b := by positivity
    nlinarith)
  obtain ⟨P4, h4⟩ := foot hw hv hwv hb (by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hv, hvu,
      hwv, hwu]
    have h4 : 0 < cosh a * cosh b * cosh c := by positivity
    nlinarith)
  obtain ⟨P5, h5⟩ := foot hw hu hwu hc (by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hu, huv,
      hwv, hwu]
    have h4 : 0 < cosh a * cosh c ^ 2 := by positivity
    have h5 : 0 < cosh b * cosh c := by positivity
    nlinarith)
  obtain ⟨P0, h0⟩ := foot hu hw huw hc (by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hu, huv,
      hwv, hwu]
    have h4 : 0 < cosh a * cosh c := by positivity
    nlinarith)
  exact ⟨u, v, w, P0, .I, P2, P3, P4, P5, ⟨ha, hb, hc, hu, huv, hwu, h0, hI.symm, h2, h3, h4, h5⟩,
    ⟨hv, hw⟩, hvw, hτ⟩

/-- **Existence of the right-angled hexagon** with three alternate sides of given lengths. -/
theorem exists_hexagon {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ H : Hexagon, H.side 1 = a ∧ H.side 3 = b ∧ H.side 5 = c := by
  obtain ⟨u, v, w, P₀, P₁, P₂, P₃, P₄, P₅, F, ⟨hv, hw⟩, hvw, hτ⟩ := exists_frame ha hb hc
  have F' : Frame v w u b c a P₂ P₃ P₄ P₅ P₀ P₁ :=
    ⟨hb, hc, ha, hv, hvw, F.huv, F.h2, F.h3, F.h4, F.h5, F.h0, F.h1⟩
  have F'' : Frame w u v c a b P₄ P₅ P₀ P₁ P₂ P₃ :=
    ⟨hc, ha, hb, hw, F.hwu, hvw, F.h4, F.h5, F.h0, F.h1, F.h2, F.h3⟩
  obtain ⟨x1, x2, x3, x4⟩ := bil_cross u v w
  obtain ⟨y1, y2, y3, -⟩ := bil_cross v w u
  obtain ⟨z1, z2, z3, z4⟩ := bil_cross w u v
  rw [F.huv, F.hu, hv] at x3
  rw [hvw, hv, hw] at y3
  rw [F.hwu, hw, F.hu] at z3
  have hsq : ∀ {N : V} {s : ℝ}, 0 < s → bil N N = ((-2 * cosh s) ^ 2 - 2 * 2) / 2 →
      bil ((sinh s)⁻¹ • N) ((sinh s)⁻¹ • N) = 2 := fun {N s} hs h => by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, h]
    have h1 := cosh_sq s
    have h2 := (sinh_pos_iff.2 hs).ne'
    field_simp
    linarith
  have zsmul : ∀ {N x : V} {s : ℝ}, bil N x = 0 → bil ((sinh s)⁻¹ • N) x = 0 := fun h => by
    rw [map_smul, LinearMap.smul_apply, h, smul_zero]
  have nsmul : ∀ {N x : V} {s : ℝ}, 0 < s → bil N x < 0 → bil ((sinh s)⁻¹ • N) x < 0 :=
    fun hs h => by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact mul_neg_of_pos_of_neg (inv_pos.2 (sinh_pos_iff.2 hs)) h
  obtain ⟨u0, u1, u2, u3, u4, u5⟩ := F.side_even
  obtain ⟨v2, v3, v4, v5, v0, v1⟩ := F'.side_even
  obtain ⟨w4, w5, w0, w1, w2, w3⟩ := F''.side_even
  have X1 := zsmul (s := a) x1
  have X2 := zsmul (s := a) x2
  have X3 := hsq ha x3
  have Y1 := zsmul (s := b) y1
  have Y2 := zsmul (s := b) y2
  have Y3 := hsq hb y3
  have Z1 := zsmul (s := c) z1
  have Z2 := zsmul (s := c) z2
  have Z3 := hsq hc z3
  obtain ⟨l1, l2, l3, l4, l5, l0⟩ := F.side_odd X1 X2 (nsmul ha hτ)
  obtain ⟨m3, m4, m5, m0, m1, m2⟩ := F'.side_odd Y1 Y2 (nsmul hb (x4.trans_lt hτ))
  obtain ⟨k5, k0, k1, k2, k3, k4⟩ := F''.side_odd Z1 Z2 (nsmul hc (z4.symm.trans_lt hτ))
  generalize (sinh a)⁻¹ • cross u v = L at *
  generalize (sinh b)⁻¹ • cross v w = M at *
  generalize (sinh c)⁻¹ • cross w u = K at *
  have ne : ∀ {x : V} {z z' : ℍ}, bil x (vec z) = 0 → 0 < bil x (vec z') → z ≠ z' := by
    rintro x z _ h h' rfl
    exact h'.ne' h
  let P : Fin 6 → ℍ := ![P₀, P₁, P₂, P₃, P₄, P₅]
  let n : Fin 6 → V := ![u, L, v, M, w, K]
  have hnorm : ∀ i, bil (n i) (n i) = 2 := by
    intro i
    fin_cases i
    exacts [F.hu, X3, hv, Y3, hw, Z3]
  have hleft : ∀ i, bil (n i) (vec (P i)) = 0 := by
    intro i
    fin_cases i
    exacts [u0, l1, v2, m3, w4, k5]
  have hright : ∀ i, bil (n i) (vec (P (i + 1))) = 0 := by
    intro i
    fin_cases i
    exacts [u1, l2, v3, m4, w5, k0]
  have hperp : ∀ i, bil (n i) (n (i + 1)) = 0 := by
    intro i
    fin_cases i
    exacts [(bil_comm _ _).trans X1, X2, (bil_comm _ _).trans Y1, Y2, (bil_comm _ _).trans Z1, Z2]
  have hnonneg : ∀ i j, 0 ≤ bil (n i) (vec (P j)) := by
    intro i j
    fin_cases i <;> fin_cases j
    exacts [u0.ge, u1.ge, u2.le, u3.le, u4.le, u5.le, l0.le, l1.ge, l2.ge, l3.le, l4.le, l5.le,
      v0.le, v1.le, v2.ge, v3.ge, v4.le, v5.le, m0.le, m1.le, m2.le, m3.ge, m4.ge, m5.le,
      w0.le, w1.le, w2.le, w3.le, w4.ge, w5.ge, k0.ge, k1.le, k2.le, k3.le, k4.le, k5.ge]
  have hne : ∀ i, P i ≠ P (i + 1) := by
    intro i
    fin_cases i
    exacts [ne k0 k1, ne u1 u2, ne l2 l3, ne v3 v4, ne m4 m5, ne w5 w0]
  let H : Hexagon := ⟨P, n, hnorm, hleft, hright, hperp, hnonneg, hne⟩
  have hl : ∀ {s t : ℝ}, 0 < s → 0 < t → -2 * cosh s = -2 * cosh t → s = t := fun h h' e =>
    cosh_strictMonoOn.injOn h.le h'.le (by linarith)
  obtain ⟨g1, g2, g3⟩ := H.gram
  exact ⟨H, hl (H.side_pos 1) ha (g1.symm.trans F.huv), hl (H.side_pos 3) hb (g2.symm.trans hvw),
    hl (H.side_pos 5) hc (g3.symm.trans F.hwu)⟩

end LeanPool.HyperbolicTrigonometry

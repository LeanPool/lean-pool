/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.Plane
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
Lemma 4.3 (Separation), proved.

The proof is in coordinates. For a rotation `g` about
`o` by a small angle, the four inequalities say that, seen from `o`, both `x` and `y` lie
within a small angle of the direction opposite to `p`. Writing `A_z = -⟨z - o, p - o⟩`
and `B_z = (z - o) × (p - o)`, this is `|B_z| ≤ |sin θ| · A_z`; together with
`|x - p| = |y - p|` it gives `|x - y| ≲ 2 |sin θ| · A_x / |p - o| ≲ 2 |g x - x|`.

The hypothesis `∠ x p y ≤ 2π/3` is not needed for this argument; it is kept
in the statement of `separation` and dropped in `separation'`.
-/

@[expose] public section

namespace RareDistances

/-- The inequality at the heart of Lemma 4.3, in terms of `A_x, B_x, A_y, B_y` and
`R = |p - o|²`, `X = |x - o|²`, `Y = |y - o|²`, `Z = |x - y|²`. -/
private theorem sep_real {c s Ax Bx Ay By R X Y Z : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (hc0 : 0 ≤ c) (hc1 : c < 1) (hs : s ^ 2 ≤ 1 / 10000)
    (hR : 0 < R)
    (hx1 : s * Bx < (1 - c) * Ax) (hx2 : -(s * Bx) < (1 - c) * Ax)
    (hy1 : s * By < (1 - c) * Ay) (hy2 : -(s * By) < (1 - c) * Ay)
    (hX : R * X = Ax ^ 2 + Bx ^ 2) (hY : R * Y = Ay ^ 2 + By ^ 2)
    (hZ : R * Z = (Ax - Ay) ^ 2 + (Bx - By) ^ 2)
    (hiso : X + 2 * Ax = Y + 2 * Ay) :
    0.16 * Z ≤ (2 - 2 * c) * X := by
  have h1c : 0 < 1 - c := sub_pos.2 hc1
  have hAx : 0 < Ax := by
    by_contra hcon
    rw [not_lt] at hcon
    linarith [mul_nonneg h1c.le (neg_nonneg.2 hcon)]
  have hAy : 0 < Ay := by
    by_contra hcon
    rw [not_lt] at hcon
    linarith [mul_nonneg h1c.le (neg_nonneg.2 hcon)]
  -- `t = |sin θ|`
  set t := |s| with ht
  have ht0 : 0 ≤ t := abs_nonneg s
  have ht2 : t ^ 2 = s ^ 2 := sq_abs s
  have hss : s ^ 2 = (1 - c) * (1 + c) := by linear_combination hcs
  have htpos : 0 < t := by
    rcases eq_or_lt_of_le ht0 with h0 | h0
    · exfalso
      have h00 : s ^ 2 = 0 := by rw [← ht2, ← h0]; ring
      have := mul_pos h1c (show 0 < 1 + c by linarith)
      linarith
    · exact h0
  have ht_small : t ^ 2 ≤ 1 / 10000 := ht2 ▸ hs
  -- `|B_z| ≤ t A_z`
  have hB : ∀ {A B : ℝ}, s * B < (1 - c) * A → -(s * B) < (1 - c) * A → 0 < A →
      |B| ≤ t * A := by
    intro A B h1 h2 hA
    have e1 : t * |B| < (1 - c) * A := by
      rw [ht, ← abs_mul]
      exact abs_lt.2 ⟨by linarith, h1⟩
    have e2 : t * |B| * (1 + c) < t ^ 2 * A := by
      have : (1 - c) * A * (1 + c) = t ^ 2 * A := by rw [ht2, hss]; ring
      rw [← this]
      exact mul_lt_mul_of_pos_right e1 (by linarith)
    have e3 : |B| * (1 + c) < t * A := by
      by_contra hcon
      rw [not_lt] at hcon
      have := mul_le_mul_of_nonneg_left hcon htpos.le
      linarith
    linarith [abs_nonneg B, mul_nonneg (abs_nonneg B) hc0]
  have hBx : |Bx| ≤ t * Ax := hB hx1 hx2 hAx
  have hBy : |By| ≤ t * Ay := hB hy1 hy2 hAy
  have hE : |Bx - By| ≤ t * (Ax + Ay) := by
    calc |Bx - By| ≤ |Bx| + |By| := abs_sub _ _
      _ ≤ t * (Ax + Ay) := by linarith
  have hF : |Bx + By| ≤ t * (Ax + Ay) := by
    calc |Bx + By| ≤ |Bx| + |By| := abs_add_le _ _
      _ ≤ t * (Ax + Ay) := by linarith
  -- `|x - p| = |y - p|` makes `A_y - A_x` much smaller than `B_x - B_y`
  have hDEF : (Ay - Ax) * (Ax + Ay + 2 * R) = (Bx - By) * (Bx + By) := by
    linear_combination hX - hY - R * hiso
  have hSR : 0 < Ax + Ay + 2 * R := by linarith
  have hD : |Ay - Ax| ≤ t * |Bx - By| := by
    have e1 : |Ay - Ax| * (Ax + Ay + 2 * R) = |Bx - By| * |Bx + By| := by
      rw [← abs_mul (Bx - By), ← hDEF, abs_mul, abs_of_pos hSR]
    by_contra hcon
    rw [not_le] at hcon
    have e2 := mul_lt_mul_of_pos_right hcon hSR
    have e3 := mul_le_mul_of_nonneg_left hF (abs_nonneg (Bx - By))
    have e4 : 0 ≤ t * |Bx - By| * R := mul_nonneg (mul_nonneg ht0 (abs_nonneg _)) hR.le
    linarith
  have hD2 : |Ay - Ax| ≤ t ^ 2 * (Ax + Ay) := by
    calc |Ay - Ax| ≤ t * |Bx - By| := hD
      _ ≤ t * (t * (Ax + Ay)) := mul_le_mul_of_nonneg_left hE ht0
      _ = t ^ 2 * (Ax + Ay) := by ring
  have hS : (Ax + Ay) * (1 - t ^ 2) ≤ 2 * Ax := by
    have := le_abs_self (Ay - Ax)
    linarith
  -- `R |x - y|² ≤ (1 + t²) t² (A_x + A_y)²`
  have e1 : (Ax - Ay) ^ 2 ≤ t ^ 2 * (Bx - By) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg (Ay - Ax)) hD 2
    rw [sq_abs (Ay - Ax), mul_pow, sq_abs (Bx - By)] at h
    have hsw : (Ax - Ay) ^ 2 = (Ay - Ax) ^ 2 := by ring
    rw [hsw]
    exact h
  have e2 : (Bx - By) ^ 2 ≤ (t * (Ax + Ay)) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg (Bx - By)) hE 2
    rwa [sq_abs] at h
  have hZ' : R * Z ≤ (1 + t ^ 2) * (t * (Ax + Ay)) ^ 2 := by
    have := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)
    linarith
  -- `(A_x + A_y)² (1 - t²)² ≤ 4 A_x²`
  have h1t : 0 < 1 - t ^ 2 := by linarith
  have hS2 : ((Ax + Ay) * (1 - t ^ 2)) ^ 2 ≤ (2 * Ax) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) h1t.le) hS 2
  -- numerical step: `0.64 (1 + t²) ≤ (1 - t²)²`
  have hnum : 0.64 * (1 + t ^ 2) ≤ (1 - t ^ 2) ^ 2 := by linarith [sq_nonneg (t ^ 2)]
  -- `0.16 (1 + t²) t² (A_x + A_y)² ≤ t² A_x²`
  have hkey : 0.16 * ((1 + t ^ 2) * (t * (Ax + Ay)) ^ 2) ≤ t ^ 2 * Ax ^ 2 := by
    have h1 : 0 ≤ t ^ 2 * (1 + t ^ 2) := by positivity
    have h2 := mul_le_mul_of_nonneg_left hS2 h1
    have h3 : 0 ≤ t ^ 2 * Ax ^ 2 := by positivity
    have h4 := mul_le_mul_of_nonneg_left hnum h3
    have h5 : (0.16 * ((1 + t ^ 2) * (t * (Ax + Ay)) ^ 2)) * (1 - t ^ 2) ^ 2 ≤
        (t ^ 2 * Ax ^ 2) * (1 - t ^ 2) ^ 2 := by linarith
    exact le_of_mul_le_mul_right h5 (pow_pos h1t 2)
  -- `t² A_x² ≤ (2 - 2c) R X`
  have hlow : t ^ 2 * Ax ^ 2 ≤ (2 - 2 * c) * (R * X) := by
    rw [hX, ht2, hss]
    have h1 : (1 - c) * (1 + c) ≤ 2 - 2 * c := by linarith [sq_nonneg (1 - c)]
    have h2 : 0 ≤ Ax ^ 2 := sq_nonneg _
    have h3 : 0 ≤ Bx ^ 2 := sq_nonneg _
    have h4 : 0 ≤ 2 - 2 * c := by linarith
    calc (1 - c) * (1 + c) * Ax ^ 2 ≤ (2 - 2 * c) * Ax ^ 2 := mul_le_mul_of_nonneg_right h1 h2
      _ ≤ (2 - 2 * c) * (Ax ^ 2 + Bx ^ 2) := by linarith [mul_nonneg h4 h3]
  have hfin : R * (0.16 * Z) ≤ R * ((2 - 2 * c) * X) := by linarith
  exact le_of_mul_le_mul_left hfin hR

/-- Lemma 4.3 for the rotation `z ↦ (c + i s) z` about the origin, in real coordinates. -/
private theorem sep_coord {c s x1 x2 y1 y2 p1 p2 : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hs : s ^ 2 ≤ 1 / 10000)
    (hxy : (x1 - p1) ^ 2 + (x2 - p2) ^ 2 = (y1 - p1) ^ 2 + (y2 - p2) ^ 2)
    (h1 : (x1 - (c * p1 - s * p2)) ^ 2 + (x2 - (c * p2 + s * p1)) ^ 2 <
      (x1 - p1) ^ 2 + (x2 - p2) ^ 2)
    (h2 : (c * x1 - s * x2 - p1) ^ 2 + (c * x2 + s * x1 - p2) ^ 2 <
      (x1 - p1) ^ 2 + (x2 - p2) ^ 2)
    (h3 : (y1 - (c * p1 - s * p2)) ^ 2 + (y2 - (c * p2 + s * p1)) ^ 2 <
      (y1 - p1) ^ 2 + (y2 - p2) ^ 2)
    (h4 : (c * y1 - s * y2 - p1) ^ 2 + (c * y2 + s * y1 - p2) ^ 2 <
      (y1 - p1) ^ 2 + (y2 - p2) ^ 2) :
    0.16 * ((x1 - y1) ^ 2 + (x2 - y2) ^ 2) ≤
      (c * x1 - s * x2 - x1) ^ 2 + (c * x2 + s * x1 - x2) ^ 2 := by
  -- the two conditions on a point `(z1, z2)`, in terms of `A` and `B`
  have cond1 : ∀ z1 z2 : ℝ,
      (z1 - (c * p1 - s * p2)) ^ 2 + (z2 - (c * p2 + s * p1)) ^ 2 <
        (z1 - p1) ^ 2 + (z2 - p2) ^ 2 →
      -(s * (z2 * p1 - z1 * p2)) < (1 - c) * -(z1 * p1 + z2 * p2) := by
    intro z1 z2 h
    have e : (z1 - (c * p1 - s * p2)) ^ 2 + (z2 - (c * p2 + s * p1)) ^ 2 -
        ((z1 - p1) ^ 2 + (z2 - p2) ^ 2) = (c ^ 2 + s ^ 2 - 1) * (p1 ^ 2 + p2 ^ 2) +
          2 * ((1 - c) * (z1 * p1 + z2 * p2) - s * (z2 * p1 - z1 * p2)) := by ring
    rw [hcs] at e
    linarith
  have cond2 : ∀ z1 z2 : ℝ,
      (c * z1 - s * z2 - p1) ^ 2 + (c * z2 + s * z1 - p2) ^ 2 <
        (z1 - p1) ^ 2 + (z2 - p2) ^ 2 →
      s * (z2 * p1 - z1 * p2) < (1 - c) * -(z1 * p1 + z2 * p2) := by
    intro z1 z2 h
    have e : (c * z1 - s * z2 - p1) ^ 2 + (c * z2 + s * z1 - p2) ^ 2 -
        ((z1 - p1) ^ 2 + (z2 - p2) ^ 2) = (c ^ 2 + s ^ 2 - 1) * (z1 ^ 2 + z2 ^ 2) +
          2 * ((1 - c) * (z1 * p1 + z2 * p2) + s * (z2 * p1 - z1 * p2)) := by ring
    rw [hcs] at e
    linarith
  have hx1 := cond2 x1 x2 h2
  have hx2 := cond1 x1 x2 h1
  have hy1 := cond2 y1 y2 h4
  have hy2 := cond1 y1 y2 h3
  have hR : 0 < p1 ^ 2 + p2 ^ 2 := by
    rcases eq_or_lt_of_le (add_nonneg (sq_nonneg p1) (sq_nonneg p2)) with h0 | h0
    · exfalso
      have hp1 : p1 = 0 :=
        pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith [sq_nonneg p1, sq_nonneg p2])
      have hp2 : p2 = 0 :=
        pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith [sq_nonneg p1, sq_nonneg p2])
      rw [hp1, hp2] at hx1
      simp at hx1
    · exact h0
  have key := sep_real (c := c) (s := s) (Ax := -(x1 * p1 + x2 * p2)) (Bx := x2 * p1 - x1 * p2)
    (Ay := -(y1 * p1 + y2 * p2)) (By := y2 * p1 - y1 * p2) (R := p1 ^ 2 + p2 ^ 2)
    (X := x1 ^ 2 + x2 ^ 2) (Y := y1 ^ 2 + y2 ^ 2) (Z := (x1 - y1) ^ 2 + (x2 - y2) ^ 2)
    hcs hc0 hc1 hs hR hx1 hx2 hy1 hy2 (by ring) (by ring) (by ring) (by linarith)
  have e : (c * x1 - s * x2 - x1) ^ 2 + (c * x2 + s * x1 - x2) ^ 2 =
      (2 - 2 * c) * (x1 ^ 2 + x2 ^ 2) + (c ^ 2 + s ^ 2 - 1) * (x1 ^ 2 + x2 ^ 2) := by ring
  rw [e, hcs]
  linarith

theorem norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- **Lemma 4.3**, without the hypothesis on the angle `∠ x p y`. -/
theorem separation' {p x y a b : ℂ} {r θ : ℝ} (hx : dist x p = r) (hy : dist y p = r)
    (ha : a = Complex.exp (θ * Complex.I)) (hθ : |θ| ≤ 0.01) (hg : a ≠ 1 ∨ b ≠ 0)
    (h1 : dist x (a * p + b) < r) (h2 : dist (a * x + b) p < r)
    (h3 : dist y (a * p + b) < r) (h4 : dist (a * y + b) p < r) :
    0.4 * dist x y ≤ dist (a * x + b) x := by
  have sq_lt : ∀ {u v : ℂ}, dist u v < r → ‖u - v‖ ^ 2 < r ^ 2 := by
    intro u v h
    rw [dist_eq_norm] at h
    exact pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num)
  by_cases ha1 : a = 1
  · -- a translation: impossible, by the parallelogram law
    exfalso
    have hb : b ≠ 0 := hg.resolve_left (not_not.2 ha1)
    rw [ha1, one_mul] at h1 h2
    have e1 := sq_lt h1
    have e2 := sq_lt h2
    have e0 : ‖x - p‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm, hx]
    have hbpos : 0 < ‖b‖ ^ 2 := pow_pos (norm_pos_iff.2 hb) 2
    rw [norm_sq_eq] at e0 e1 e2 hbpos
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im] at e0 e1 e2
    linarith
  · -- a rotation about `o`
    have h1a : (1 : ℂ) - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha1)
    set o : ℂ := b / (1 - a) with ho
    have hob : o * (1 - a) = b := div_mul_cancel₀ b h1a
    have hmove : ∀ z : ℂ, a * z + b = a * (z - o) + o := fun z => by rw [← hob]; ring
    -- `c = cos θ`, `s = sin θ`
    have hre : a.re = Real.cos θ := by rw [ha, Complex.exp_ofReal_mul_I_re]
    have him : a.im = Real.sin θ := by rw [ha, Complex.exp_ofReal_mul_I_im]
    have hcs : a.re ^ 2 + a.im ^ 2 = 1 := by rw [hre, him]; exact Real.cos_sq_add_sin_sq θ
    have hθ' := abs_le.1 hθ
    have hc0 : 0 ≤ a.re := by
      rw [hre]
      exact Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
    have hs : a.im ^ 2 ≤ 1 / 10000 := by
      rw [him]
      have h := Real.abs_sin_le_abs (x := θ)
      have h' : |Real.sin θ| ≤ 0.01 := h.trans hθ
      have := pow_le_pow_left₀ (abs_nonneg _) h' 2
      rw [sq_abs] at this
      have h2 : (0.01 : ℝ) ^ 2 = 1 / 10000 := by norm_num
      rw [h2] at this
      exact this
    have hc1 : a.re < 1 := by
      have hle : a.re ≤ 1 :=
        (abs_le_of_sq_le_sq' (by linarith [sq_nonneg a.im] : a.re ^ 2 ≤ 1 ^ 2) zero_le_one).2
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exfalso
        have him0 : a.im = 0 := by
          have : a.im ^ 2 = 0 := by rw [h] at hcs; linarith
          exact pow_eq_zero_iff (two_ne_zero) |>.1 this
        exact ha1 (Complex.ext (by simpa using h) (by simpa using him0))
    -- the six norms, in coordinates relative to `o`
    have N1 : ∀ u v : ℂ, ‖u - (a * v + b)‖ ^ 2 =
        ((u - o).re - (a.re * (v - o).re - a.im * (v - o).im)) ^ 2 +
          ((u - o).im - (a.re * (v - o).im + a.im * (v - o).re)) ^ 2 := by
      intro u v
      rw [hmove, norm_sq_eq]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im]
      ring
    have N2 : ∀ u v : ℂ, ‖a * u + b - v‖ ^ 2 =
        (a.re * (u - o).re - a.im * (u - o).im - (v - o).re) ^ 2 +
          (a.re * (u - o).im + a.im * (u - o).re - (v - o).im) ^ 2 := by
      intro u v
      rw [hmove, norm_sq_eq]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im]
      ring
    have N3 : ∀ u v : ℂ, ‖u - v‖ ^ 2 =
        ((u - o).re - (v - o).re) ^ 2 + ((u - o).im - (v - o).im) ^ 2 := by
      intro u v
      rw [norm_sq_eq]
      simp only [Complex.sub_re, Complex.sub_im]
      ring
    have e0x : ‖x - p‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm, hx]
    have e0y : ‖y - p‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm, hy]
    have f1 := sq_lt h1
    have f2 := sq_lt h2
    have f3 := sq_lt h3
    have f4 := sq_lt h4
    rw [← e0x, N1, N3] at f1
    rw [← e0x, N2, N3] at f2
    rw [← e0y, N1, N3] at f3
    rw [← e0y, N2, N3] at f4
    have hxy : ((x - o).re - (p - o).re) ^ 2 + ((x - o).im - (p - o).im) ^ 2 =
        ((y - o).re - (p - o).re) ^ 2 + ((y - o).im - (p - o).im) ^ 2 := by
      rw [← N3, ← N3, e0x, e0y]
    have key := sep_coord hcs hc0 hc1 hs hxy f1 f2 f3 f4
    rw [← N3 x y, ← N2 x x] at key
    rw [dist_eq_norm, dist_eq_norm]
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (norm_nonneg _) ?_
    rw [mul_pow]
    have h04 : (0.4 : ℝ) ^ 2 = 0.16 := by norm_num
    rw [h04]
    exact key

/-- **Lemma 4.3.** Let `x`, `y` be distinct points at distance `r` from `p` with
`∠ x p y ≤ 2π/3`, and let `g : z ↦ a * z + b` be a non-trivial translation, or a rotation
by an angle `θ` with `0 < |θ| ≤ 0.01`. If `|x - g p|`, `|g x - p|`, `|y - g p|` and
`|g y - p|` are all less than `r`, then `|g x - x| ≥ 0.4 |x - y|`. -/
theorem separation {p x y a b : ℂ} {r θ : ℝ} (hx : dist x p = r) (hy : dist y p = r)
    (_hxy : x ≠ y) (_hangle : -(r ^ 2) / 2 ≤ inner ℝ (x - p) (y - p))
    (ha : a = Complex.exp (θ * Complex.I)) (hθ : |θ| ≤ 0.01) (hg : a ≠ 1 ∨ b ≠ 0)
    (h1 : dist x (a * p + b) < r) (h2 : dist (a * x + b) p < r)
    (h3 : dist y (a * p + b) < r) (h4 : dist (a * y + b) p < r) :
    0.4 * dist x y ≤ dist (a * x + b) x :=
  separation' hx hy ha hθ hg h1 h2 h3 h4

end RareDistances

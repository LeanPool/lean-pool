/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Propagate

/-!
# Integer evaluation of the interval growth rate

Use the common denominator `6 s (lo-k)² (7 hi-4 k)`, where `s` is the input
scale. The last subtraction can truncate at zero because an upper bound suffices.
-/

public section

namespace Lieb.Tableau

variable {lo hi k s : ℕ}

/-- Value of a numerator and denominator pair. -/
@[expose] noncomputable def ratio (r : ℕ × ℕ) : ℝ := (r.1 : ℝ) / r.2

/-- The three alternatives of the interval growth estimate, with a common
denominator. The inputs `A U G` have a common scale `s`. -/
@[expose] def rateNat (lo hi s A U G k : ℕ) : ℕ × ℕ :=
  let gap := lo - k
  let d := 7 * hi - 4 * k
  let x := 6 * k * lo * A * d
  let y := 6 * (k * s + A * lo) * gap * d
  let z := (6 * U * lo ^ 2 + 8 * k * gap * s) * d -
    (s * lo * (lo - 1) * d + 24 * G * hi * lo ^ 2)
  (min x (min y z), 6 * s * gap ^ 2 * d)

theorem rateNat_pos (h : lo ≤ hi) (hk : k < lo) (hs : 0 < s) (A U G : ℕ) :
    0 < (rateNat lo hi s A U G k).2 := by
  have hgap : 0 < lo - k := Nat.sub_pos_of_lt hk
  have hd : 0 < 7 * hi - 4 * k := by omega
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hs) (pow_pos hgap 2)) hd

private theorem scale_first {a b k s : ℝ} (ha : 0 < a) (hg : 0 < a - k)
    (hs : 0 < s) (A : ℝ) :
    k / a * (A / s) / (1 - k / a) ^ 2 * (6 * s * (a-k)^2 * (7*b-4*k)) =
      6 * k * a * A * (7*b-4*k) := by
  rw [show 1 - k / a = (a - k) / a by field_simp]
  field_simp

private theorem scale_second {a b k s : ℝ} (ha : 0 < a) (hg : 0 < a - k)
    (hs : 0 < s) (A : ℝ) :
    (k / a + A / s) / (1 - k / a) * (6 * s * (a-k)^2 * (7*b-4*k)) =
      6 * (k*s+A*a) * (a-k) * (7*b-4*k) := by
  rw [show 1 - k / a = (a - k) / a by field_simp]
  field_simp

private theorem scale_third {a b k s : ℝ} (ha : 0 < a) (hb : 0 < b) (hg : 0 < a - k)
    (hd : 0 < 7 * b - 4 * k) (hs : 0 < s) (U G : ℝ) :
    ((U / s - 1 / 6 + 1 / (6 * a) - 4 * (G / s) / (7 - 4 * (k / b))) / (1 - k / a)^2 +
      4 * (k / a) / (3 * (1 - k / a))) * (6 * s * (a-k)^2 * (7*b-4*k)) =
      (6 * U * a^2 + 8*k*(a-k)*s) * (7*b-4*k) -
        (s*a*(a-1)*(7*b-4*k) + 24*G*b*a^2) := by
  rw [show 1 - k / a = (a - k) / a by field_simp,
    show 7 - 4 * (k / b) = (7*b-4*k)/b by field_simp]
  field_simp
  ring

private theorem cast_sub_upper (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rw [sub_le_iff_le_add, ← Nat.cast_add]
  exact Nat.cast_le.2 (by omega)

theorem intervalRate_le_rateNat (h : lo ≤ hi) (hk : k < lo) (hs : 0 < s) (A U G : ℕ) :
    intervalRate lo hi (A / (s : ℝ)) (U / (s : ℝ)) (G / (s : ℝ)) k ≤
      ratio (rateNat lo hi s A U G k) := by
  have hd : 4 * k < 7 * hi := by omega
  have hd' : (0 : ℝ) < 7 * hi - 4 * k := sub_pos.2 (by exact_mod_cast hd)
  have hg : (0 : ℝ) < lo - (k : ℝ) := sub_pos.2 (Nat.cast_lt.2 hk)
  have ha : (0 : ℝ) < lo := by exact_mod_cast (show 0 < lo by omega)
  have hb : (0 : ℝ) < hi := by exact_mod_cast (show 0 < hi by omega)
  have hs' : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have dd := Nat.cast_pos (α := ℝ) |>.mpr (rateNat_pos h hk hs A U G)
  rw [ratio, le_div_iff₀ dd, intervalRate, growthRate, min_mul_of_nonneg _ _ dd.le,
    min_mul_of_nonneg _ _ dd.le]
  simp only [rateNat, Nat.cast_min]
  refine min_le_min ?_ (min_le_min ?_ ?_)
  · push_cast [Nat.cast_sub hk.le, Nat.cast_sub hd.le]
    exact (scale_first (b := hi) ha hg hs' A).le
  · push_cast [Nat.cast_sub hk.le, Nat.cast_sub hd.le]
    exact (scale_second (b := hi) ha hg hs' A).le
  · refine le_trans ?_ (cast_sub_upper _ _)
    push_cast [Nat.cast_sub hk.le, Nat.cast_sub hd.le, Nat.cast_sub (show 1 ≤ lo by omega)]
    exact (scale_third ha hb hg hd' hs' U G).le

end Lieb.Tableau

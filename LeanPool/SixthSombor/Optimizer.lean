/-
Copyright (c) 2026 Vova Osmuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vova Osmuk
-/
module

public import LeanPool.SixthSombor.NoTie
public import LeanPool.SixthSombor.Slopes

/-!
The optimal hub count lies in the lower half of the admissible range.
Two separated maximizers would contradict the slope inequality for g.
The remaining possibility of adjacent maximizers is excluded by no_tie.
-/

@[expose] public section


namespace SixthSombor

/-- Reflecting the hub count preserves the number of crossing edges and
improves their weight if the hubs are in the majority. -/
theorem best_half {n i : ℕ} (_hn : 3 ≤ n) (hi : Best n i) : i ≤ n - i := by
  by_contra! h
  obtain ⟨hi₁, hi₂, hm⟩ := hi
  have hc := hm (n-i) (by omega) (by omega)
  have he : ((n-i : ℕ) : ℝ) = (n : ℝ) - i := Nat.cast_sub hi₂.le
  have hlt : ((n-i : ℕ) : ℝ) < i := by exact_mod_cast h
  have hle : (i : ℝ) ≤ (n : ℝ) - 1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast hi₂
  have hQ := Q_strict (by positivity) hlt hle
  have hx : 0 < (i : ℝ) * ((n : ℝ) - i) :=
    mul_pos (by positivity) (sub_pos.mpr (by exact_mod_cast hi₂))
  unfold candidate g at hc
  rw [he] at hc hQ
  linarith only [hc, mul_lt_mul_of_pos_left hQ hx]

/-- At three arguments a strict decrease in the factor n-x makes a flat
maximum impossible, provided the last value of g is positive. -/
private theorem slope_obstruction {n x y z u v w : ℝ}
    (hxy : x < y) (hyz : y < z) (hzn : z < n) (hw : 0 < w)
    (huv : (n - y) * v ≤ (n - x) * u) (hvw : (n - y) * v ≤ (n - z) * w) :
    v < w ∧ (v-u) * (z-y) < (w-v) * (y-x) := by
  have hv : v < w := by
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr (hyz.trans hzn).le)
    exact hvw.trans_lt (mul_lt_mul_of_pos_right (by linarith only [hyz]) hw)
  refine ⟨hv, ?_⟩
  have h₁ : (n - x) * (v-u) ≤ v * (y-x) := by linarith only [huv]
  have h₂ : v * (z-y) ≤ (n - z) * (w-v) := by linarith only [hvw]
  have h₃ : (n - z) * (w-v) < (n - x) * (w-v) :=
    mul_lt_mul_of_pos_right (by linarith only [hxy, hyz]) (sub_pos.mpr hv)
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr (hxy.trans (hyz.trans hzn)).le)
  linarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hyz.le),
    mul_lt_mul_of_pos_right (h₂.trans_lt h₃) (sub_pos.mpr hxy)]

private theorem best_not_lt {n i j : ℕ} (hn : 3 ≤ n) (hi : Best n i) (hj : Best n j) :
    ¬ i < j := by
  intro hij
  have hjh := best_half hn hj
  obtain ⟨hi₁, hi₂, him⟩ := hi
  obtain ⟨hj₁, hj₂, hjm⟩ := hj
  have hj₃ : j < n - 1 := by omega
  by_cases hadj : j = i + 1
  · subst j
    exact no_tie hi₁ hj₃ (le_antisymm (hjm i hi₁ hi₂) (him _ hj₁ hj₂))
  have hyj : i + 1 < j := by omega
  have hy₁ : 1 ≤ i + 1 := by omega
  have hy₂ := hyj.trans hj₂
  have hjD : (j : ℝ) < (n : ℝ) - 1 := by
    rw [lt_sub_iff_add_lt]
    exact_mod_cast (show j + 1 < n by omega)
  have hpos : 0 < g ((n : ℝ) - 1) j := by
    have hQ := Q_strict (by positivity) hjD le_rfl
    have hz : Q ((n : ℝ) - 1) ((n : ℝ) - 1) = 0 := by simp [Q, F]
    rw [hz] at hQ
    exact mul_pos (by positivity) hQ
  have hxy : (i : ℝ) < ((i+1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self i
  have hyz : ((i+1 : ℕ) : ℝ) < (j : ℝ) := by exact_mod_cast hyj
  have hzn : (j : ℝ) < (n : ℝ) := by exact_mod_cast hj₂
  have h1 := him _ hy₁ hy₂
  have h2 := hjm _ hy₁ hy₂
  unfold candidate at h1 h2
  obtain ⟨hup, hstrict⟩ := slope_obstruction hxy hyz hzn hpos h1 h2
  exact hstrict.not_ge (slopes (by positivity) hxy hyz hjD.le hup)

/-- The optimizing number of hubs is unique, for every admissible order. -/
theorem best_unique {n i j : ℕ} (hn : 3 ≤ n) (hi : Best n i) (hj : Best n j) : i = j :=
  le_antisymm (le_of_not_gt (best_not_lt hn hj hi)) (le_of_not_gt (best_not_lt hn hi hj))

end SixthSombor

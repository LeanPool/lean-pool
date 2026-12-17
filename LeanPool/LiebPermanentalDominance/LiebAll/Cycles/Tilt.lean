/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Scalar
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.SupportProof
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Mesh
import Mathlib.Tactic.FieldSimp

/-! # Per-support growth of the tilted cycle coefficients

Normalize the squared weights by `n^l` and a chosen slope `β`. In
addition to the local bound `k+1 ≤ (l+2)/2`, the matching factor gives
a global bound by maximizing the cubic `x(1-x)^2`. We can therefore
bound every cycle count on the same mesh in the support fraction.
-/

public section

namespace LiebAll.Cycles.Mesh

open Bands Lieb Finset

variable {l k n J : ℕ} {β : ℝ}

/-- The normalized cycle coefficient after weighting the number of pairs by the tilt factor. -/
@[expose] noncomputable def tilted (n l k : ℕ) (β : ℝ) : ℝ :=
  normalized (n/2) l k * (((7/50)/β)^2)^k / (n:ℝ)^l

theorem tilted_nonneg (n l k : ℕ) (β : ℝ) : 0 ≤ tilted n l k β :=
  div_nonneg (mul_nonneg (normalized_nonneg ..) (pow_nonneg (sq_nonneg _) _))
    (pow_nonneg (Nat.cast_nonneg _) _)

/-- The factor connecting neighboring coefficients when one more pair is selected. -/
@[expose] noncomputable def pairFactor (J k : ℕ) : ℝ :=
  ((k:ℝ)+1) * (↑(J-k:ℕ) : ℝ) / J

theorem tilted_step (hn : 2 ≤ n) (hβ : 0 < β) (l k : ℕ) :
    tilted n (l+2) (k+1) β =
      ((l+1:ℝ)/(l+2)) * (225/(16*n:ℝ)) * tilted n (l+1) (k+1) β +
        ((pairFactor (n/2) k)^2 / ((l+2:ℝ)*β^2*(n:ℝ)^2)) * tilted n l k β := by
  have hj : 0 < n/2 := by omega
  have hp : 0 < n := by omega
  unfold tilted pairFactor
  rw [normalized_step hj]
  simp only [pow_succ _ k, pow_succ _ (l+1), pow_succ _ l]
  field_simp
  ring

theorem tilted_impossible (h : l < 2 * k) : tilted n l k β = 0 := by
  simp [tilted,normalized,derangementCount_zero h]

private theorem cubic_le {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    27*x*(y-x)^2 ≤ 4*y^3 := by
  nlinarith only [mul_nonneg (by linarith : 0 ≤ 4*y-3*x) (sq_nonneg (y-3*x))]

theorem pair_le_local (hJ : 0 < J) (hk : 2 * k ≤ l) :
    (pairFactor J k)^2 ≤ (l+2:ℝ)^2/4 := by
  have hk' : 2*(k:ℝ) ≤ l := by exact_mod_cast hk
  have hb : pairFactor J k ≤ (k:ℝ)+1 := by
    rw [pairFactor, div_le_iff₀ (Nat.cast_pos.mpr hJ)]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le ..)) (by positivity)
  rw [show (l+2:ℝ)^2/4 = ((l+2:ℝ)/2)^2 by ring]
  exact pow_le_pow_left₀ (by unfold pairFactor; positivity) (by linarith) _

theorem pair_le_global (hJ : 480 ≤ J) (hn : 2 * J ≤ n) (hk : 2 * k ≤ l) :
    (pairFactor J k)^2 ≤ 3/20 * (n:ℝ) * (l+2:ℝ)/4 := by
  have hp : (480:ℝ) ≤ J := by exact_mod_cast hJ
  have hn' : 2*(J:ℝ) ≤ n := by exact_mod_cast hn
  have hk' : 2*(k:ℝ) ≤ l := by exact_mod_cast hk
  by_cases h : k ≤ J
  · have hz : 0 < (J:ℝ) := by linarith
    have ha := cubic_le (show 0 ≤ (k : ℝ) + 1 by positivity)
      (show (k : ℝ) + 1 ≤ (J : ℝ) + 1 by exact_mod_cast Nat.succ_le_succ h)
    have hb := pow_le_pow_left₀ (show 0 ≤ (J:ℝ)+1 by positivity)
      (show (J:ℝ)+1 ≤ 481/480 * (J:ℝ) by linarith) 3
    have hc : ((k:ℝ)+1) * ((J:ℝ)-k)^2 ≤ 3/20 * (J:ℝ)^3 := by
      linarith only [ha,hb,pow_nonneg hz.le 3]
    rw [pairFactor, Nat.cast_sub h, div_pow, le_div_iff₀' (by norm_num)]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (k:ℝ)+1),
      mul_le_mul_of_nonneg_right (mul_le_mul hn'
        (show 2*((k:ℝ)+1) ≤ l+2 by linarith) (by positivity) (by positivity))
        (sq_nonneg (J:ℝ))]
  rw [pairFactor, Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero, mul_zero,
    zero_div, zero_pow (by decide : 2 ≠ 0)]
  positivity

theorem charCoeff_sq_le_tilted (p : Nat.Partition n) (hl : l ≤ n) (hn : 2 ≤ n)
    (hβ : 0 < β) (k : ℕ) :
    charCoeff p hl k (15/4) (matchCap n k) ^ 2 ≤
      (Tableau.supportMass p hl * (n:ℝ)^l) * tilted n l k β * (β^k)^2 := by
  have hp : 0 < n := by omega
  have he : 0 ≤ Tableau.supportMass p hl := by
    rw [← energy_charNorm]
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  by_cases hk : 2*k ≤ l
  · have h := mass_sq_le l k (charNorm p hl)
    rw [energy_charNorm] at h
    rw [charCoeff, mul_pow]
    apply le_trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
    have hJ : 0 < n/2 := by omega
    have hf := Nat.factorial_pos l
    unfold tilted normalized matchCap
    conv in ((15/4:ℝ)^2)^l => rw [← Nat.sub_add_cancel hk]
    rw [pow_add, pow_mul]
    simp only [mul_pow, div_pow, ← pow_mul]
    exact le_of_eq (by field_simp; ring)
  rw [charCoeff, mass_impossible _ (by omega), mul_zero, zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (mul_nonneg (mul_nonneg he (by positivity)) (tilted_nonneg ..)) (sq_nonneg _)

end LiebAll.Cycles.Mesh

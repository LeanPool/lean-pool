/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootNumbers

/-! Counting colors and combining the cut with the inverse-gap response. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Spectral Equiv Finset Gap

variable {u a i : ℕ}

namespace Size
variable (h : Size u)
include h

theorem pow {i j : ℕ} (le : i ≤ j) : u ^ i ≤ u ^ j := Nat.pow_le_pow_right h.pos le
theorem grow_nat {i j : ℕ} (lt : i < j) : 10000 * u ^ i ≤ u ^ j := by exact_mod_cast h.grow lt

theorem rank_budget : (u ^ 325) ^ 2 + 1 ≤ u ^ 651 := by
  have p := h.grow_nat (by decide : 650 < 651)
  have q := pow_pos h.pos 650
  rw [← pow_mul, show 325 * 2 = 650 by decide]
  omega

private def paletteBaseDegree : ℕ := 1700 + 330 + 651
private def paletteDegree : ℕ := paletteBaseDegree + 1

theorem palette (lim : a ≤ speed u u) :
    (2 * (a * u ^ 330 * u ^ 651) + 1) ^ (u ^ 651 * u ^ 651) ≤ 2 ^ (u ^ 1320) := by
  have lo : (paletteDegree + 1) ≤ u := (by decide : (paletteDegree + 1) ≤ 10000).trans h.lower
  have p := h.pos
  have d : 2 * (a * u ^ 330 * u ^ 651) + 1 ≤ u ^ paletteDegree * 2 ^ u := by
    calc
      _ ≤ 2 * (speed u u * u ^ 330 * u ^ 651) + 1 := by gcongr
      _ = 2 * (u ^ paletteBaseDegree * 2 ^ u) + 1 := by unfold speed paletteBaseDegree; ring
      _ ≤ u * (u ^ paletteBaseDegree * 2 ^ u) := by
        have three : 3 ≤ u := (by decide : 3 ≤ 10000).trans h.lower
        have m := Nat.mul_le_mul_right (u ^ paletteBaseDegree * 2 ^ u) three
        have n : 0 < u ^ paletteBaseDegree * 2 ^ u := by positivity
        omega
      _ = _ := by rw [paletteDegree, pow_succ']; ring
  have b : u ^ paletteDegree * 2 ^ u ≤ 2 ^ (u ^ 2) := by
    calc
      _ ≤ (2 ^ u) ^ paletteDegree * 2 ^ u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
          Nat.lt_two_pow_self.le _)
      _ = 2 ^ ((paletteDegree + 1) * u) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by rw [sq]; exact Nat.mul_le_mul_right _ lo)
  refine (Nat.pow_le_pow_left (d.trans b) _).trans ?_
  rw [← pow_mul, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (h.pow (by decide : 2 + 651 + 651 ≤ 1320))

theorem start_budget :
    2 * ((u : ℝ) ^ 1700) ^ 2 * (ρ u ^ 1710) ^ 2 ≤ ρ u ^ 10 := by
  rw [mul_assoc, ← mul_pow, h.adjust 1700 10, ← pow_mul, show 10 * 2 = 20 by decide]
  linarith only [h.tiny (by decide : 10 < 20), pow_nonneg h.rp.le 20]

theorem speed_pos (i) : 0 < speed u i := Nat.mul_pos (pow_pos h.pos _) (by positivity)

omit h

theorem speed_lo (i) : u ^ 1700 ≤ speed u i :=
  Nat.le_mul_of_pos_right _ (by positivity)

theorem speed_mono (hi : i ≤ u) : speed u i ≤ speed u u :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi)

theorem speed_bound (ab : u ^ 1700 ≤ a) : (u : ℝ) ^ 1700 ≤ a := by exact_mod_cast ab

end Size

variable {ι G : Type} [Fintype ι] [DecidableEq ι] {σ : G → Perm ι}
    {X : Finset G} {T : Finset (Perm ι)} {f v : ι → ℝ} {Q : Matrix ι ι ℝ}

theorem precision_cast (a u : ℕ) :
    ((↑(a * u ^ 330) : ℝ))⁻¹ = ρ u ^ 330 / a := by
  rw [Nat.cast_mul, Nat.cast_pow, mul_inv, ρ, inv_pow, div_eq_mul_inv, mul_comm]

theorem refine_set (h : Size u) (ab : u ^ 1700 ≤ a) (lim : a ≤ speed u u)
    (herm : Q.IsHermitian) (m : mass Q ≤ 1) (norm : len f ≤ 2)
    (ne : X.Nonempty) (ta : Alphabet T)
    (act : Tight f Q a (ρ u ^ 500) (letters σ X T))
    (base : Tight f Q ((u : ℝ) ^ 1700) (ρ u ^ 500) T) :
    ∃ Y ⊆ X, X.card ≤ 2 ^ (u ^ 1320) * Y.card ∧
      ∀ s ∈ letters σ Y T, (a : ℝ) ^ 2 * form Q (jump f s) ≤ 4 * ((u ^ 325 : ℕ) : ℝ)⁻¹ := by
  have up := h.pos
  have ap : 0 < a := (pow_pos up _).trans_le ab
  obtain ⟨P, c⟩ := select_cut herm m (by positivity) (pow_pos h.rp _) (by positivity) h.cut_budget
  obtain ⟨Y, sub, sz, good⟩ := c.refine ((by norm_num : (1 : ℝ) ≤ 10).trans h.slow)
    (Size.speed_bound ab) (by positivity) (by positivity) h.rank_budget (precision_cast a u)
    (pow_nonneg h.rp.le _) h.proj_budget norm ne ta act base
  exact ⟨Y, sub, sz.trans (Nat.mul_le_mul_right _ (h.palette lim)), good⟩

end BGT.Root

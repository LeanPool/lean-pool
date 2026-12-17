/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Retain

/-! # The second shift chooses its principal set after observing the vector -/

public section
namespace Lieb.Shift.Setup
open Real Finset Matrix Lieb.Frame Lieb.Response
open scoped ComplexOrder

variable {n : ℕ} {V : Mat n} {q : Fin n → ℝ}

theorem blocks (h : Setup V q) (hc : Calibrated) (w : Fin n → ℂ)
    (S : Finset (Fin n)) (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hu : ∀ i, t i ≤ 1) (hz : ∀ i ∈ S, t i = 0) :
    (-Phase.energy w + ∑ i ∈ S, f (‖(V *ᵥ w) i‖^2)) +
      log (thin (V * Vᴴ) t).permanent.re ≤ log (V * Vᴴ).permanent.re := by
  have ha := posSemidef_self_mul_conjTranspose V
  have hp := one_pos.trans_le (one_le_permanent_of_corr ha h.diag)
  have hr := one_pos.trans_le (one_le_permanent_of_corr (thin_psd V hu) (thin_diag h.diag ht))
  rw [le_log_iff_exp_le hp,exp_add,exp_log hr]
  have hs := Shift.subset hc h.diag w S
  have ht' := support h.diag Sᶜ ht hu (fun i hi => hz i (by simpa using hi))
  exact (mul_le_mul hs ht' hr.le ((exp_pos _).le.trans hs)).trans (permanent_block_le ha S)

theorem second_shift (h : Setup V q) (hc : Calibrated) (w : Fin n → ℂ) :
    κ * mass (V * Vᴴ) q - Phase.energy w +
      (∑ i, max (f (‖(V *ᵥ w) i‖^2) - L (q i)) 0) ≤ log (V * Vᴴ).permanent.re := by
  classical
  let y := fun i => f (‖(V *ᵥ w) i‖^2)
  let S := univ.filter fun i => L (q i) ≤ y i
  let t := fun i => if i ∈ S then (0:ℝ) else 1
  have ht (i) : 0 ≤ t i := by unfold t; split <;> simp
  have hu (i) : t i ≤ 1 := by unfold t; split <;> simp
  have hm := h.retain t ht hu le_rfl
  have hb := h.blocks hc w S (fun i => q i*t i) (fun i => mul_nonneg (h.pos i).le (ht i))
    (fun i => (mul_le_of_le_one_right (h.pos i).le (hu i)).trans (h.le i))
    (fun i hi => by simp [t,hi])
  have he : (∑ i, max (y i-L (q i)) 0) =
      (∑ i ∈ S, y i) - ∑ i, 1*L (q i)*(1-t i) := by
    have hs : univ.filter (fun i => i ∈ S) = S := by ext; simp
    conv_rhs => lhs; rw [← hs, sum_filter]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : L (q i) ≤ y i
    · simp [S,t,hi]
    · simp [S,t,hi,max_eq_right (sub_nonpos.mpr (le_of_not_ge hi))]
  change _ + (∑ i, max (y i - L (q i)) 0) ≤ _
  rw [he]
  change (-Phase.energy w + ∑ i ∈ S, y i) + _ ≤ _ at hb
  linarith only [hb,hm]

end Lieb.Shift.Setup

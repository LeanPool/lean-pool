/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200UnconditionalDigits

/-! # Near-capacity maximal-error coding for the true fixed-K read channel -/

@[expose] public section

namespace C200.Coding
open C200.Physical U3 Real Finset Filter
open scoped ENNReal Topology
noncomputable section

/-- Entropy of the actual side difference vector cannot exceed that of all
common-blank exports. This uses their actual deterministic projection. -/
theorem side_entropy_le {R k : ℕ} (u T : Fin R → ℝ) (hT : ∀ j, 0 < T j) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (d : ℕ) :
    shannon (directLaw R k d u T (sideProfile read)) ≤
      shannon (directLaw R (k + 1) d u T (shared blank read)) :=
  by
  let p := jointTable d u T blank read
  let row := fun s => ∑ a, p s a
  have pp (s a) : 0 ≤ p s a := ENNReal.toReal_nonneg
  have hrow (s) : row s = (directLaw R k d u T (sideProfile read) s).toReal :=
    joint_side_real d u T hT blank read s
  have bound (s) : row s * (-Real.log (row s)) ≤ ∑ a, p s a * (-Real.log (p s a)) :=
    by
    change (∑ a, p s a) * _ ≤ _
    rw [sum_mul]; apply sum_le_sum; intro a _
    have le : p s a ≤ row s := single_le_sum (fun a _ => pp s a) (mem_univ a)
    by_cases z : p s a = 0
    · simp [z]
    · exact
        mul_le_mul_of_nonneg_left
          (neg_le_neg (Real.log_le_log (lt_of_le_of_ne (pp s a) (Ne.symm z)) le)) (pp s a)
  rw [shannon, shannon, tsum_fintype, tsum_fintype]
  conv_lhs => arg 2; intro s; rw [← hrow]
  apply (sum_le_sum (fun s _ => bound s)).trans_eq
  rw [← Fintype.sum_prod_type']
  let V := directLaw R (k + 1) d u T (shared blank read)
  exact (reportCoordinates d k).sum_comp (fun y => (V y).toReal * (-Real.log (V y).toReal))

open Classical in
/-- On the true finite-K native channel, every positive rate (bits/original
site) strictly below one minus the conditional signed entropy rate has a
uniform, exponentially vanishing per-message error bound at every sufficiently
large depth. No supplied code, conditional list, oracle joint table, or
positive-capacity assumption is used for the achievability implication. -/
theorem true_native_near_capacity {R k : ℕ} (u T : Fin R → ℝ) (hT : ∀ j, 0 < T j)
    (blank : Fin R) (read : Fin (k + 1) → Fin R) :
    ∃ hj hd : ℝ,
      Tendsto (fun d => shannon (directLaw R (k + 1) d u T (shared blank read)) / d) atTop
          (𝓝 hj) ∧
        Tendsto (fun d => shannon (directLaw R k d u T (sideProfile read)) / d) atTop (𝓝 hd) ∧
          hd ≤ hj ∧
            ∀ rate : ℝ,
              0 < rate →
                rate < 1 - (hj - hd) / Real.log 2 →
                  ∃ c : ℝ,
                    0 < c ∧
                      ∀ᶠ d : ℕ in atTop,
                        ∃ w m : ℕ,
                          let F := GaloisField 2 w
                          rate * d ≤ (w : ℝ) * m ∧
                            Nat.card (Fin m → F) = 2 ^ (w * m) ∧
                              ∃ enc : (Fin m → F) → Fin d → Bool,
                                ∃ dec : (Fin (k + 1) → G d) → (Fin m → F),
                                  ∀ msg : Fin m → F,
                                    (∑' x : Fin d → Fin R → ℤ,
                                        if
                                            dec (exportCharge blank read (enc msg) x) ≠
                                              msg then
                                          thermalGrid R d u T x
                                        else 0) ≤
                                      ee (-(d : ℝ)) + ee (-c * d) :=
  by
  classical
  obtain ⟨hj, hd, jt, dt, typ⟩ := actual_typical_parameters u T hT blank read
  have dom : hd ≤ hj :=
    le_of_tendsto_of_tendsto' dt jt
      (fun d =>
        div_le_div_of_nonneg_right (side_entropy_le u T hT blank read d) (Nat.cast_nonneg d))
  refine ⟨hj, hd, jt, dt, dom, ?_⟩
  intro rate ratepos rex
  obtain ⟨ri, r1, r2⟩ := exists_between rex
  have hi := ratepos.trans r1
  obtain ⟨ro, r3, r4⟩ := exists_between ((div_lt_one hi).mpr r1)
  have ho := (div_pos ratepos hi).trans r3
  have below : rate < ri * ro := by rw [mul_comm]; exact (div_lt_iff₀ hi).mp r3
  have log2pos := Real.log_pos (by norm_num : 1 < (2 : ℝ))
  have slack : hj - hd < (1 - ri) * Real.log 2 :=
    (div_lt_iff₀ log2pos).mp (by linarith only [r2])
  obtain ⟨B, bl, bh⟩ := exists_between slack
  obtain ⟨P⟩ := typ B bl
  let τ : ℝ := (Real.log 2 - ri * Real.log 2 - B) / 4
  have ht : 0 < τ := by dsimp [τ]; nlinarith only [bh]
  have gap : ri * Real.log 2 + B + 2 * τ ≤ Real.log 2 := by dsimp [τ]; nlinarith only [bh]
  obtain ⟨c, hc, C, _, H⟩ :=
    native_at_rate hT P (by linarith only [dom, bl]) hi ho r4 below ht gap
  refine ⟨c, hc, ?_⟩
  filter_upwards [H] with d h
  let L := bitWindow d * C * P.n
  let w := ⌊ri * L⌋₊
  let m := ⌊ro * (d / L : ℕ)⌋₊
  obtain ⟨bits, number, go⟩ := h
  obtain ⟨Q⟩ := exists_digit u T hT τ L
  exact ⟨w, m, bits, number, go Q⟩

end
end C200.Coding

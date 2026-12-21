/-
Copyright (c) 2026 Christian Rolando. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Rolando
-/
/- Modified for Lean Pool. The upstream source is MIT-licensed.
The original MIT copyright and permission notice is reproduced in LeanPool/SturmianEnergy.lean.
-/
module

public import LeanPool.SturmianEnergy.Threshold
public import LeanPool.SturmianEnergy.Variance

/-! # Concrete controls for the Sturmian energy theorems -/

@[expose] public section

namespace SturmianEnergy.Audit

/-! ### Control examples in this module -/

/-- Control example 1: `s = 11, r = 5` gives `A*(11, 5) = {0, 2, 5, 8, 10}`, integer `1317`,
limiting variance `4263 / 512`, and unique optimum (`gcd(11, 4) = 1`). -/
theorem control_s11_r5_set :
    AStar 11 5 = ({0, 2, 5, 8, 10} : Finset ℕ) := by
  decide

theorem control_s11_r5_int :
    ∑ i ∈ AStar 11 5, 2 ^ i = 1317 := by
  rw [control_s11_r5_set]
  decide

theorem control_s11_r5_variance :
    V 1317 = (4263 : ℝ) / 512 := by
  unfold V
  have hsupp : binarySupport 1317 = ({0, 2, 5, 8, 10} : Finset ℕ) := by
    rw [← control_s11_r5_int, binarySupport_sum_two_pow, control_s11_r5_set]
  rw [hsupp]
  unfold H
  norm_num [Finset.sum_insert, Finset.filter_insert, Finset.filter_singleton, Finset.sum_singleton]

theorem control_s11_r5_unique {p : ℝ} (hp : 2 ≤ p) :
    ∃! A, Admissible 11 5 A ∧ ∀ B, Admissible 11 5 B → H p A ≤ H p B :=
  (theorem_T2 (by omega) (by omega) hp).mpr (by decide)

/-- Control example 2: `p = 3/2, s = 6, r = 4 (k = 2)` gives `A*(6, 4) = {0, 2, 4, 5}`,
its reflection `R_6(A*(6, 4)) = {0, 1, 3, 5}`, competitor `candB 2 = {0, 1, 4, 5}`,
and energy difference `H(3/2, {0, 1, 3, 5}) - H(3/2, {0, 1, 4, 5}) = 2 / 81`. -/
theorem control_p32_k2_sets :
    candA 2 = ({0, 2, 4, 5} : Finset ℕ) ∧
    R 6 (candA 2) = ({0, 1, 3, 5} : Finset ℕ) ∧
    candB 2 = ({0, 1, 4, 5} : Finset ℕ) := by
  decide

theorem control_p32_k2_gap :
    H ((3 : ℝ) / 2) ({0, 1, 3, 5} : Finset ℕ) - H ((3 : ℝ) / 2) ({0, 1, 4, 5} : Finset ℕ) =
      (2 : ℝ) / 81 := by
  have hsets := control_p32_k2_sets
  rw [← hsets.2.1, ← hsets.2.2]
  have hsub : candA 2 ⊆ Finset.range 6 := Finset.sdiff_subset
  rw [H_R ((3 : ℝ) / 2) hsub]
  rw [two_hole_energy_diff ((3 : ℝ) / 2) (by omega)]
  norm_num

/-- Control example 3: `r = 2` and `r = s` always give a unique minimizer for `p ≥ 2`. -/
theorem control_r_eq_2_unique {s : ℕ} (hs : 2 ≤ s) {p : ℝ} (hp : 2 ≤ p) :
    ∃! A, Admissible s 2 A ∧ ∀ B, Admissible s 2 B → H p A ≤ H p B :=
  (theorem_T2 (by omega) hs hp).mpr (by simp)

theorem control_r_eq_s_unique {s : ℕ} (hs : 2 ≤ s) {p : ℝ} (hp : 2 ≤ p) :
    ∃! A, Admissible s s A ∧ ∀ B, Admissible s s B → H p A ≤ H p B := by
  apply (theorem_T2 hs (le_refl s) hp).mpr
  have hcop : Nat.Coprime (s - 1 + 1) (s - 1) :=
    Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have heq : s - 1 + 1 = s := by omega
  rw [heq] at hcop
  exact hcop

/-- Control example 4: `gcd(6, 3) = 3 > 1` yields two distinct minimizers `{0, 2, 4, 5}` and
`{0, 1, 3, 5}`. -/
theorem control_s6_r4_two_minimizers {p : ℝ} (hp : 2 ≤ p) :
    AStar 6 4 ≠ R 6 (AStar 6 4) ∧
      ∀ A, (Admissible 6 4 A ∧ ∀ B, Admissible 6 4 B → H p A ≤ H p B) ↔
        (A = ({0, 2, 4, 5} : Finset ℕ) ∨ A = ({0, 1, 3, 5} : Finset ℕ)) := by
  have h := theorem_T2_two_minimizers (s := 6) (r := 4) (by omega) (by omega) hp (by decide)
  have h1 : AStar 6 4 = ({0, 2, 4, 5} : Finset ℕ) := by decide
  have h2 : R 6 (AStar 6 4) = ({0, 1, 3, 5} : Finset ℕ) := by decide
  refine ⟨h.1, fun A => ?_⟩
  rw [h.2 A, h2, h1]

end SturmianEnergy.Audit

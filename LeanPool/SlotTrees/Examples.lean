/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Exact
public import LeanPool.SlotTrees.Finite
public import LeanPool.SlotTrees.Tight

/-! # Exact witnesses at the unpadded sizes from the paper -/
@[expose] public section

namespace SlotTree
open Bins ThreeLists
noncomputable section

/-- No interpolation and no padding. Keep the exact optimum when
breaking ties between equal sizes. -/
theorem unpadded {j q t k : ℕ} (ht : 0 < t) (hq : 0 < q)
    (height : j + q = j * t) (size : slots (1 + t * (j * t + 1)) (j * t + 1) (t * q) = k * t) :
    Realizes (3 * k) (k + (q + 7) / 8) := by
  obtain ⟨m, P, hm, plan, D, A⟩ := grouping ht hq height
  have he := Nat.eq_of_mul_eq_mul_right ht (hm.trans size)
  subst m
  obtain ⟨G, hG⟩ := scale P
  have card : Fintype.card (Items k 0) = 3 * k := by simp [Items]; omega
  have opt := (exact_transfer hG ht plan D A).1
  let b := k + (q + 7) / 8 - 1
  have eq : b + 1 = k + (q + 7) / 8 := by unfold b; omega
  have yes : Packs (144 * G) (weights P G 0) (b + 1) := by rw [eq]; exact opt.1
  have no : ¬ Packs (144 * G) (weights P G 0) b :=
    fun h => by have : k + (q + 7) / 8 ≤ b := opt.2 h; omega
  obtain ⟨C, w, hw, hf, hs, hy, hn⟩ := distinct_instance (size_range hG)
    (fractional_core hG ht plan) yes no
  have kpos : 0 < k := by
    obtain ⟨A⟩ := A
    have := D _ A
    omega
  have hc := (hw (.inl (.inl (⟨0, kpos⟩ : Fin k)))).2
  rw [← eq]
  exact ⟨Items k 0, inferInstance, C, w, card, by omega, hw, hf, isLeast_of_prev hy hn,
    fun M => by rw [← card]; exact hs.optimal hw M⟩

/-- (b₀,b₁,b₂) = (2,14,98). This is not a violation of MIRUP. -/
theorem first_example : Realizes 4161 1388 :=
  unpadded (j := 1) (t := 2) (q := 1) (k := 1387)
    (by decide) (by decide) rfl (by decide)

/-- Number of labels in each list for t = 10, j = 1. -/
def tenLabels : ℕ :=
  97595869380004255787769214700138299815872442067465300017129045007 * 10 ^ 68 +
    83385543830493754871644696034590403115064908167846590844699891300819

/-- Exactly 3 * tenLabels distinct items, LP = tenLabels, OPT = LP + 2.
Only the slot-count recurrence is evaluated; no enumeration of items. -/
theorem gap_two : Realizes (3 * tenLabels) (tenLabels + 2) :=
  unpadded (j := 1) (t := 10) (q := 9) (k := tenLabels)
    (by decide) (by decide) rfl (by decide +kernel)

end
end SlotTree

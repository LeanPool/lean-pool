/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Tight

/-! # The pair and grouping theorems with arbitrary branching -/
@[expose] public section

namespace SlotTree
open Finset
noncomputable section

/-- Number of slots in n levels starting at depth r. -/
def slotCount (b : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, r => b r * (slotCount b n (r + 1) + 1)

/-- The hypothesis of (12), in multiplication form. Only r < h matters. -/
def Branching (b : ℕ → ℕ) (h t q : ℕ) :=
  ∀ r < h, t ∣ b r ∧ t * (h * (∑ i ∈ range r, b i) + q) ≤ b r

variable {b : ℕ → ℕ} {t q j H : ℕ}

theorem build_schedule (ht : 0 < t) (hq : 0 < q)
    (hb : Branching b (H + 1) t q) (n r : ℕ) (e : r + n = H + 1) :
    Builds t q H n ((H + 1) * (∑ i ∈ range r, b i)) (slotCount b n r) := by
  induction n generalizing r with
  | zero => exact point
  | succ n ih =>
    obtain ⟨div, fit⟩ := hb r (by omega)
    rw [slotCount]
    apply node (lt_of_lt_of_le (Nat.mul_pos ht (by omega)) fit) div fit
    have step := ih (r + 1) (by omega)
    rw [sum_range_succ, Nat.mul_add, Nat.mul_comm (H + 1) (b r)] at step
    exact step

/-- Theorem 7: every admissible schedule yields exact deficiency j(t-1). -/
theorem grouping_schedule (ht : 2 ≤ t) (hj : 0 < j)
    (hb : Branching b (j * t + 1) t (j * (t - 1))) :
    ∃ k, ∃ P : ThreeLists k, k * t = slotCount b (j * t + 1) 0 ∧
      P.Plan t ∧ P.deficit (j * (t - 1)) ∧ Nonempty (P.Matching (k - j * (t - 1))) := by
  have eq : j + j * (t - 1) = j * t := by
    rw [Nat.mul_sub, Nat.mul_one]
    have := Nat.le_mul_of_pos_right j (by omega : 0 < t)
    omega
  apply sharp (by omega) eq
  simpa using
    build_schedule (by omega) (Nat.mul_pos hj (by omega)) hb (j * t + 1) 0 (Nat.zero_add _)

/-- Theorem 3: pair adjacent ranks. -/
theorem pairing (hq : 0 < q) (hb : Branching b (2 * q + 1) 2 q) :
    ∃ k, ∃ P : ThreeLists k, k * 2 = slotCount b (2 * q + 1) 0 ∧
      P.Plan 2 ∧ P.deficit q ∧ Nonempty (P.Matching (k - q)) := by
  have hb' : Branching b (q * 2 + 1) 2 (q * (2 - 1)) := by simpa [Nat.mul_comm q 2] using hb
  simpa [Nat.mul_comm q 2] using grouping_schedule le_rfl hq hb'

end
end SlotTree

/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.U3.CodebookPacking

/-! # U3 Typical Packing -/

@[expose] public section
namespace U3
open Finset
noncomputable section
variable {d k : ℕ} {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]

/-- Noise mass for which the absolute coordinate falls outside the acceptance set for its side
differences. -/
def missed (p : G d → ℝ) (A : Side d k → Finset (G d)) :=
  ∑ s, ∑ a, if a∈A s then 0 else jointNoise p s a

/-- Noise mass for which adding displacement `t` to the absolute coordinate hits its
side-dependent acceptance set. -/
def rivalRisk (p : G d → ℝ) (A : Side d k → Finset (G d)) (t : G d) :=
  ∑ s, ∑ a, if a + t∈A s then jointNoise p s a else 0

theorem average_rival_volume (p : G d → ℝ) (A : Side d k → Finset (G d)) :
    (∑ t, rivalRisk p A t) = ∑ s, sideNoise p s * (A s).card := by
  unfold rivalRisk; rw [sum_comm]
  apply sum_congr rfl; intro s _; rw [sum_comm]
  have vol (a : G d) : (∑ t : G d, if a + t∈A s then jointNoise p s a else 0) = jointNoise p s a *
    (A s).card := by
    calc _ = ∑ x : G d, if x∈A s then jointNoise p s a else 0 := Equiv.sum_comp (Equiv.addLeft a) _
         _ = _ := by
           simp [mul_comm]
  simp only [vol, ← sum_mul, sideNoise]

/-- Indicator that the observation fits message `m` and no other codeword in its side-dependent
acceptance test. -/
def uniqueHit (A : Side d k → Finset (G d)) (c : M → G d) (s : Side d k) (x : G d) (m : M) : ℝ :=
  if x - c m∈A s ∧ ∀ j, j ≠ m → x - c j∉A s then 1 else 0

/-- Decode a raw report vector by testing unique acceptance in difference and absolute
coordinates. -/
def uniqueReportDecoder (A : Side d k → Finset (G d)) (c : M → G d)
    (y : Fin (k + 1) → G d) : M → ℝ :=
  uniqueHit A c ((reportCoordinates d k).symm y).1 ((reportCoordinates d k).symm y).2

omit [Nonempty M] in
theorem unique_valid (A : Side d k → Finset (G d)) (c : M → G d) (y : Fin (k + 1) → G d) :
    (∀ m, uniqueReportDecoder A c y m = 0 ∨ uniqueReportDecoder A c y m = 1) ∧
    (∑ m, uniqueReportDecoder A c y m) ≤ 1 := by
  let v := (reportCoordinates d k).symm y
  let ok (m : M) := v.2 - c m∈A v.1 ∧ ∀ j, j ≠ m → v.2 - c j∉A v.1
  change (∀ m, (if ok m then (1 : ℝ) else 0) = 0 ∨ (if ok m then (1 : ℝ) else 0) = 1) ∧ _
  constructor
  · intro m; split <;> simp
  · change (∑ m, if ok m then (1 : ℝ) else 0) ≤ 1
    by_cases ex : ∃ m, ok m
    · obtain ⟨m, hm⟩ := ex
      have eq (j : M) : ok j ↔ j = m := ⟨fun hj => by
        by_contra ne; exact hm.2 j ne hj.1, fun h => h ▸ hm⟩
      simp [eq]
    · push Not at ex; simp [ex]

omit [Nonempty M] in
/-- Minimum-distance success certificate derived for each individual transmitted word, without
presuming independent rival events or independent reports. -/
theorem decoded_word_error (p : G d → ℝ) (hp : ∀ z, 0 ≤ p z) (hn : ∑ z, p z = 1)
    (A : Side d k → Finset (G d)) (c : M → G d) (m : M) :
    1 - (∑ y, givenWrite p (c m) y * uniqueReportDecoder A c y m) ≤
      missed p A + interference (rivalRisk p A) c m := by
  have pt (s : Side d k) (a : G d) :
      jointNoise p s a * (1 - uniqueHit A c s (a + c m) m) ≤
      (if a∈A s then 0 else jointNoise p s a) +
        ∑ j ∈ univ.erase m, if a + (c m - c j)∈A s then jointNoise p s a else 0 := by
    classical
    have ht := jointNoise_nonneg p hp s a
    have hsum : 0 ≤ ∑ j ∈ univ.erase m, if a + (c m - c j)∈A s then jointNoise p s a else 0 :=
      sum_nonneg fun j _ => by split <;> positivity
    by_cases h : a∈A s
    · by_cases rival : ∃ j, j ≠ m ∧ a + (c m - c j)∈A s
      · obtain ⟨j, nj, hj⟩ := rival
        have hv : ¬(∀ j, j ≠ m → a + c m - c j∉A s) := fun h => h j nj (by
          simpa [add_sub_assoc] using hj)
        simp only [uniqueHit, add_sub_cancel_right, h, true_and, hv, ite_false, sub_zero, mul_one,
          ite_true, zero_add]
        have hsingle := single_le_sum (s := univ.erase m) (f := fun j => if a + (c m - c j)∈A s
          then jointNoise p s a else 0)
          (fun j _ => by split <;> positivity) (mem_erase.mpr ⟨nj, mem_univ j⟩)
        simpa [hj] using hsingle
      · push Not at rival
        have nr : ∀ j, j ≠ m → a + c m - c j∉A s := by simpa only [add_sub_assoc] using rival
        simpa only [uniqueHit, add_sub_cancel_right, h, true_and, ite_eq_left nr, ite_true,
          sub_self, mul_zero, zero_add] using hsum
    · simpa [uniqueHit, h] using hsum
  let dec := uniqueReportDecoder A c
  have tr (s : Side d k) (a : G d) : dec (packReports s a) m = uniqueHit A c s a m := by
    change uniqueHit A c ((reportCoordinates d k).symm ((reportCoordinates d k) (s,
      a))).1 ((reportCoordinates d k).symm ((reportCoordinates d k) (s, a))).2 m = _
    simp
  have transform (s : Side d k) :
      (∑ x, jointNoise p s (x - c m) * (1 - uniqueHit A c s x m)) =
      ∑ a, jointNoise p s a * (1 - uniqueHit A c s (a + c m) m) := by
    simpa using (sum_sub_right (c m) (fun a => jointNoise p s a * (1 - uniqueHit A c s (a + c m)
      m)))
  calc 1 - (∑ y, givenWrite p (c m) y * dec y m) =
        ∑ y, givenWrite p (c m) y * (1 - dec y m) := by
          simp only [mul_sub, mul_one, sum_sub_distrib, givenWrite_sum p hn]
       _ = ∑ s : Side d k, ∑ a, jointNoise p s a * (1 - uniqueHit A c s (a + c m) m) := by
          rw [report_test_coords]; simp_rw [translated_conditional_kernel, tr, transform]
       _ ≤ ∑ s : Side d k, ∑ a,
           ((if a∈A s then 0 else jointNoise p s a) +
           ∑ j ∈ univ.erase m, if a + (c m - c j)∈A s then jointNoise p s a else 0) :=
          sum_le_sum fun s _ => sum_le_sum fun a _ => pt s a
       _ = _ := by
         simp only [sum_add_distrib, missed, interference, rivalRisk]
         congr 1; symm; rw [sum_comm]; apply sum_congr rfl; intro s _; rw [sum_comm]
end
end U3

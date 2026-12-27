/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Late

/-!
# Realizing both empty-suffix outcomes

Realize every admissible empty bit at the first length after the cutoff.
-/

@[expose] public section

namespace MarkerWindows

open FactorBound.PowerTests
variable {k p n : ℕ}

/-- First length n for which k times n plus one reaches p. -/
def cutoff (p k : ℕ) := (p-2)/k + 1

theorem cut_large (hp : 3 ≤ p) (hk : 2 ≤ k) : p ≤ k * cutoff p k + 1 := by
  unfold cutoff
  have := Nat.lt_mul_div_succ (p-2) (show 0 < k by omega)
  omega

theorem mod_small (hp : 3 ≤ p) (nc : ¬ p.Coprime k) : 2 * modn p k ≤ p := by
  have pp : 0 < p := by omega
  have gt : 1 < g p k := by
    have x : g p k ≠ 1 := nc
    have := gp pp k
    omega
  exact (Nat.mul_le_mul_right (modn p k) gt).trans_eq (p_eq p k)

theorem cut_half (hp : 3 ≤ p) (hk : 2 ≤ k) :
    2 * cutoff p k ≤ p ∧ (p.Coprime k → 2 * cutoff p k < p) := by
  unfold cutoff
  have h := (Nat.mul_le_mul_right ((p-2)/k) hk).trans (Nat.mul_div_le (p-2) k)
  refine ⟨by omega, fun cp => ?_⟩
  by_cases u : k = 2
  · subst k
    by_contra h2
    have dv : 2 ∣ p := ⟨(p-2)/2+1, by omega⟩
    have z : p.gcd 2 = 1 := cp
    rw [Nat.gcd_eq_right dv] at z
    omega
  have := (Nat.mul_le_mul_right ((p-2)/k) (show 3 ≤ k by omega)).trans
    (Nat.mul_div_le (p-2) k)
  omega

theorem small_starts (hp : 3 ≤ p) (hn : 0 < n) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (xa : a + n ≤ p) (xb : b + n ≤ p) : starts p a b n := by
  rw [starts_iff, avoids_iff (by omega) hn, avoids_iff (by omega) hn,
    Nat.mod_eq_of_lt (show a < p by omega), Nat.mod_eq_of_lt (show b < p by omega)]
  omega

theorem delta_forward (hp : 0 < p) (a j : ℕ) : delta p a (a + j) ≡ j [MOD p] := by
  unfold delta
  rw [← Nat.add_assoc, Nat.add_comm (opp p a)]
  simpa using (flip hp a).add_right j

theorem accepts_cut (hp : 3 ≤ p) (hk : 2 ≤ k) (j : ℕ) (hj : j < modn p k) :
    ∃ a b, starts p a b (cutoff p k) ∧ delta p a b ≡ j [MOD modn p k] := by
  have pp : 0 < p := by omega
  have dv : modn p k ∣ p := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have lt := lt_of_lt_of_le hj (Nat.le_of_dvd pp dv)
  obtain ⟨half, strict⟩ := cut_half hp hk
  have u : 0 < cutoff p k := Nat.succ_pos _
  by_cases e : j+cutoff p k < p
  · exact ⟨1, 1+j, small_starts hp u _ _ (by omega) (by omega) (by omega) (by omega),
      (delta_forward pp 1 j).of_dvd dv⟩
  have cp : p.Coprime k := by
    by_contra nc
    have := mod_small hp nc
    omega
  specialize strict cp
  refine ⟨1+(p-j), 1, small_starts hp u _ _ (by omega) (by omega) (by omega) (by omega), ?_⟩
  apply Nat.ModEq.of_dvd dv
  let a := 1+(p-j)
  apply Nat.ModEq.add_left_cancel' a
  have z : a+j = p+1 := by unfold a; omega
  change a+(opp p a+1) ≡ a+j [MOD p]
  rw [← Nat.add_assoc, z]
  exact ((flip pp a).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm).add_right _

theorem rejects_cut (hp : 3 ≤ p) (j : ℕ) (hj : j < modn p k)
    (cond : p.Coprime k → j ≠ 0) :
    ∃ a b, ¬ starts p a b (cutoff p k) ∧ delta p a b ≡ j [MOD modn p k] := by
  have pp : 0 < p := by omega
  have dv : modn p k ∣ p := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  obtain ⟨b, lo, hi, e⟩ : ∃ b, 0 < b ∧ b < p ∧ b ≡ j [MOD modn p k] := by
    by_cases z : j = 0
    · subst j
      have := mod_small hp (fun h => cond h rfl)
      have m := mp pp k
      exact ⟨_, m, by omega, Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)⟩
    exact ⟨j, by omega, hj.trans_le (Nat.le_of_dvd pp dv), Nat.ModEq.refl _⟩
  refine ⟨0, b, ?_, ?_⟩
  · have u : 0 < cutoff p k := Nat.succ_pos _
    rw [starts_iff, avoids_iff pp u, Nat.zero_mod, Nat.mod_eq_of_lt hi]
    simp [lo.ne]
  simpa using ((delta_forward pp 0 b).of_dvd dv).trans e

end MarkerWindows

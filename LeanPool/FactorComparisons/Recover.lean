/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Probe

/-!
# Recovering the individual observations from a paired probe

Recover individual track histories when the modulus and the observation width overlap.
-/

@[expose] public section

namespace MarkerWindows

variable {p Q a b c d : ℕ}

theorem unique_preimage {a t u : ℕ} (ht : t < p) (hu : u < p)
    (dt : p ∣ a + t) (du : p ∣ a + u) : t = u :=
  (Nat.ModEq.add_left_cancel' a ((Nat.modEq_zero_iff_dvd.mpr dt).trans
    (Nat.modEq_zero_iff_dvd.mpr du).symm)).eq_of_lt_of_lt ht hu

theorem paired.quiet (h : paired p Q a b c d) (hq : 1 < Q) (l : Q < p) (hg : 1 < g p Q) :
    ∃ y < Q, ∀ i < Q, (¬ p ∣ Q * b + (y + i)) ∧ (¬ p ∣ Q * d + (y + i)) := by
  have e := h.swap.small hq hg
  by_cases z : ∃ y < Q, p ∣ Q*b+y
  · obtain ⟨t, lt, f⟩ := z
    have q : g p Q ∣ Q-t := Nat.dvd_sub (Nat.gcd_dvd_right _ _) (scaled_dvd f)
    have := Nat.le_of_dvd (show 0 < Q-t by omega) q
    refine ⟨t+1, by omega, fun i hi => ?_⟩
    have clear (x : ℕ) (dx : p ∣ Q*x+t) (fx : p ∣ Q*x+(t+1+i)) : False := by
      have u : p ∣ 1+i := (Nat.dvd_add_right dx).mp (by simpa only [Nat.add_assoc] using fx)
      have := Nat.le_of_dvd (show 0 < 1+i by omega) u
      omega
    exact ⟨clear b f, clear d ((e t lt).mp f)⟩
  refine ⟨0, by omega, fun i hi => ?_⟩
  rw [Nat.zero_add]
  exact ⟨fun f => z ⟨i, hi, f⟩, fun f => z ⟨i, hi, (e i hi).mpr f⟩⟩

theorem paired.recover (h : paired p Q a b c d) (hq : 1 < Q) (l : Q < p) (hg : 1 < g p Q)
    {t : ℕ} (lt : t < 2 * Q - 2) (f : p ∣ Q * a + t) : p ∣ Q * c + t := by
  have hp : 0 < p := by omega
  suffices w : ∀ u < 2*Q-2, u < p → p ∣ Q*a+u → p ∣ Q*c+u by
    rw [first_hit hp] at f ⊢
    have m := Nat.mod_lt t hp
    have u := w (t%p) (Nat.lt_of_le_of_lt (Nat.mod_le _ _) lt) m
      (by rwa [first_hit hp, Nat.mod_eq_of_lt m])
    rwa [first_hit hp, Nat.mod_eq_of_lt m] at u
  intro u lu m fa
  by_cases v : u < Q
  · exact (h.small hq hg _ v).mp fa
  obtain ⟨y, ly, quiet⟩ := h.quiet hq l hg
  let x := Q-1
  let j := u-x
  have sx : x < Q := by unfold x; omega
  have sj : j+1 < Q := by unfold j x; omega
  have eq : x+j = u := by unfold j x; omega
  have ok : matchAt p Q a b x y j := by
    intro i hi
    have g : ¬ p ∣ Q*a+(x+i) := by
      intro d
      have := unique_preimage m (show x+i < p by omega) fa d
      omega
    exact iff_of_false g (quiet i (by omega)).1
  have ok' := (h x sx y ly j (by omega)).mp ok
  by_contra bad
  have longer : matchAt p Q c d x y (j+1) := by
    intro i li
    by_cases q : i < j
    · exact ok' i q
    have : i = j := by omega
    subst i
    exact iff_of_false (by rwa [eq]) (quiet j (by omega)).2
  have d' := (h x sx y ly _ sj).mpr longer j (by omega)
  exact (quiet j (by omega)).1 (d'.mp (by rwa [eq]))

theorem paired.medium (h : paired p Q a b c d) (hq : 1 < Q) (l : Q < p) (hg : 1 < g p Q) :
    offset p Q a c := fun _ t =>
  ⟨h.recover hq l hg t, h.symm.recover hq l hg t⟩

end MarkerWindows

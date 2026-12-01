/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Relators.Nesting

/-!
# Inverse and rotation stability of new relator ranks

Only previously constructed rank laws are used. The new relator set is accessed
through its deferred defining membership characterizations.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Inverse stability in the new relator rank follows from the defining rules,
cyclic-canonical inversion, and inverse stability at earlier ranks. -/
theorem relators_inv_of_core {m : ℕ} (n r : ℕ) (hn : 0 < n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : ∀ j, j ≤ r - 1 → RankCoreHypotheses m n j triangles)
    (x : FreeGroup (Fin m)) (hx : x ∈ relators n r) : x⁻¹ ∈ relators n r := by
  by_cases hr₁ : r = 1
  · subst r
    obtain ⟨a, hlen, hpow⟩ := (mem_relators_one_iff n x).mp hx
    apply (mem_relators_one_iff n x⁻¹).mpr
    refine ⟨a⁻¹, ?_, ?_⟩
    · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hlen
    · rw [hpow, inv_pow]
  by_cases hr₂ : r = 2
  · subst r
    obtain ⟨a, ha, hlen, hpow, hcan, hperiods⟩ := (mem_relators_two_iff n x).mp hx
    apply (mem_relators_two_iff n x⁻¹).mpr
    refine ⟨a⁻¹, ha.inv, ?_, ?_, hcan.inv_of_core hcore, ?_⟩
    · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hlen
    · rw [hpow, inv_pow]
    · intro b hbcyc hbnon hsub
      have hsubinv : IsCyclicPowerSubword b⁻¹ a := by simpa only [inv_inv] using hsub.inv
      exact hperiods b⁻¹ (cyclicallyReduced_inv b hbcyc) (inv_ne_one.mpr hbnon) hsubinv
  · obtain ⟨a, ha, hpow, hcan, hperiods⟩ := (mem_relators_ge_three_iff n r hn (by omega) x).mp hx
    apply (mem_relators_ge_three_iff n r hn (by omega) x⁻¹).mpr
    refine ⟨a⁻¹, ha.inv, ?_, hcan.inv_of_core hcore, ?_⟩
    · rw [hpow, inv_pow]
    · intro b hb hbcyc hsub
      have hsubinv : IsCyclicPowerSubword b⁻¹ a := by simpa only [inv_inv] using hsub.inv
      have hearly := hperiods b⁻¹ hb.inv (cyclicallyReduced_inv b hbcyc) hsubinv
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hearly
      obtain ⟨hjr, hbj⟩ := Set.mem_iUnion.mp hj
      have hbinv := (hcore j hjr).rel_inv (b⁻¹ ^ n) hbj
      rw [inv_pow, inv_inv] at hbinv
      exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hjr, hbinv⟩⟩

/-- Cyclic-shift stability at the new relator rank. Rotating a period rotates
its power literally; cyclic subperiods and their earlier ranks are unchanged. -/
theorem relators_rotate_of_core (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : ∀ j, j ≤ r - 1 → RankCoreHypotheses m n j triangles)
    (x : FreeGroup (Fin m)) (hx : x ∈ relators n r) (k : ℕ) :
    FreeGroup.mk (x.toWord.rotate k) ∈ relators n r := by
  have hnpos : 0 < n := by omega
  have hrotlen (a : FreeGroup (Fin m)) (hacyc : FreeGroup.IsCyclicallyReduced a.toWord) :
      (FreeGroup.mk (a.toWord.rotate k)).toWord.length = a.toWord.length := by
    rw [FreeGroup.toWord_mk, (cyclicallyReduced_rotate a.toWord hacyc k).isReduced.reduce_eq,
      List.length_rotate]
  by_cases hr₁ : r = 1
  · subst r
    obtain ⟨a, hlen, hpow⟩ := (mem_relators_one_iff n x).mp hx
    have hacyc : FreeGroup.IsCyclicallyReduced a.toWord := by
      obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hlen
      rw [hc]
      exact FreeGroup.IsCyclicallyReduced.singleton
    have hrotpow := pow_mk_rotate_of_cyclicallyReduced a hacyc n k
    rw [← hpow] at hrotpow
    exact (mem_relators_one_iff n _).mpr
      ⟨FreeGroup.mk (a.toWord.rotate k), (hrotlen a hacyc).trans hlen, hrotpow.symm⟩
  by_cases hr₂ : r = 2
  · subst r
    obtain ⟨a, ha, hlen, hpow, hcan, hperiods⟩ := (mem_relators_two_iff n x).mp hx
    have hacyc := cyclicallyReduced_of_pow a n hnpos (hpow ▸ hcan.cyclicallyReduced)
    have hrotpow := pow_mk_rotate_of_cyclicallyReduced a hacyc n k
    rw [← hpow] at hrotpow
    apply (mem_relators_two_iff n _).mpr
    refine ⟨FreeGroup.mk (a.toWord.rotate k), ha.rotate k, ?_, hrotpow.symm,
      IsCyclicallyCanonical.rotate_of_core m n hm hn hbound 1 hcore hcan k, ?_⟩
    · rw [hrotlen a hacyc]
      exact hlen
    · intro b hbcyc hbnon hsub
      exact hperiods b hbcyc hbnon (hsub.of_rotate_ambient hacyc k)
  · obtain ⟨a, ha, hpow, hcan, hperiods⟩ := (mem_relators_ge_three_iff n r hnpos (by omega) x).mp hx
    have hacyc := cyclicallyReduced_of_pow a n hnpos (hpow ▸ hcan.cyclicallyReduced)
    have hrotpow := pow_mk_rotate_of_cyclicallyReduced a hacyc n k
    rw [← hpow] at hrotpow
    apply (mem_relators_ge_three_iff n r hnpos (by omega) _).mpr
    refine ⟨FreeGroup.mk (a.toWord.rotate k), ha.rotate k, hrotpow.symm,
      IsCyclicallyCanonical.rotate_of_core m n hm hn hbound (r - 1) hcore hcan k, ?_⟩
    intro b hb hbcyc hsub
    exact hperiods b hb hbcyc (hsub.of_rotate_ambient hacyc k)

end BurnsideX.Proof

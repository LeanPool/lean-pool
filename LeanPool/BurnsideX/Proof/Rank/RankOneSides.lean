/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Definitions
public import Mathlib.Data.List.Count

/-!
# Word bounds for explicit rank-one triangle sides

A monochromatic side and its extension by one signed letter are fifteen-free
modulo every positive rank. These are conditional word estimates. They do not
assert that a selected triangle family has monochromatic rank-one sides.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- If fewer than fifteen letters differ from one fixed signed letter, a
primitive fifteenth-power subword must have a length-one period. -/
theorem primitive_period_length_eq_one_of_almost_constant {m : ℕ}
    (W : List (Fin m × Bool)) (c : Fin m × Bool)
    (hfew : W.countP (fun x => x != c) < 15)
    (z : FreeGroup (Fin m)) (hz : IsPrimitive z)
    (hpower : (List.replicate 15 z.toWord).flatten <:+: W) : z.toWord.length = 1 := by
  have hcount := hpower.countP_le (p := fun x => x != c)
  simp only [List.countP_flatten, List.map_replicate, List.sum_replicate,
    nsmul_eq_mul, Nat.cast_id] at hcount
  have hzcount : z.toWord.countP (fun x => x != c) = 0 := by omega
  have hall : ∀ x ∈ z.toWord, x = c := by
    intro x hx
    have h := List.countP_eq_zero.mp hzcount x hx
    simpa only [bne_iff_ne, not_not] using h
  have hrep : z.toWord = List.replicate z.toWord.length c :=
    List.eq_replicate_iff.mpr ⟨rfl, hall⟩
  have hroot : (FreeGroup.mk [c]) ^ z.toWord.length = z := by
    rw [FreeGroup.pow_mk, List.flatten_replicate_singleton, ← hrep, FreeGroup.mk_toWord]
  exact hz.exponent_eq_one hroot

/-- A word with fewer than fifteen exceptions to one repeated signed letter
has no new primitive fifteenth-power period at any positive rank. -/
theorem isPowerFreeModulo_of_almost_constant {m : ℕ} (n r : ℕ) (hr : 1 ≤ r)
    (E : FreeGroup (Fin m)) (c : Fin m × Bool)
    (hfew : E.toWord.countP (fun x => x != c) < 15) : IsPowerFreeModulo n r 15 E := by
  apply (isPowerFreeModulo_iff n r 15 E).mpr
  intro z hz hnot hpower
  have hzlen := primitive_period_length_eq_one_of_almost_constant E.toWord c hfew z hz hpower
  have hzrel : z ^ n ∈ relators n 1 := (mem_relators_one_iff n (z ^ n)).mpr ⟨z, hzlen, rfl⟩
  exact hnot (Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨hr, hzrel⟩⟩)

/-- A monochromatic word is fifteen-free modulo every positive rank. -/
theorem isPowerFreeModulo_of_monochromatic {m : ℕ} (n r : ℕ) (hr : 1 ≤ r)
    (E : FreeGroup (Fin m)) (c : Fin m × Bool) (K : ℕ)
    (hword : E.toWord = List.replicate K c) : IsPowerFreeModulo n r 15 E := by
  apply isPowerFreeModulo_of_almost_constant n r hr E c
  rw [hword]
  simp only [List.countP_replicate, bne_self_eq_false, Bool.false_eq_true, ite_false]
  omega

/-- A literal letter prefixed to a monochromatic word remains fifteen-free
modulo every positive rank. No selected-side provenance is asserted. -/
theorem isPowerFreeModulo_of_single_letter_prefix {m : ℕ} (n r : ℕ) (hr : 1 ≤ r)
    (E : FreeGroup (Fin m)) (x c : Fin m × Bool) (K : ℕ)
    (hword : E.toWord = [x] ++ List.replicate K c) : IsPowerFreeModulo n r 15 E := by
  apply isPowerFreeModulo_of_almost_constant n r hr E c
  rw [hword]
  simp only [List.countP_append, List.countP_cons, List.countP_nil,
    List.countP_replicate, bne_self_eq_false, Bool.false_eq_true, ite_false, add_zero]
  split <;> omega

/-- The corresponding estimate when one literal letter is suffixed. -/
theorem isPowerFreeModulo_of_single_letter_suffix {m : ℕ} (n r : ℕ) (hr : 1 ≤ r)
    (E : FreeGroup (Fin m)) (x c : Fin m × Bool) (K : ℕ)
    (hword : E.toWord = List.replicate K c ++ [x]) : IsPowerFreeModulo n r 15 E := by
  apply isPowerFreeModulo_of_almost_constant n r hr E c
  rw [hword]
  simp only [List.countP_append, List.countP_cons, List.countP_nil,
    List.countP_replicate, bne_self_eq_false, Bool.false_eq_true, ite_false, zero_add]
  split <;> omega

/-- An explicit monochromatic side has the required freeness itself and after
either one-letter extension. This is a consequence for supplied side data. -/
theorem monochromatic_side_freeness {m : ℕ} (n r : ℕ) (hr : 1 ≤ r)
    (D : FreeGroup (Fin m)) (c : Fin m × Bool) (K : ℕ)
    (hword : D.toWord = List.replicate K c) :
    IsPowerFreeModulo n r 15 D ∧
      (∀ E : FreeGroup (Fin m), ∀ x : Fin m × Bool,
        E.toWord = [x] ++ D.toWord → IsPowerFreeModulo n r 15 E) ∧
      (∀ E : FreeGroup (Fin m), ∀ x : Fin m × Bool,
        E.toWord = D.toWord ++ [x] → IsPowerFreeModulo n r 15 E) := by
  refine ⟨isPowerFreeModulo_of_monochromatic n r hr D c K hword, ?_, ?_⟩
  · intro E x hE
    exact isPowerFreeModulo_of_single_letter_prefix n r hr E x c K (by rw [hE, hword])
  · intro E x hE
    exact isPowerFreeModulo_of_single_letter_suffix n r hr E x c K (by rw [hE, hword])

/-- An integer power of a single-letter free-group element has an explicitly
monochromatic reduced word, including the zero and negative exponent cases. -/
theorem exists_monochromatic_word_of_zpow_single_letter {m : ℕ}
    (g D : FreeGroup (Fin m)) (hg : g.toWord.length = 1) (k : ℤ) (hD : D = g ^ k) :
    ∃ c : Fin m × Bool, ∃ K : ℕ, D.toWord = List.replicate K c := by
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hg
  have hgcyc : FreeGroup.IsCyclicallyReduced g.toWord := by
    rw [hc]
    exact FreeGroup.IsCyclicallyReduced.singleton
  cases k with
  | ofNat K =>
    refine ⟨c, K, ?_⟩
    rw [Int.ofNat_eq_natCast, zpow_natCast] at hD
    rw [hD, word_pow_of_cyclicallyReduced g hgcyc K, hc, List.flatten_replicate_singleton]
  | negSucc K =>
    refine ⟨(c.1, !c.2), K + 1, ?_⟩
    rw [zpow_negSucc, ← inv_pow] at hD
    have hinv : g⁻¹.toWord = [(c.1, !c.2)] := by rw [FreeGroup.toWord_inv, hc]; rfl
    rw [hD, word_pow_of_cyclicallyReduced g⁻¹ (cyclicallyReduced_inv g hgcyc) (K + 1),
      hinv, List.flatten_replicate_singleton]

/-- The same side consequence expressed as an integer power of a given
single-letter element; the shape is proved, not inferred for chosen triangles. -/
theorem zpow_single_letter_side_freeness {m : ℕ} (n r : ℕ) (hr : 1 ≤ r)
    (g D : FreeGroup (Fin m)) (hg : g.toWord.length = 1) (k : ℤ) (hD : D = g ^ k) :
    IsPowerFreeModulo n r 15 D ∧
      (∀ E : FreeGroup (Fin m), ∀ x : Fin m × Bool,
        E.toWord = [x] ++ D.toWord → IsPowerFreeModulo n r 15 E) ∧
      (∀ E : FreeGroup (Fin m), ∀ x : Fin m × Bool,
        E.toWord = D.toWord ++ [x] → IsPowerFreeModulo n r 15 E) := by
  obtain ⟨c, K, hword⟩ := exists_monochromatic_word_of_zpow_single_letter g D hg k hD
  exact monochromatic_side_freeness n r hr D c K hword

end BurnsideX.Proof

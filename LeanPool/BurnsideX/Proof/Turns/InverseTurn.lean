/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.PeriodCuts
public import LeanPool.BurnsideX.Proof.Turns.InverseNormalization
public import LeanPool.BurnsideX.ART.Turns.ComplementLength

/-! # Actual inverse turns on long retained complements -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The maximal prolongation of a retained sixteen-period complement has
an actual inverse turn. Both cut-dependent conjugating roots are aligned on
the same long seed before the inverse relator is inserted. -/
theorem canonicalForm_inverse_of_long_complement (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A a v p q d₁ d₂ d₃ e₁ e₂ e₃ b : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r - 1))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (hD : IsCanonicalTriangle n (r - 1) d₁ d₂ d₃)
    (hE : IsCanonicalTriangle n (r - 1) e₁ e₂ e₃)
    (u v' L v₁ v₂ R : List (Fin m × Bool)) (J : ℕ)
    (hwordA : A.toWord = p.toWord ++ d₁.toWord ++ u ++ e₂.toWord ++ q.toWord)
    (hu : u <+: (List.replicate n a.toWord).flatten)
    (hv : v = (a ^ n)⁻¹ * FreeGroup.mk u)
    (hvword : v.toWord = d₂.toWord ++ v' ++ e₁.toWord)
    (hlong : 16 * a.toWord.length ≤ v'.length)
    (hperiod : (v₁ ++ v' ++ v₂) <+: (List.replicate J b.toWord).flatten)
    (hleft : p.toWord ++ d₃.toWord = L ++ v₁)
    (hright : e₃.toWord ++ q.toWord = v₂ ++ R) :
    rankCanonicalForm n (r - 1)
      (FreeGroup.mk L * (b ^ n)⁻¹ * FreeGroup.mk (v₁ ++ v' ++ v₂) * FreeGroup.mk R) = A := by
  have hacyc := (root_properties_of_pow_mem_relators n r (by omega) hr a ha).2
  have hulen := hu.length_le
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
    nsmul_eq_mul, Nat.cast_id] at hulen
  have hvprefix := (complement_prefix_and_length a hacyc n u n hu hulen v hv).1
  have hainv : a⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (a ^ n) ha
  have hcutA : d₂.toWord ++ v' <+: (List.replicate n a⁻¹.toWord).flatten :=
    (show d₂.toWord ++ v' <+: v.toWord from ⟨e₁.toWord, hvword.symm⟩).trans hvprefix
  obtain ⟨c, hc, hclen, hvc, hconjC⟩ := exists_rank_period_at_cut m n hm hn hbound r hr hprev
    a⁻¹ hainv d₂.toWord v' n hcutA
  have hcutB : v₁ ++ v' <+: (List.replicate J b.toWord).flatten :=
    (List.prefix_append (v₁ ++ v') v₂).trans hperiod
  obtain ⟨d, hd, _, hvd, hconjD⟩ := exists_rank_period_at_cut m n hm hn hbound r hr hprev
    b hb v₁ v' J hcutB
  have hclen' : c.toWord.length = a.toWord.length := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hclen
  have hcd := eq_of_aligned_rank_periods_long n r (by omega) hr c d hc hd v' n J hvc hvd
    (by simpa only [hclen'] using hlong)
  have hnegative : (FreeGroup.mk v₁)⁻¹ * b ^ n * FreeGroup.mk v₁ = d₂⁻¹ * a⁻¹ ^ n * d₂ := by
    calc
      _ = d ^ n := hconjD n
      _ = c ^ n := congrArg (fun z : FreeGroup (Fin m) => z ^ n) hcd.symm
      _ = _ := by simpa only [FreeGroup.mk_toWord] using (hconjC n).symm
  have hphase : (FreeGroup.mk v₁)⁻¹ * (b ^ n)⁻¹ * FreeGroup.mk v₁ = d₂⁻¹ * a ^ n * d₂ := by
    have h := congrArg (fun z : FreeGroup (Fin m) => z⁻¹) hnegative
    simpa only [mul_inv_rev, inv_inv, inv_pow, mul_assoc] using h
  have hleftG : p * d₃ = FreeGroup.mk L * FreeGroup.mk v₁ := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hleft
  have hrightG : e₃ * q = FreeGroup.mk v₂ * FreeGroup.mk R := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hright
  have hmodified : FreeGroup.mk L * (b ^ n)⁻¹ * FreeGroup.mk (v₁ ++ v' ++ v₂) * FreeGroup.mk R =
      p * d₃ * (d₂⁻¹ * a ^ n * d₂) * FreeGroup.mk v' * e₃ * q := by
    calc
      _ = (FreeGroup.mk L * FreeGroup.mk v₁) *
          ((FreeGroup.mk v₁)⁻¹ * (b ^ n)⁻¹ * FreeGroup.mk v₁) * FreeGroup.mk v' *
          (FreeGroup.mk v₂ * FreeGroup.mk R) := by
        simp only [← FreeGroup.mul_mk, mul_assoc, mul_inv_cancel_left]
      _ = (p * d₃) * (d₂⁻¹ * a ^ n * d₂) * FreeGroup.mk v' * (e₃ * q) := by
        rw [← hleftG, hphase, ← hrightG]
      _ = _ := by simp only [mul_assoc]
  have hnormal := canonicalForm_inverse_complement_remainder n (r - 1) (hprev (r - 1) le_rfl)
    A a v p q d₁ d₂ d₃ e₁ e₂ e₃ hA hD hE u v' hwordA hv hvword
  exact (congrArg (rankCanonicalForm n (r - 1)) hmodified).trans hnormal

end BurnsideX.Proof

/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ComplementDiagramReflectionCut

/-! # Reflection exchanges the physical cap offsets -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The added-minus-removed left cap in any reflected diagram equals the
old right-cap offset. Both diagrams refer to the actual prescribed marked
targets; their correcting triangles may be chosen independently. -/
theorem rank_complement_reflected_left_cap_offset (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B a : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (ha : a ^ n ∈ relators n r) (L u R : List (Fin m × Bool)) (K : ℕ)
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hlo : 16 * a.toWord.length ≤ u.length)
    (hhi : u.length ≤ (n - 46) * a.toWord.length)
    (hB : B = rankCanonicalForm n (r - 1)
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R))
    (p₀ d₀₁ d₀₂ d₀₃ e₀ root₀ : FreeGroup (Fin m))
    (middle₀ tail₀ : List (Fin m × Bool))
    (observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (capLeft capRight : List (Fin m × Bool))
    (hOld : RankComplementDiagramHypotheses m n r L ((a ^ n)⁻¹ * FreeGroup.mk u).toWord
      B p₀ d₀₁ d₀₂ d₀₃ e₀ root₀ middle₀ tail₀ observer a.toWord.length)
    (hprefix : observer.1 ++ capLeft = p₀.toWord ++ d₀₃.toWord)
    (hbody : observer.2.1 = capLeft ++ middle₀ ++ capRight)
    (c : FreeGroup (Fin m))
    (hcPhase : c = (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u)
    (p d₁ d₂ d₃ e root : FreeGroup (Fin m))
    (middle tail cap : List (Fin m × Bool))
    (hNew : RankComplementDiagramHypotheses m n r (FreeGroup.invRev R)
      ((c ^ n)⁻¹ * FreeGroup.mk (FreeGroup.invRev u)).toWord
      B⁻¹ p d₁ d₂ d₃ e root middle tail
      (FreeGroup.invRev observer.2.2, FreeGroup.invRev observer.2.1, FreeGroup.invRev observer.1)
      c.toWord.length)
    (hnewPrefix : FreeGroup.invRev observer.2.2 ++ cap = p.toWord ++ d₃.toWord) :
    (cap.length : ℤ) - d₂.toWord.length = (capRight.length : ℤ) - e₀.toWord.length := by
  obtain ⟨b, J, hb, hblen, hperiod, hbPhase, _, _,
    p₁, d₁₁, d₁₂, d₁₃, e₁, root₁, middle₁, tail₁, hReflected, hdisplacement⟩ :=
    exists_reflected_rank_complement_diagram_with_displacement m n hm hn hbound r hr hprev
      A B a hA ha L u R K hmax hu hlo hhi hB
      p₀ d₀₁ d₀₂ d₀₃ e₀ root₀ middle₀ tail₀ observer hOld
  have hbc : b = c := hbPhase.trans hcPhase.symm
  rw [hbc] at hb hblen hperiod hReflected
  have hcInv : c⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (c ^ n) hb
  have hhiInv : (FreeGroup.invRev u).length ≤ (n - 46) * c.toWord.length := by
    simpa only [FreeGroup.invRev_length, hblen] using hhi
  have huInvLen : (FreeGroup.invRev u).length ≤ n * c.toWord.length :=
    hhiInv.trans (Nat.mul_le_mul_right c.toWord.length (Nat.sub_le n 46))
  obtain ⟨hVprefix, hVlen⟩ := complement_prefix_and_length c
    (root_properties_of_pow_mem_relators n r (by omega) hr c hb).2
    n (FreeGroup.invRev u) J hperiod huInvLen ((c ^ n)⁻¹ * FreeGroup.mk (FreeGroup.invRev u)) rfl
  have hsplit : (n - 46) * c.toWord.length + 46 * c.toWord.length = n * c.toWord.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (show 46 ≤ n by omega)]
  have hVlong : 46 * c⁻¹.toWord.length ≤
      ((c ^ n)⁻¹ * FreeGroup.mk (FreeGroup.invRev u)).toWord.length := by
    simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length]
    omega
  have hBcan : B ∈ canonicalWords n (r - 1) := by
    rw [hB]
    exact rankCanonicalForm_mem (hprev (r - 1) le_rfl) _
  have hcompare := rank_complement_diagram_left_displacement_eq m n hm hn hbound r hr hprev
    c⁻¹ hcInv (FreeGroup.invRev R) ((c ^ n)⁻¹ * FreeGroup.mk (FreeGroup.invRev u)).toWord
    n hVprefix hVlong B⁻¹ (canonicalWords_inv (hprev (r - 1) le_rfl) B hBcan)
    p d₁ d₂ d₃ e root p₁ d₁₁ d₁₂ d₁₃ e₁ root₁ middle tail middle₁ tail₁
    (FreeGroup.invRev observer.2.2, FreeGroup.invRev observer.2.1, FreeGroup.invRev observer.1)
    (FreeGroup.invRev observer.2.2, FreeGroup.invRev observer.2.1, FreeGroup.invRev observer.1)
    (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hNew)
    (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hReflected)
  have habsolute := hcompare.trans hdisplacement
  have hwordLen := congrArg List.length
    ((isMaximalRankOccurrence_iff n r B observer.1 observer.2.1 observer.2.2).mp hOld.maximal).2.1
  have hrawLen := congrArg List.length hOld.raw
  have hprefixLen := congrArg List.length hprefix
  have hbodyLen := congrArg List.length hbody
  have hnewPrefixLen := congrArg List.length hnewPrefix
  simp only [List.length_append, FreeGroup.invRev_length]
    at hwordLen hrawLen hprefixLen hbodyLen hnewPrefixLen
  omega

end BurnsideX.Proof

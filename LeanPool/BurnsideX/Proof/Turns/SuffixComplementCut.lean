/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ComplementDiagramReflection
public import LeanPool.BurnsideX.Proof.Turns.PrefixComplementCut

/-! # A common target endpoint fixes the maximal complement's right cut -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Actual complement diagrams have the same right context when the target
right context and its endpoint-aligned period agree. Reflecting the complete
diagrams reduces this to the proved common-left-context statement; equal
inverse outputs alone are never used to identify marked occurrences. -/
theorem rank_complement_right_context_eq_of_common_right_context (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a A B : Bool → FreeGroup (Fin m))
    (ha : ∀ t, a t ^ n ∈ relators n r) (hA : ∀ t, A t ∈ canonicalWords n (r - 1))
    (L u : Bool → List (Fin m × Bool)) (R : List (Fin m × Bool))
    (hmax : ∀ t, IsMaximalRankOccurrence n r (A t) (L t) (u t) R)
    (K : Bool → ℕ) (hu : ∀ t, u t <+: (List.replicate (K t) (a t).toWord).flatten)
    (hlo : ∀ t, 16 * (a t).toWord.length ≤ (u t).length)
    (hhi : ∀ t, (u t).length ≤ (n - 46) * (a t).toWord.length)
    (hphase : (FreeGroup.mk (u false))⁻¹ * (a false)⁻¹ * FreeGroup.mk (u false) =
      (FreeGroup.mk (u true))⁻¹ * (a true)⁻¹ * FreeGroup.mk (u true))
    (hB : ∀ t, B t = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (L t) * (a t ^ n)⁻¹ * FreeGroup.mk (u t) * FreeGroup.mk R))
    (oldP oldD₁ oldD₂ oldD₃ oldE oldRoot : Bool → FreeGroup (Fin m))
    (oldMiddle oldTail : Bool → List (Fin m × Bool))
    (observer : Bool → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (hOld : ∀ t, RankComplementDiagramHypotheses m n r (L t)
      ((a t ^ n)⁻¹ * FreeGroup.mk (u t)).toWord (B t)
      (oldP t) (oldD₁ t) (oldD₂ t) (oldD₃ t) (oldE t) (oldRoot t)
      (oldMiddle t) (oldTail t) (observer t) (a t).toWord.length) :
    (observer false).2.2 = (observer true).2.2 := by
  have hreflection (t : Bool) := exists_reflected_rank_complement_diagram
    m n hm hn hbound r hr hprev (A t) (B t) (a t) (hA t) (ha t) (L t) (u t) R (K t)
      (hmax t) (hu t) (hlo t) (hhi t) (hB t)
      (oldP t) (oldD₁ t) (oldD₂ t) (oldD₃ t) (oldE t) (oldRoot t)
      (oldMiddle t) (oldTail t) (observer t) (hOld t)
  choose c J hc hclen hperiod hendpoint hraw hBInv p d₁ d₂ d₃ e root middle tail hDiagram using
      hreflection
  have hceq : c false = c true := (hendpoint false).trans (hphase.trans (hendpoint true).symm)
  have hcommon (t : Bool) : c t = c false := by
    cases t
    · rfl
    · exact hceq.symm
  have hcommonLength (t : Bool) : (c false).toWord.length = (a t).toWord.length := by
    rw [← hcommon t]
    exact hclen t
  let invObserver := fun t => (FreeGroup.invRev (observer t).2.2,
    FreeGroup.invRev (observer t).2.1, FreeGroup.invRev (observer t).1)
  have hInvMax (t : Bool) : IsMaximalRankOccurrence n r (A t)⁻¹
      (FreeGroup.invRev R) (FreeGroup.invRev (u t)) (FreeGroup.invRev (L t)) :=
    (hmax t).inv m n hm hn hbound r hprev
  have hInvPeriod (t : Bool) : FreeGroup.invRev (u t) <+:
      (List.replicate (J t) (c false).toWord).flatten := by
    simpa only [hcommon t] using hperiod t
  have hInvLo (t : Bool) : 16 * (c false).toWord.length ≤ (FreeGroup.invRev (u t)).length := by
    simpa only [hcommonLength t, FreeGroup.invRev_length] using hlo t
  have hInvHi (t : Bool) : (FreeGroup.invRev (u t)).length ≤ (n - 46) * (c false).toWord.length
      := by
    simpa only [hcommonLength t, FreeGroup.invRev_length] using hhi t
  have hInvB (t : Bool) : (B t)⁻¹ = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (FreeGroup.invRev R) * (c false ^ n)⁻¹ *
        FreeGroup.mk (FreeGroup.invRev (u t)) * FreeGroup.mk (FreeGroup.invRev (L t))) := by
    simpa only [hcommon t] using hBInv t
  have hInvDiagram (t : Bool) : RankComplementDiagramHypotheses m n r (FreeGroup.invRev R)
      ((c false ^ n)⁻¹ * FreeGroup.mk (FreeGroup.invRev (u t))).toWord (B t)⁻¹
      (p t) (d₁ t) (d₂ t) (d₃ t) (e t) (root t) (middle t) (tail t)
      (invObserver t) (c false).toWord.length := by
    simpa only [invObserver, hcommon t] using hDiagram t
  have hleft := rank_complement_left_context_eq_of_common_left_context
    m n hm hn hbound r hr hprev (c false) (fun t => (A t)⁻¹) (fun t => (B t)⁻¹)
      (hc false) (fun t => canonicalWords_inv (hprev (r - 1) le_rfl) (A t) (hA t))
      (FreeGroup.invRev R) (fun t => FreeGroup.invRev (u t)) (fun t => FreeGroup.invRev (L t))
      hInvMax J hInvPeriod hInvLo hInvHi hInvB p d₁ d₂ d₃ e root middle tail invObserver hInvDiagram
  simpa only [invObserver, FreeGroup.invRev_invRev] using congrArg FreeGroup.invRev hleft

end BurnsideX.Proof

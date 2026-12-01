/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ComplementOffsetGuard
public import LeanPool.BurnsideX.Proof.Turns.PreservedMarkerContexts

/-! # Actual complementary marks inside a shared normalized middle -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The same relative raw turn fixes its actual complementary occurrence
inside a common literal middle. The external prefixes may differ: cancelling
each actual external prefix in the old quotient compares the raw guard cuts
inside the common canonical factor. -/
theorem rank_complement_witness_middle_data_eq (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r)
    (before V common : List (Fin m × Bool))
    (K : ℕ) (hV : V <+: (List.replicate K c.toWord).flatten)
    (hVlong : 46 * c.toWord.length ≤ V.length)
    (B : Bool → FreeGroup (Fin m)) (hCan : B false ∈ canonicalWords n (r - 1))
    (H R : Bool → List (Fin m × Bool))
    (hOutput : ∀ t, (B t).toWord = H t ++ common ++ R t)
    (p d₁ d₂ d₃ e root : Bool → FreeGroup (Fin m))
    (middle tail : Bool → List (Fin m × Bool))
    (observer : Bool → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (hDiagram : ∀ t, RankComplementDiagramHypotheses m n r (H t ++ before) V
      (B t) (p t) (d₁ t) (d₂ t) (d₃ t) (e t) (root t) (middle t) (tail t)
      (observer t) c.toWord.length)
    (hInsideLeft : ∀ t, (H t).length < (observer t).1.length)
    (hInsideRight : ∀ t, (observer t).1.length + (observer t).2.1.length <
      (H t).length + common.length) :
    ∃ P Q : List (Fin m × Bool), common = P ++ (observer false).2.1 ++ Q ∧
      ∀ t, observer t = (H t ++ P, (observer false).2.1, Q ++ R t) ∧ root t = root false := by
  have hcore := hprev (r - 1) le_rfl
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators (m := m) n i))
  have hcuts (t : Bool) := (show IsMaximalRankOccurrence _ _ _ _ _ _ from (hDiagram
      t).maximal).in_common_middle m n hm hn hbound r hprev
    (B t) (B true) (observer t).1 (observer t).2.1 (observer t).2.2
    (H t) (R t) (H true) (R true) common (hOutput t) (hOutput true)
    (hInsideLeft t) (hInsideRight t)
  choose P Q hMiddle hPne hQne hP hQ hMax using hcuts
  have hGuard (t : Bool) := rank_complement_diagram_offset_guard m n hm hn hbound r hr hprev
    c hc (H t ++ before) V K 15 16 0 0 hV
    (by simpa only [Nat.add_zero] using hVlong) (by omega)
    (B t) (p t) (d₁ t) (d₂ t) (d₃ t) (e t) (root t) (middle t) (tail t) (observer t) (hDiagram t)
  choose x y rawTail guardLeft guardRight _hRaw _hRetained _hX _hY _hWord hGuardBody
    hGuardStart _hGuardTail _hLeftReserve _hRightReserve hGuardClass _hGuardEnd using hGuard
  let G := fun t => P t ++ guardLeft t
  have hGprefix (t : Bool) : G t <+: common := by
    refine ⟨(List.replicate 16 c.toWord).flatten ++ guardRight t ++ Q t, ?_⟩
    simp only [hMiddle t, hGuardBody t, G, List.append_assoc]
  have hGclass (t : Bool) : f (FreeGroup.mk (G t)) = f (FreeGroup.mk before * c ^ 15) := by
    have hprefix := hGuardClass t
    rw [hGuardStart t] at hprefix
    apply mul_left_cancel (a := f (FreeGroup.mk (H t)))
    simpa only [hP t, G, List.append_assoc, ← FreeGroup.mul_mk, map_mul, mul_assoc] using hprefix
  have hFactor : common <:+: (B false).toWord :=
    ⟨H false, R false, by simpa only [List.append_assoc] using (hOutput false).symm⟩
  have hG : G false = G true := hcore.eq_of_prefixes_of_factor_of_coset_eq
    (B false) hCan common (G false) (G true) hFactor (hGprefix false) (hGprefix true)
    ((hGclass false).trans (hGclass true).symm)
  have hsame : H true ++ P false = (observer true).1 ∧
      (observer false).2.1 = (observer true).2.1 ∧ Q false ++ R true = (observer true).2.2 := by
    by_contra hne
    obtain ⟨I, hI⟩ := (hDiagram false).fractional
    obtain ⟨J, hJ⟩ := (hDiagram true).fractional
    have hsmall := (maximal_rank_occurrence_intersection_lt_sixteen m n hm hn hbound r hr hprev
      (B true) (H true ++ P false) (observer false).2.1 (Q false ++ R true)
      (observer true).1 (observer true).2.1 (observer true).2.2 (hMax false) (hDiagram
          true).maximal hne
      (root false) (root true) (hDiagram false).relator (hDiagram true).relator I J hI hJ).1
    rw [(hDiagram false).period_length] at hsmall
    have hGlen := congrArg List.length hG
    have hBody₀ := congrArg List.length (hGuardBody false)
    have hBody₁ := congrArg List.length (hGuardBody true)
    have hStart₁ := congrArg List.length (hP true)
    simp only [G, List.length_append, PowerRemainder.length_flatten_replicate]
      at hGlen hBody₀ hBody₁ hStart₁ hsmall
    omega
  have hlong : 16 * (root false).toWord.length ≤ (observer false).2.1.length := by
    rw [(hDiagram false).period_length, hGuardBody false]
    simp only [List.length_append, PowerRemainder.length_flatten_replicate]
    omega
  obtain ⟨I, hI⟩ := (hDiagram false).fractional
  obtain ⟨J, hJ⟩ := (hDiagram true).fractional
  have hRoot : root false = root true := eq_of_aligned_rank_periods_long n r (by omega) hr
    (root false) (root true) (hDiagram false).relator (hDiagram true).relator (observer false).2.1
    I J hI (by simpa only [hsame.2.1] using hJ) hlong
  refine ⟨P false, Q false, hMiddle false, ?_⟩
  intro t
  cases t
  · exact ⟨Prod.ext (hP false) (Prod.ext rfl (hQ false)), rfl⟩
  · exact ⟨Prod.ext hsame.1.symm (Prod.ext hsame.2.1.symm hsame.2.2.symm), hRoot.symm⟩

end BurnsideX.Proof

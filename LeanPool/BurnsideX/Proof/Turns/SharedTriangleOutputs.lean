/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.OutputCases
public import LeanPool.BurnsideX.Proof.Turns.PeriodCuts

/-! # Completing two turns with the same first correcting triangle -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Two canonical first products with the same first triangle have turn
outputs with a long common prefix after that triangle. Each second triangle
is constructed. The common trace loses fewer than thirty periods from the
shorter raw complement; no shared second triangle is assumed. -/
theorem exists_shared_prefix_after_two_triangle_outputs (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a p d₁ d₂ d₃ : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (hD : IsCanonicalTriangle n (r - 1) d₁ d₂ d₃)
    (A C : Bool → FreeGroup (Fin m))
    (hA : ∀ t, A t ∈ canonicalWords n (r - 1)) (hC : ∀ t, C t ∈ canonicalWords n (r - 1))
    (L : List (Fin m × Bool)) (R raw middle cap : Bool → List (Fin m × Bool)) (K : ℕ)
    (hleft : L = p.toWord ++ d₁.toWord)
    (hfirst : ∀ t, raw t = d₂.toWord ++ middle t)
    (hwordA : ∀ t, (A t).toWord = (p.toWord ++ d₃.toWord ++ middle t) ++ cap t)
    (hwordC : ∀ t, (C t).toWord = FreeGroup.invRev (cap t) ++ R t)
    (hred : ∀ t, FreeGroup.IsReduced (raw t ++ R t))
    (hperiod : ∀ t, raw t <+: (List.replicate K a.toWord).flatten)
    (hlong : ∀ t, 46 * a.toWord.length ≤ (raw t).length) :
    ∃ q e₁ e₂ e₃ : Bool → FreeGroup (Fin m), ∃ v : Bool → List (Fin m × Bool),
      (∀ t, IsCanonicalTriangle n (r - 1) (e₁ t) (e₂ t) (e₃ t) ∧
        R t = (e₂ t).toWord ++ (q t).toWord ∧
        raw t = d₂.toWord ++ v t ++ (e₁ t).toWord ∧
        (rankCanonicalForm n (r - 1) (A t * C t)).toWord =
          p.toWord ++ d₃.toWord ++ v t ++ (e₃ t).toWord ++ (q t).toWord ∧
        (raw t).length < (v t).length + 30 * a.toWord.length) ∧
      ∃ x : List (Fin m × Bool), ∃ b : FreeGroup (Fin m),
        b ^ n ∈ relators n r ∧ b.toWord.length = a.toWord.length ∧
        x <+: (List.replicate K b.toWord).flatten ∧ 16 * a.toWord.length ≤ x.length ∧
        (∀ t, x <+: v t) ∧
        min (raw false).length (raw true).length < x.length + 30 * a.toWord.length := by
  have hpoint : ∀ t : Bool, ∃ q e₁ e₂ e₃ : FreeGroup (Fin m), ∃ v : List (Fin m × Bool),
      IsCanonicalTriangle n (r - 1) e₁ e₂ e₃ ∧ R t = e₂.toWord ++ q.toWord ∧
        raw t = d₂.toWord ++ v ++ e₁.toWord ∧
        (rankCanonicalForm n (r - 1) (A t * C t)).toWord =
          p.toWord ++ d₃.toWord ++ v ++ e₃.toWord ++ q.toWord ∧
        (raw t).length < v.length + 30 * a.toWord.length := by
    intro t
    obtain ⟨_, q, e₁, e₂, e₃, v, hE, _, _, hR, _, _, hv, hword, hbudget⟩ :=
      exists_two_triangle_middle_retention_of_reduced_complement m n hm hn hbound r hr hprev
        a d₁ d₂ d₃ (A t) (C t) ha hD (hA t) (hC t) L p.toWord (R t) (raw t) (middle t) (cap t)
        hleft (hfirst t) (hwordA t) (hwordC t) (hred t) K (hperiod t).isInfix
        ((Nat.mul_le_mul_right a.toWord.length (by omega : 30 ≤ 46)).trans (hlong t))
    exact ⟨q, e₁, e₂, e₃, v, hE, hR, hv, hword, hbudget⟩
  choose q e₁ e₂ e₃ v houtput using hpoint
  have hfull : ∀ t, d₂.toWord ++ v t <+: (List.replicate K a.toWord).flatten := by
    intro t
    exact (show d₂.toWord ++ v t <+: raw t from
      ⟨(e₁ t).toWord, (houtput t).2.2.1.symm⟩).trans (hperiod t)
  have hvlong : ∀ t, 16 * a.toWord.length ≤ (v t).length := by
    intro t
    have hlow := hlong t
    have hbudget := (houtput t).2.2.2.2
    omega
  have hcommon : ∃ x : List (Fin m × Bool), (∀ t, x <+: v t) ∧
      16 * a.toWord.length ≤ x.length ∧
      min (raw false).length (raw true).length < x.length + 30 * a.toWord.length := by
    by_cases hlen : (v false).length ≤ (v true).length
    · have hp : v false <+: v true := (List.prefix_append_right_inj d₂.toWord).mp
        (List.prefix_of_prefix_length_le (hfull false) (hfull true)
          (by simp only [List.length_append]; omega))
      refine ⟨v false, ?_, hvlong false, ?_⟩
      · intro t
        cases t with
        | false => exact List.prefix_refl _
        | true => exact hp
      · have hbudget := (houtput false).2.2.2.2
        omega
    · have hp : v true <+: v false := (List.prefix_append_right_inj d₂.toWord).mp
        (List.prefix_of_prefix_length_le (hfull true) (hfull false)
          (by simp only [List.length_append]; omega))
      refine ⟨v true, ?_, hvlong true, ?_⟩
      · intro t
        cases t with
        | false => exact hp
        | true => exact List.prefix_refl _
      · have hbudget := (houtput true).2.2.2.2
        omega
  obtain ⟨x, hxv, hxlong, hbudget⟩ := hcommon
  have hprefix : d₂.toWord ++ x <+: (List.replicate K a.toWord).flatten :=
    ((List.prefix_append_right_inj d₂.toWord).mpr (hxv false)).trans (hfull false)
  obtain ⟨b, hb, hblen, hxb, _⟩ := exists_rank_period_at_cut m n hm hn hbound r hr hprev
    a ha d₂.toWord x K hprefix
  exact ⟨q, e₁, e₂, e₃, v, houtput, x, b, hb, hblen, hxb, hxlong, hxv, hbudget⟩

end BurnsideX.Proof

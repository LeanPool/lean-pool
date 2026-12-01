/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ProlongationBound
public import LeanPool.BurnsideX.Proof.Turns.ShortMiddle

/-! # Literal triangle-side containment of complement prolongations -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A left prolongation stays in one of the two sides already controlled by
the triangle. The common full period upgrades the existing length bound to
literal containment; the two sides are never combined into a free word. -/
theorem left_prolongation_suffix_of_triangle_side (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A a d₁ d₂ d₃ : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (ha : a ^ n ∈ relators n r) (htri : IsCanonicalTriangle n (r - 1) d₁ d₂ d₃)
    (P u R middle cap : List (Fin m × Bool))
    (hword : A.toWord = P ++ d₁.toWord ++ u ++ R)
    (K : ℕ) (huperiod : FreeGroup.invRev u <:+: (List.replicate K (a⁻¹).toWord).flatten)
    (hulen : 15 * a.toWord.length ≤ u.length)
    (hmidlen : a.toWord.length ≤ middle.length)
    (hrawperiod : List.HasPeriod (FreeGroup.invRev u ++ d₂.toWord ++ middle) a.toWord.length)
    (hcapperiod : List.HasPeriod (cap ++ middle) a.toWord.length)
    (hcontext : cap <:+ P ++ d₃.toWord) :
    cap <:+ d₂.toWord ∨ cap <:+ d₃.toWord := by
  have hmax := left_prolongation_length_le_max m n hm hn hbound r hr hprev
    A a d₁ d₂ d₃ hA ha htri P u R middle cap hword K huperiod hulen hmidlen
      hrawperiod hcapperiod hcontext
  by_cases hsmall : cap.length ≤ d₂.toWord.length
  · left
    have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun h =>
      (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp h))
    exact isSuffix_of_hasPeriod_common_suffix cap d₂.toWord middle a.toWord.length
      hapos hmidlen hcapperiod
      (hrawperiod.infix ⟨FreeGroup.invRev u, [], by simp only [List.append_nil, List.append_assoc]⟩)
      hsmall
  · right
    exact List.suffix_of_suffix_length_le hcontext (List.suffix_append P d₃.toWord) (by omega)

/-- The reflected actual source and triangle give the corresponding literal
right-side containment. In particular this does not posit a fresh inverse turn. -/
theorem right_prolongation_prefix_of_triangle_side (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A a v e₁ e₂ e₃ : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (ha : a ^ n ∈ relators n r) (htri : IsCanonicalTriangle n (r - 1) e₁ e₂ e₃)
    (L u Q middle D cap : List (Fin m × Bool))
    (hword : A.toWord = L ++ u ++ e₂.toWord ++ Q)
    (hu : u <+: (List.replicate n a.toWord).flatten)
    (hv : v = (a ^ n)⁻¹ * FreeGroup.mk u)
    (hvword : v.toWord = D ++ middle ++ e₁.toWord)
    (hulen : 15 * a.toWord.length ≤ u.length)
    (hmidlen : a.toWord.length ≤ middle.length)
    (hcapperiod : List.HasPeriod (middle ++ cap) a.toWord.length)
    (hcontext : cap <+: e₃.toWord ++ Q) :
    cap <+: e₁.toWord ∨ cap <+: e₃.toWord := by
  have hcyc := (root_properties_of_pow_mem_relators n r (by omega) hr a ha).2
  have hainv : a⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega : 0 < n) hr hprev (a ^ n) ha
  have hcuts := hasPeriod_complementary_cuts a hcyc n u hu v hv
  have hleftperiod : List.HasPeriod
      (u ++ (e₁⁻¹).toWord ++ FreeGroup.invRev middle) a.toWord.length := by
    apply hcuts.2.infix
    refine ⟨[], FreeGroup.invRev D, ?_⟩
    simp only [List.nil_append, hvword, FreeGroup.invRev_append,
      ← FreeGroup.toWord_inv, List.append_assoc]
  have hwordinv : (A⁻¹).toWord = FreeGroup.invRev Q ++ (e₂⁻¹).toWord ++
      FreeGroup.invRev u ++ FreeGroup.invRev L := by
    simp only [FreeGroup.toWord_inv, hword, FreeGroup.invRev_append, List.append_assoc]
  have huinv : FreeGroup.invRev (FreeGroup.invRev u) <:+:
      (List.replicate n (a⁻¹)⁻¹.toWord).flatten := by
    simpa only [FreeGroup.invRev_invRev, inv_inv] using hu.isInfix
  have hcontextinv : FreeGroup.invRev cap <:+ FreeGroup.invRev Q ++ (e₃⁻¹).toWord := by
    simpa only [FreeGroup.invRev_append, ← FreeGroup.toWord_inv] using invRev_isPrefix hcontext
  have h := left_prolongation_suffix_of_triangle_side m n hm hn hbound r hr hprev
    A⁻¹ a⁻¹ e₂⁻¹ e₁⁻¹ e₃⁻¹ (canonicalWords_inv (hprev (r - 1) le_rfl) A hA)
      hainv (htri.reverse hprev) (FreeGroup.invRev Q) (FreeGroup.invRev u)
        (FreeGroup.invRev L) (FreeGroup.invRev middle) (FreeGroup.invRev cap) hwordinv n huinv
          (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hulen)
          (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hmidlen)
          (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_invRev,
              FreeGroup.invRev_length] using hleftperiod)
          (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length,
              FreeGroup.invRev_append] using hasPeriod_invRev (middle ++ cap) a.toWord.length
                  hcapperiod)
          hcontextinv
  rcases h with h | h
  · left
    simpa only [← FreeGroup.toWord_inv, inv_inv, FreeGroup.invRev_invRev] using invRev_isSuffix h
  · right
    simpa only [← FreeGroup.toWord_inv, inv_inv, FreeGroup.invRev_invRev] using invRev_isSuffix h

end BurnsideX.Proof

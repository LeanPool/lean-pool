/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.OutputCases
public import LeanPool.BurnsideX.Proof.Rank.SelectedCorrectionTriangles

/-! # The same selected two-triangle output with canonical-input provenance -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Both actual selected corrections retain their canonical inputs and complete tuple equalities, as
well as their rank-one shape when
the current rank is two. The long complement and both literal cancellation
seams are the same as in the existing two-triangle construction. -/
theorem exists_selected_two_triangle_output_of_three_canonical_factors (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankConstructionHypotheses m n i triangles)
    (a Z₁ Z₂ Z₃ : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (hZ₁ : Z₁ ∈ canonicalWords n (r - 1))
    (hZ₂ : Z₂ ∈ canonicalWords n (r - 1))
    (hZ₃ : Z₃ ∈ canonicalWords n (r - 1))
    (L R v W T : List (Fin m × Bool))
    (hword₁ : Z₁.toWord = L ++ W)
    (hword₂ : Z₂.toWord = FreeGroup.invRev W ++ v ++ T)
    (hword₃ : Z₃.toWord = FreeGroup.invRev T ++ R)
    (hcomplement : FreeGroup.IsReduced (L ++ v ++ R))
    (K : ℕ) (hperiod : v <:+: (List.replicate K a.toWord).flatten)
    (hlong : 30 * a.toWord.length ≤ v.length) :
    ∃ L' R' d₁ d₂ d₃ e₁ e₂ e₃ : FreeGroup (Fin m), ∃ v' : List (Fin m × Bool),
      IsCanonicalTriangle n (r - 1) d₁ d₂ d₃ ∧
      IsCanonicalTriangle n (r - 1) e₁ e₂ e₃ ∧
      (r = 2 → RankOneCorrectionShapeHypotheses m d₁ d₂ d₃ ∧
        RankOneCorrectionShapeHypotheses m e₁ e₂ e₃) ∧ v' ≠ [] ∧
      L = L'.toWord ++ d₁.toWord ∧ R = e₂.toWord ++ R'.toWord ∧
      v = d₂.toWord ++ v' ++ e₁.toWord ∧
      (rankCanonicalForm n (r - 1) (Z₁ * Z₂ * Z₃)).toWord =
        L'.toWord ++ d₃.toWord ++ v' ++ e₃.toWord ++ R'.toWord ∧
      v.length < v'.length + 30 * a.toWord.length ∧
      (∃ H K p q X : FreeGroup (Fin m), H ∈ canonicalWords n (r - 1) ∧
        K ∈ canonicalWords n (r - 1) ∧
        triangles (r - 1) H K = (p, q, X, d₁, d₂, d₃)) ∧
      (∃ H K p q X : FreeGroup (Fin m), H ∈ canonicalWords n (r - 1) ∧
        K ∈ canonicalWords n (r - 1) ∧
        triangles (r - 1) H K = (p, q, X, e₁, e₂, e₃)) := by
  have hcore : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  have hvne : v ≠ [] := by
    intro hzero
    rw [hzero, List.length_nil] at hlong
    omega
  have hright : FreeGroup.IsReduced (v ++ T) := by
    have hZ₂red : FreeGroup.IsReduced Z₂.toWord := FreeGroup.isReduced_toWord
    apply hZ₂red.infix
    exact ⟨FreeGroup.invRev W, [], by
      simpa only [List.append_nil, List.append_assoc] using hword₂.symm⟩
  have hred : FreeGroup.IsReduced (L ++ (v ++ T)) := by
    simpa only [List.append_assoc] using
      FreeGroup.IsReduced.append_overlap hcomplement.left_of_append hright hvne
  obtain ⟨p₀, q₀, d₁, d₂, d₃, hDselected, hD, hDshape, hp₀, hq₀, hfirstoutput⟩ :=
    exists_selected_triangle_with_rankOne_shape (by omega) hn
      (hprev (r - 1) le_rfl) Z₁ Z₂ hZ₁ hZ₂
      L (v ++ T) W hword₁ (by simpa only [List.append_assoc] using hword₂) hred
  obtain ⟨V, hqV, hvV, _⟩ := periodic_prefix_retained_by_triangle
    m n hm hn hbound r hr hcore a q₀ d₁ d₂ d₃ ha hD v T K hperiod
      (by omega) hq₀
  have hmiddleword : (rankCanonicalForm n (r - 1) (Z₁ * Z₂)).toWord =
      (p₀.toWord ++ d₃.toWord ++ V) ++ T := by
    simp only [hfirstoutput, hqV, List.append_assoc]
  have hrightcomplement : FreeGroup.IsReduced (v ++ R) := by
    apply hcomplement.infix
    exact ⟨L, [], by simp only [List.append_nil, List.append_assoc]⟩
  have hdshort : d₂.toWord.length < 15 * a.toWord.length :=
    rank_fractional_infix_length_lt_of_powerFreeModulo m n hm hn hbound r hr hcore
      a d₂ ha 15 K hD.free.2.1 d₂.toWord (List.infix_refl _)
      ((show d₂.toWord <+: v from ⟨V, hvV.symm⟩).isInfix.trans hperiod)
  have hVne : V ≠ [] := by
    intro hz
    have h := congrArg List.length hvV
    simp only [hz, List.append_nil] at h
    omega
  have hleftReduced : FreeGroup.IsReduced (p₀.toWord ++ d₃.toWord ++ V) := by
    have h : FreeGroup.IsReduced ((p₀.toWord ++ d₃.toWord ++ V) ++ T) := by
      rw [← hmiddleword]
      exact FreeGroup.isReduced_toWord
    exact h.left_of_append
  have hrightReduced : FreeGroup.IsReduced (V ++ R) := by
    have h : FreeGroup.IsReduced (d₂.toWord ++ (V ++ R)) := by
      simpa only [hvV, List.append_assoc] using hrightcomplement
    exact h.right_of_append
  have hsecondReduced : FreeGroup.IsReduced ((p₀.toWord ++ d₃.toWord ++ V) ++ R) :=
    FreeGroup.IsReduced.append_overlap hleftReduced hrightReduced hVne
  obtain ⟨p, q, e₁, e₂, e₃, hEselected, hE, hEshape, hp, hq, hsecondoutput⟩ :=
    exists_selected_triangle_with_rankOne_shape (by omega) hn
      (hprev (r - 1) le_rfl) (rankCanonicalForm n (r - 1) (Z₁ * Z₂)) Z₃
      (rankCanonicalForm_mem (hcore (r - 1) le_rfl) _) hZ₃
      (p₀.toWord ++ d₃.toWord ++ V) R T hmiddleword hword₃ hsecondReduced
  obtain ⟨v', hv', hL, hR, _, _, hv, houtput, hbound'⟩ :=
    two_triangle_middle_retention m n hm hn hbound r hr hcore
      a d₁ d₂ d₃ e₁ e₂ e₃ p q
      (rankCanonicalForm n (r - 1) ((rankCanonicalForm n (r - 1) (Z₁ * Z₂)) * Z₃))
      ha hD hE L p₀.toWord R v V hp₀.symm hvV hp hq hsecondoutput K hperiod hlong
  refine ⟨p₀, q, d₁, d₂, d₃, e₁, e₂, e₃, v', hD, hE, ?_, hv', hL, hR, hv, ?_, hbound', ?_, ?_⟩
  · intro hrank
    have hi : r - 1 = 1 := by omega
    exact ⟨hDshape hi, hEshape hi⟩
  · simpa only [rankCanonicalForm_mul_left (hcore (r - 1) le_rfl)] using houtput
  · exact ⟨Z₁, Z₂, p₀, q₀, FreeGroup.mk W, hZ₁, hZ₂, hDselected⟩
  · exact ⟨rankCanonicalForm n (r - 1) (Z₁ * Z₂), Z₃, p, q, FreeGroup.mk T,
      rankCanonicalForm_mem (hcore (r - 1) le_rfl) _, hZ₃, hEselected⟩

end BurnsideX.Proof

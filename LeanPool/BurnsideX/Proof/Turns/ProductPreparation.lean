/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Powers.FractionalCaps
public import LeanPool.BurnsideX.Proof.Turns.MaximalSeam
public import LeanPool.BurnsideX.Proof.Turns.ProductTriangles
public import LeanPool.BurnsideX.Proof.Turns.TriangleRetention

/-!
# Preparing a product of opposite fractional powers

The right maximal occurrence retains its actual ambient word. The two
normalized inputs use a single cap, which then cancels completely.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The product-preparation lemma, with literal witnesses and actual fractional
lengths. The suffixes may be empty or full. The retained prefix loses strictly
less than fifteen periods of the uncancelled periodic part. -/
theorem exists_periodic_product_preparation (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a L R A : FreeGroup (Fin m)) (a₂ a₃ T : List (Fin m × Bool))
    (ha : a ^ n ∈ relators n r) (ha₂ : a₂ <:+ a.toWord) (ha₃ : a₃ <:+ a.toWord)
    (M K : ℕ)
    (hleft : ∃ C ∈ canonicalWords n (r - 1),
      L.toWord ++ a₂ ++ (List.replicate M a.toWord).flatten <+: C.toWord)
    (hA : A ∈ canonicalWords n (r - 1))
    (hmax : IsMaximalRankOccurrence n r A (R⁻¹).toWord
      (a₃ ++ (List.replicate K a.toWord).flatten) T)
    (hlong : 30 * a.toWord.length ≤
      (a₃ ++ (List.replicate K a.toWord).flatten).length)
    (hgap : (a₃ ++ (List.replicate K a.toWord).flatten).length +
      15 * a.toWord.length ≤ (a₂ ++ (List.replicate M a.toWord).flatten).length) :
    ∃ p q d₁ d₂ d₃ : FreeGroup (Fin m), ∃ w₀ : List (Fin m × Bool),
      IsCanonicalTriangle n (r - 1) d₁ d₂ d₃ ∧
      p.toWord = L.toWord ++ w₀ ∧
      p.toWord ++ d₁.toWord ++ a₃ ++ (List.replicate K a.toWord).flatten =
        L.toWord ++ a₂ ++ (List.replicate M a.toWord).flatten ∧
      d₂.toWord ++ q.toWord = R.toWord ∧
      (rankCanonicalForm n (r - 1)
        ((L * FreeGroup.mk a₂ * a ^ M) * (R⁻¹ * FreeGroup.mk a₃ * a ^ K)⁻¹)).toWord =
          p.toWord ++ d₃.toWord ++ q.toWord ∧
      w₀ <+: a₂ ++ (List.replicate M a.toWord).flatten ∧
      (a₂ ++ (List.replicate M a.toWord).flatten).length <
        w₀.length + (a₃ ++ (List.replicate K a.toWord).flatten).length +
          15 * a.toWord.length := by
  have haprop := root_properties_of_pow_mem_relators n r (by omega) hr a ha
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun h => haprop.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  have hlen (b : List (Fin m × Bool)) (N : ℕ) :
      (b ++ (List.replicate N a.toWord).flatten).length = b.length + N * a.toWord.length := by
    simp only [List.length_append, List.length_flatten, List.map_replicate,
      List.sum_replicate, nsmul_eq_mul, Nat.cast_id]
  have hK : 15 ≤ K := by
    have hb := ha₃.length_le
    rw [hlen] at hlong
    by_contra hshort
    have hmul := Nat.mul_le_mul_right a.toWord.length (show K ≤ 14 by omega)
    omega
  have hM : 15 ≤ M := by
    have hb := ha₂.length_le
    rw [hlen, hlen] at hgap
    rw [hlen] at hlong
    by_contra hshort
    have hmul := Nat.mul_le_mul_right a.toWord.length (show M ≤ 14 by omega)
    omega
  obtain ⟨C, hC, hCprefix⟩ := hleft
  have hocc : ∃ C ∈ canonicalWords n (r - 1),
      (List.replicate 15 a.toWord).flatten <:+: C.toWord := by
    refine ⟨C, hC, (flatten_replicate_prefix a.toWord hM).isInfix.trans ?_⟩
    apply List.IsInfix.trans _ hCprefix.isInfix
    exact ⟨L.toWord ++ a₂, [], by simp only [List.append_nil]⟩
  have hnot := relator_not_mem_earlier_of_definition n r (by omega) hr (a ^ n) ha
  obtain ⟨Z, _, hcap⟩ := exists_universal_fractional_cap_and_inverse
    m n hm hn hbound (r - 1) hprev a haprop.1 haprop.2 hnot hocc
  have hleftlong : 30 * a.toWord.length ≤ a₂.length + M * a.toWord.length := by
    simp only [hlen] at hlong hgap
    omega
  obtain ⟨hX, _⟩ := hcap a₂ ha₂ L M hleftlong ⟨C, hC, hCprefix⟩
  have hrightprefix : (R⁻¹).toWord ++ a₃ ++
      (List.replicate K a.toWord).flatten <+: A.toWord := by
    refine ⟨T, ?_⟩
    simpa only [List.append_assoc] using
      (((isMaximalRankOccurrence_iff n r A _ _ T).mp hmax).2.1).symm
  obtain ⟨_, hY⟩ := hcap a₃ ha₃ R⁻¹ K (by rwa [hlen] at hlong)
    ⟨A, hA, hrightprefix⟩
  have hinput : FreeGroup.IsReduced
      (L.toWord ++ (a₂ ++ (List.replicate (M - 15) a.toWord).flatten) ++ Z.toWord) := by
    have hred : FreeGroup.IsReduced
        (rankCanonicalForm n (r - 1) (L * FreeGroup.mk a₂ * a ^ M)).toWord :=
      FreeGroup.isReduced_toWord
    simpa only [hX, List.append_assoc] using hred
  have hmax' : IsMaximalRankOccurrence n r A (FreeGroup.invRev R.toWord)
      (a₃ ++ (List.replicate K a.toWord).flatten) T := by
    simpa only [FreeGroup.toWord_inv] using hmax
  obtain ⟨w, hw, hwlong, hred⟩ := exists_reduced_periodic_cancellation
    m n hm hn hbound r hr hprev A L.toWord R.toWord T Z.toWord a₂ a₃ a ha
    ha₂ ha₃ M K hM hK hmax' hinput hgap
  let X := L * FreeGroup.mk a₂ * a ^ M
  let Y := (R⁻¹ * FreeGroup.mk a₃ * a ^ K)⁻¹
  let W := a₃ ++ (List.replicate (K - 15) a.toWord).flatten ++ Z.toWord
  have hXword : (rankCanonicalForm n (r - 1) X).toWord = (L.toWord ++ w) ++ W := by
    simpa only [X, W, List.append_assoc] using hX.trans
      (by simpa only [List.append_assoc] using congrArg (fun v => L.toWord ++ v ++ Z.toWord) hw)
  have hYword : (rankCanonicalForm n (r - 1) Y).toWord = FreeGroup.invRev W ++ R.toWord := by
    simpa only [Y, W, FreeGroup.invRev_append, invRev_flatten_replicate,
      ← FreeGroup.toWord_inv, inv_inv, List.append_assoc] using hY
  obtain ⟨p, q, d₁, d₂, d₃, htri, hp, hq, hprod⟩ :=
    exists_triangle_after_known_cancellation (hprev (r - 1) le_rfl)
      (rankCanonicalForm n (r - 1) X) (rankCanonicalForm n (r - 1) Y)
      (rankCanonicalForm_mem (hprev (r - 1) le_rfl) X)
      (rankCanonicalForm_mem (hprev (r - 1) le_rfl) Y)
      (L.toWord ++ w) R.toWord W hXword hYword hred
  have hwfull : w ++ (a₃ ++ (List.replicate K a.toWord).flatten) =
      a₂ ++ (List.replicate M a.toWord).flatten := by
    have hsplit (b : List (Fin m × Bool)) (N : ℕ) (hN : 15 ≤ N) :
        b ++ (List.replicate N a.toWord).flatten =
          (b ++ (List.replicate (N - 15) a.toWord).flatten) ++
            (List.replicate 15 a.toWord).flatten := by
      rw [List.append_assoc, ← List.flatten_append, ← List.replicate_add,
        Nat.sub_add_cancel hN]
    rw [hsplit a₂ M hM, hsplit a₃ K hK, hw]
    simp only [List.append_assoc]
  have hwperiod : w <:+: (List.replicate (M + 1) a.toWord).flatten := by
    have hws : w <+: a₂ ++ (List.replicate M a.toWord).flatten :=
      ⟨a₃ ++ (List.replicate K a.toWord).flatten, hwfull⟩
    obtain ⟨b, hb⟩ := ha₂
    apply hws.isInfix.trans
    refine ⟨b, [], ?_⟩
    rw [List.append_nil, List.replicate_succ, List.flatten_cons, ← List.append_assoc, hb]
  obtain ⟨w₀, hp₀, hw₀, hretained⟩ := periodic_suffix_retained_by_triangle
    m n hm hn hbound r hr hprev a p d₁ d₂ d₃ ha htri L.toWord w (M + 1)
      hwperiod hwlong hp
  have hwhole : a₂ ++ (List.replicate M a.toWord).flatten =
      w₀ ++ d₁.toWord ++ a₃ ++ (List.replicate K a.toWord).flatten := by
    simpa only [hw₀, List.append_assoc] using hwfull.symm
  refine ⟨p, q, d₁, d₂, d₃, w₀, htri, hp₀, ?_, hq, ?_, ?_, ?_⟩
  · simpa only [hp₀, List.append_assoc] using
      congrArg (fun v => L.toWord ++ v) hwhole.symm
  · simpa only [rankCanonicalForm_mul_left (hprev (r - 1) le_rfl),
      rankCanonicalForm_mul_right (hprev (r - 1) le_rfl), X, Y] using hprod
  · exact ⟨d₁.toWord ++ a₃ ++ (List.replicate K a.toWord).flatten,
      by simpa only [List.append_assoc] using hwhole.symm⟩
  · have hlength := congrArg List.length hwfull
    simp only [List.length_append] at hlength ⊢
    omega

end BurnsideX.Proof

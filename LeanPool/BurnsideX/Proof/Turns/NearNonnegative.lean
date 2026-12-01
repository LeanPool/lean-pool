/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.PaddedFactors
public import LeanPool.BurnsideX.Proof.Turns.OutputCases
public import LeanPool.BurnsideX.ART.Turns.OutputSuffix

/-! # Types 3 and 4 when fewer than fifteen positive periods remain -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- If n≤k<n+15, the second full cancellation consumes the entire inverse
padding tail. The output therefore has a truncated first side or no first
side, and its right tail satisfies the source's strict suffix bound. -/
theorem exists_near_nonnegative_turn_output (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a A v : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (hA : A ∈ canonicalWords n (r - 1)) (L u R b : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (k : ℕ) (hb : b <+: a.toWord) (hnk : n ≤ k) (hk : k < n + 15)
    (hu : u = (List.replicate k a.toWord).flatten ++ b)
    (hv : v = (a ^ n)⁻¹ * FreeGroup.mk u) :
    ∃ B p q d₁ d₂ d₃ e₁ e₂ e₃ : FreeGroup (Fin m), IsRankTurn n r A B ∧
      B = rankCanonicalForm n (r - 1) (FreeGroup.mk L * v * FreeGroup.mk R) ∧
      IsCanonicalTriangle n (r - 1) d₁ d₂ d₃ ∧
      IsCanonicalTriangle n (r - 1) e₁ e₂ e₃ ∧ L = p.toWord ++ d₁.toWord ∧
      q.toWord <:+ (List.replicate (15 + k - n) a.toWord).flatten ++ b ++ R ∧
      q.toWord.length < ((List.replicate (15 + k - n) a.toWord).flatten ++ b ++ R).length ∧
      ((∃ D' : List (Fin m × Bool), D' ≠ [] ∧ D' <+: d₃.toWord ∧
          B.toWord = p.toWord ++ D' ++ e₃.toWord ++ q.toWord) ∨
        ∃ L' : List (Fin m × Bool), L' <+: L ∧
          B.toWord = L' ++ e₃.toWord ++ q.toWord) := by
  have hup : u <+: (List.replicate (k + 1) a.toWord).flatten := by
    rw [hu, List.replicate_succ', List.flatten_append, List.flatten_singleton]
    exact (List.prefix_append_right_inj _).mpr hb
  have hword : A.toWord = L ++ (List.replicate k a.toWord).flatten ++ b ++ R := by
    simpa only [hu, List.append_assoc] using
      (((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1)
  obtain ⟨Y, X, Z₁, Z₂, Z₃, hZ₁, hZ₂, hZ₃, hw₁, hw₂, hw₃, hnormalize⟩ :=
    exists_canonical_padded_turn_factors m n hm hn hbound r hr hprev
      a A v ha hA L b R hb k 30 (by omega) hk (by omega) hword (by simpa only [← hu] using hv)
  obtain ⟨p, q₀, d₁, d₂, d₃, V, hD, hL, hUV, hq₀, hF, hretained, _⟩ :=
    exists_first_turn_triangle_from_outer_caps m n hm hn hbound r hr hprev
      a A Z₁ Z₂ ha L u R X.toWord Y.toWord hmax (k + 1) hup hZ₁ hZ₂
        30 (2 * 30 + n - k) (by omega) hw₁ (by
          simpa only [FreeGroup.toWord_inv] using hw₂)
  let F := rankCanonicalForm n (r - 1) (Z₁ * Z₂)
  have hFword : F.toWord = p.toWord ++ d₃.toWord ++ V ++ FreeGroup.invRev Y.toWord := hF
  obtain ⟨P, q, c, e₁, e₂, e₃, hE, hreal, X₀, hc, hpositions⟩ :=
    exists_selected_three_turn_output_positions (hprev (r - 1) le_rfl)
      F Z₃ (rankCanonicalForm_mem (hprev (r - 1) le_rfl) _) hZ₃
        p.toWord d₃.toWord V Y.toWord ((List.replicate 30 a.toWord).flatten ++ b ++ R)
          hFword (by simpa only [List.append_assoc] using hw₃)
  obtain ⟨_, hleft, hright, hred, _⟩ :=
    (triangleRealizes_iff n (r - 1) F Z₃ P q c e₁ e₂ e₃).mp hreal
  let J := 30 + n - k
  have hindex : 2 * 30 + n - k - 30 = J := by dsimp [J]; omega
  have hVsuffix : V <:+ (List.replicate J (a⁻¹).toWord).flatten := by
    refine ⟨d₂.toWord, ?_⟩
    simpa only [hindex] using hUV.symm
  have hVprefix : FreeGroup.invRev V <+: (List.replicate J a.toWord).flatten := by
    simpa only [invRev_flatten_replicate, FreeGroup.toWord_inv,
      FreeGroup.invRev_invRev] using invRev_isSuffix hVsuffix
  have hlength (N : ℕ) : (List.replicate N a.toWord).flatten.length = N * a.toWord.length := by
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id]
  have hVlen : V.length ≤ 30 * a.toWord.length := by
    have h := hVsuffix.length_le
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id, FreeGroup.toWord_inv, FreeGroup.invRev_length] at h
    exact h.trans (Nat.mul_le_mul_right a.toWord.length (by dsimp [J]; omega))
  have hcancel := cancellation_length_ge_aligned_periodic_tails F Z₃
    (p.toWord ++ d₃.toWord) V Y.toWord
      ((List.replicate 30 a.toWord).flatten ++ b) R a.toWord
      (P.toWord ++ e₁.toWord) (e₂.toWord ++ q.toWord) c.toWord
        (by simpa only [List.append_assoc] using hFword)
        (by simpa only [List.append_assoc] using hw₃) J 31 hVprefix
        (by
          have hpow : (List.replicate 31 a.toWord).flatten =
              (List.replicate 30 a.toWord).flatten ++ a.toWord := by
            simpa only [List.flatten_append, List.flatten_singleton] using
              congrArg List.flatten (show List.replicate 31 a.toWord =
                List.replicate 30 a.toWord ++ [a.toWord] from List.replicate_succ')
          rw [hpow]
          exact (List.prefix_append_right_inj _).mpr hb)
        hleft (by simpa only [FreeGroup.toWord_inv, List.append_assoc] using hright)
        (by simpa only [List.append_assoc] using hred)
  have hmin : min V.length ((List.replicate 30 a.toWord).flatten ++ b).length = V.length := by
    apply min_eq_left
    rw [List.length_append, hlength]
    omega
  rw [hmin, hc, List.length_append, FreeGroup.invRev_length] at hcancel
  have hfirst : (30 + n - k) * a.toWord.length < V.length + 15 * a.toWord.length := by
    simpa only [hindex, J, List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id, FreeGroup.toWord_inv, FreeGroup.invRev_length] using hretained
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  have htail := turn_right_context_proper_suffix F Z₃ (p.toWord ++ d₃.toWord)
    V Y.toWord R a.toWord b (P.toWord ++ e₁.toWord) e₂.toWord q.toWord c.toWord
      hapos hb 30 n k J (by omega) hk
        (by simpa only [List.append_assoc] using hFword) hw₃ hVprefix hfirst
          hleft (by simpa only [FreeGroup.toWord_inv, List.append_assoc] using hright) hred
  have htail' : q.toWord <:+ (List.replicate (15 + k - n) a.toWord).flatten ++ b ++ R ∧
      q.toWord.length < ((List.replicate (15 + k - n) a.toWord).flatten ++ b ++ R).length := by
    rcases htail with hsmall | hlarge
    · omega
    · exact hlarge.2
  let B := rankCanonicalForm n (r - 1) (FreeGroup.mk L * v * FreeGroup.mk R)
  have hB : rankCanonicalForm n (r - 1) (F * Z₃) = B := by
    simpa only [F, B, rankCanonicalForm_mul_left (hprev (r - 1) le_rfl)] using hnormalize
  have hturn : IsRankTurn n r A B := by
    apply (isRankTurn_iff n r A B).mpr
    refine ⟨hA, L, u, R, a, k + 1, hmax, ha, hup, ?_⟩
    simp only [B, hv, mul_assoc]
  refine ⟨B, p, q, d₁, d₂, d₃, e₁, e₂, e₃, hturn, rfl, hD, hE, hL,
    htail'.1, htail'.2, ?_⟩
  rcases hpositions with ⟨v', hvne, hV, _⟩ | hside | hleftside
  · have hlen := congrArg List.length hV
    have hvpos := List.length_pos_iff.mpr hvne
    simp only [List.length_append] at hlen
    omega
  · left
    obtain ⟨D', hne, hprefix, _, houtput⟩ := hside
    exact ⟨D', hne, hprefix, by simpa only [hB] using houtput⟩
  · right
    obtain ⟨L', hprefix, houtput⟩ := hleftside
    refine ⟨L', hprefix.trans ⟨d₁.toWord, hL.symm⟩, ?_⟩
    simpa only [hB] using houtput

end BurnsideX.Proof

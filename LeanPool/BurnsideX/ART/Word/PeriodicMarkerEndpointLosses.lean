/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.RepeatedMarkerCut
public import LeanPool.BurnsideX.ART.Word.OccurrenceContainment

/-! # Combined losses at the two ends of an actual repeated-word window -/

@[expose] public section

namespace ART

/-- Two markers can be lost at either endpoint, but the two special
extension exclusions prevent losing two at both. The initial and final
cyclic pieces stay in the original tested power throughout the argument. -/
theorem periodic_marker_combined_endpoint_losses {α : Type*}
    (word u middle z P Q U V block marker H b₂ e₂ : List α)
    (hword : word = u ++ middle ++ z)
    (hblock : block = marker ++ H) (hphase : block = V ++ U)
    (M : ℕ) (hM : 3 ≤ M)
    (hpower : word = P ++ U ++ (List.replicate M block).flatten ++ V ++ Q)
    (hb₂ : b₂ <+: marker) (he₂ : e₂ <:+ marker)
    (hsmall : b₂.length + e₂.length ≤ marker.length)
    (hleftSpan : ¬block ++ marker <:+: u)
    (hrightSpan : ¬block ++ marker <:+: z)
    (hleftExtension : ¬e₂ ++ H ++ marker <:+: u)
    (hrightExtension : ¬block ++ b₂ <:+: z) :
    ∃ left right : ℕ, left + right ≤ 3 ∧
      ∀ k, left ≤ k → k + right < M →
        u.length ≤ (P ++ U).length + k * block.length ∧
          (P ++ U).length + k * block.length + marker.length ≤ (u ++ middle).length := by
  have hstartLen : (P ++ U).length = P.length + U.length := List.length_append
  have hmiddleLen : (u ++ middle).length = u.length + middle.length := List.length_append
  have hnilLen : ([] : List α).length = 0 := rfl
  have hmarkerle : marker.length ≤ block.length := by
    rw [hblock, List.length_append]
    omega
  have hstep : (M - 1) * block.length = (M - 2) * block.length + block.length := by
    rw [show M - 1 = (M - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
  have hstep' : (M - 2) * block.length = (M - 3) * block.length + block.length := by
    rw [show M - 2 = (M - 3) + 1 by omega, Nat.add_mul, Nat.one_mul]
  have hcut (i : ℕ) (hi : i + 1 < M) :
      word = ((P ++ U) ++ (List.replicate i block).flatten) ++ (block ++ marker) ++
        (H ++ (List.replicate (M - i - 1 - 1) block).flatten ++ (V ++ Q)) := by
    have h := repeated_marker_cut block marker H (P ++ U) (V ++ Q) hblock M i 1 hi
    simpa only [List.replicate_one, List.flatten_singleton, List.append_assoc] using
      (show word = (P ++ U) ++ (List.replicate M block).flatten ++ (V ++ Q) from by
        simpa only [List.append_assoc] using hpower).trans h
  have hleft : u.length ≤ (P ++ U).length + 2 * block.length := by
    by_contra hbad
    apply hleftSpan
    apply isInfix_of_literal_interval_containment word
      ((P ++ U) ++ (List.replicate 0 block).flatten) (block ++ marker)
      (H ++ (List.replicate (M - 0 - 1 - 1) block).flatten ++ (V ++ Q)) [] u (middle ++ z)
      (hcut 0 (by omega)) (by simpa only [List.nil_append, List.append_assoc] using hword)
    · simp only [List.length_nil]
      omega
    · simp only [List.replicate_zero, List.flatten_nil, List.append_nil, List.length_append]
      omega
  have hright : (P ++ U).length + (M - 3) * block.length + marker.length ≤
      (u ++ middle).length := by
    by_contra hbad
    apply hrightSpan
    apply isInfix_of_literal_interval_containment word
      ((P ++ U) ++ (List.replicate (M - 2) block).flatten) (block ++ marker)
      (H ++ (List.replicate (M - (M - 2) - 1 - 1) block).flatten ++ (V ++ Q))
      (u ++ middle) z [] (hcut (M - 2) (by omega))
      (by simpa only [List.append_nil] using hword)
    · simp only [List.length_append, PowerRemainder.length_flatten_replicate]
      omega
    · have hlen := congrArg List.length (hcut (M - 2) (by omega))
      have hwordlen := congrArg List.length hword
      simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hlen hwordlen ⊢
      omega
  have hcombined : u.length ≤ (P ++ U).length + block.length ∨
      (P ++ U).length + (M - 2) * block.length + marker.length ≤ (u ++ middle).length := by
    by_contra hbad
    have hleftBad : (P ++ U).length + block.length < u.length := by omega
    have hrightBad : (u ++ middle).length <
        (P ++ U).length + (M - 2) * block.length + marker.length := by omega
    by_cases hroom : b₂.length ≤ V.length
    · have hbblock : b₂ <+: block := hb₂.trans ⟨H, hblock.symm⟩
      have hVblock : V <+: block := ⟨U, hphase.symm⟩
      obtain ⟨V', hV'⟩ := List.prefix_of_prefix_length_le hbblock hVblock hroom
      have hlast : word = ((P ++ U) ++ (List.replicate (M - 1) block).flatten) ++
          (block ++ b₂) ++ (V' ++ Q) := by
        rw [hpower, show M = (M - 1) + 1 by omega, List.replicate_succ',
          List.flatten_append, List.flatten_singleton, ← hV']
        simp only [List.append_assoc, Nat.add_sub_cancel]
      apply hrightExtension
      apply isInfix_of_literal_interval_containment word _ _ _ (u ++ middle) z [] hlast
        (by simpa only [List.append_nil] using hword)
      · simp only [List.length_append, PowerRemainder.length_flatten_replicate]
        omega
      · have hlen := congrArg List.length hlast
        have hwordlen := congrArg List.length hword
        simp only [List.length_append] at hlen hwordlen ⊢
        omega
    · have heH : e₂ ++ H <:+ block := by
        obtain ⟨D, hD⟩ := he₂
        refine ⟨D, ?_⟩
        rw [hblock, ← hD, List.append_assoc]
      have hU : U <:+ block := ⟨V, hphase.symm⟩
      have hroom' : (e₂ ++ H).length ≤ U.length := by
        have hlen := congrArg List.length (hblock.symm.trans hphase)
        simp only [List.length_append] at hlen ⊢
        omega
      obtain ⟨D, hD⟩ := List.suffix_of_suffix_length_le heH hU hroom'
      have hfirst : word = (P ++ D) ++ (e₂ ++ H ++ marker) ++
          (H ++ (List.replicate (M - 1) block).flatten ++ V ++ Q) := by
        rw [hpower, show M = (M - 1) + 1 by omega, List.replicate_succ,
          List.flatten_cons, ← hD, hblock]
        simp only [List.append_assoc, Nat.add_sub_cancel]
      apply hleftExtension
      apply isInfix_of_literal_interval_containment word _ _ _ [] u (middle ++ z) hfirst
        (by simpa only [List.nil_append, List.append_assoc] using hword)
      · simp only [List.length_nil]
        omega
      · have hDlen := congrArg List.length hD
        simp only [List.length_append] at hDlen ⊢
        omega
  rcases hcombined with hleftOne | hrightOne
  · refine ⟨1, 2, by omega, ?_⟩
    intro k hk hkM
    constructor
    · have hmul := Nat.mul_le_mul_right block.length hk
      simp only [Nat.one_mul] at hmul
      omega
    · have hmul := Nat.mul_le_mul_right block.length (show k ≤ M - 3 by omega)
      omega
  · refine ⟨2, 1, by omega, ?_⟩
    intro k hk hkM
    constructor
    · have hmul := Nat.mul_le_mul_right block.length hk
      omega
    · have hmul := Nat.mul_le_mul_right block.length (show k ≤ M - 2 by omega)
      omega

end ART

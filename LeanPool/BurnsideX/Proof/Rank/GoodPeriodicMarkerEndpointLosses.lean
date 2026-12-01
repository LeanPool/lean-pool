/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.SmallGapInterface
public import LeanPool.BurnsideX.Proof.Rank.PeriodicMarkerWindows
public import Mathlib.Data.Finset.Card
public import LeanPool.BurnsideX.Proof.Rank.GoodCyclicMarkerExtensions
public import LeanPool.BurnsideX.ART.Word.PeriodicMarkerEndpointLosses

/-! # The good nesting phase in a power between two maximal occurrences -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Choose a good nesting phase of the supplied current marker
and carry the paper's powers-between lower bound at the actual central
cuts. The selected repeated block stays within the ORIGINAL tested power.
The longest cyclic fractional prefix supplies the two endpoint exclusions;
their combined loss is at most three, in addition to one cyclic crop. -/
theorem exists_good_periodic_marker_phase_with_endpoint_losses_and_fractional_prefix (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ j, j ≤ s - 1 → RankCoreHypotheses m n j triangles)
    (A : FreeGroup (Fin m)) (L u middle w R : List (Fin m × Bool))
    (_hA : A ∈ canonicalWords n (s - 1))
    (hword : A.toWord = L ++ u ++ middle ++ w ++ R)
    (_hleft : IsMaximalRankOccurrence n s A L u (middle ++ w ++ R))
    (_hright : IsMaximalRankOccurrence n s A (L ++ u ++ middle) w R)
    (hleftLong : ∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n s ∧
      u <+: (List.replicate K b.toWord).flatten ∧ 16 * b.toWord.length ≤ u.length)
    (hrightLong : ∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n s ∧
      w <+: (List.replicate K b.toWord).flatten ∧ 16 * b.toWord.length ≤ w.length)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ j ≤ s, relators n j)) (hc : c ^ n ∈ relators n s)
    (d : ℕ) (hd : d = 15 ∨ d = 30)
    (hcyclic : ∃ phase : ℕ,
      (List.replicate d c.toWord).flatten <:+: a.toWord.rotate phase)
    (N : ℕ) (hN : 15 ≤ N) (P Q : List (Fin m × Bool))
    (hcut : u ++ middle ++ w = P ++ (List.replicate N a.toWord).flatten ++ Q) :
    ∃ b : FreeGroup (Fin m), ∃ block H P' Q' : List (Fin m × Bool), ∃ M : ℕ,
      b ^ n ∈ relators n s ∧ List.IsRotated b.toWord c.toWord ∧
      List.IsRotated block a.toWord ∧ block = (List.replicate d b.toWord).flatten ++ H ∧
      A.toWord = P' ++ (List.replicate M block).flatten ++ Q' ∧
      (L ++ P).length ≤ P'.length ∧
      P'.length + M * block.length ≤ (L ++ P).length + N * a.toWord.length ∧
      M = N - 1 ∧
      ∃ U V marker T : List (Fin m × Bool), ∃ K : ℕ, ∃ e : FreeGroup (Fin m),
        a.toWord = U ++ V ∧ block = V ++ U ∧ P' = L ++ P ++ U ∧ Q' = V ++ Q ++ R ∧
        block = marker ++ T ∧ marker <+: (List.replicate K b.toWord).flatten ∧
        d * b.toWord.length ≤ marker.length ∧ e ^ n ∈ relators n s ∧
        e.toWord.length = b.toWord.length ∧ (List.replicate 2 e.toWord).flatten <:+ marker ∧
        (∀ B : FreeGroup (Fin m), B ^ n ∈ relators n s → ∀ J : ℕ,
          (¬block ++ (List.replicate 2 b.toWord).flatten <:+:
            (List.replicate J B.toWord).flatten) ∧
          (¬(List.replicate 2 e.toWord).flatten ++ T ++ marker <:+:
            (List.replicate J B.toWord).flatten)) ∧
      ∃ left right : ℕ, N + left + right ≤ M + 4 ∧
        ∀ k, left ≤ k → k + right < M →
          (L ++ u).length ≤ P'.length + k * block.length ∧
            P'.length + k * block.length + (List.replicate d b.toWord).flatten.length ≤
              (L ++ u).length + middle.length := by
  obtain ⟨b, e, block, marker, T, K, hb, he, hroot, hrotate, hblock,
    hmarker, hmarkerLong, helen, hesuffix, hexclude⟩ :=
    exists_good_cyclic_marker_extensions m n hm hn hbound s (by omega) hprev a c ha
      hcan.cyclicallyReduced hnot hc d (by rcases hd with rfl | rfl <;> omega) hcyclic
  have hmarkerPrefix : (List.replicate d b.toWord).flatten <+: marker := by
    apply List.prefix_of_prefix_length_le
      (flatten_replicate_prefix b.toWord (le_max_left d K))
      (hmarker.trans (flatten_replicate_prefix b.toWord (le_max_right d K)))
    simpa only [PowerRemainder.length_flatten_replicate] using hmarkerLong
  obtain ⟨Z, hZ⟩ := hmarkerPrefix
  have hblockMarker : block = (List.replicate d b.toWord).flatten ++ (Z ++ T) := by
    rw [hblock, ← hZ, List.append_assoc]
  have htwo : (List.replicate 2 b.toWord).flatten <+: marker := by
    apply (flatten_replicate_prefix b.toWord (show 2 ≤ d by rcases hd with rfl | rfl <;>
        omega)).trans
    exact ⟨Z, hZ⟩
  have hsmall : (List.replicate 2 b.toWord).flatten.length +
      (List.replicate 2 e.toWord).flatten.length ≤ marker.length := by
    simp only [PowerRemainder.length_flatten_replicate, helen]
    have hmul := Nat.mul_le_mul_right b.toWord.length
      (show 4 ≤ d by rcases hd with rfl | rfl <;> omega)
    omega
  obtain ⟨phase, hphasele, hphase⟩ := List.isRotated_iff_mod.mp hrotate.symm
  let U := a.toWord.take phase
  let V := a.toWord.drop phase
  have hUV : a.toWord = U ++ V := (List.take_append_drop phase a.toWord).symm
  have hphase' : block = V ++ U := by
    rw [← hphase, List.rotate_eq_drop_append_take hphasele]
  have hblocklen : block.length = a.toWord.length := hrotate.perm.length_eq
  have hrep : (List.replicate N a.toWord).flatten =
      U ++ (List.replicate (N - 1) block).flatten ++ V := by
    have hfirst : (List.replicate N a.toWord).flatten =
        a.toWord ++ (List.replicate (N - 1) a.toWord).flatten := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [List.replicate_succ, List.flatten_cons]
    rw [hfirst, hUV, List.append_assoc, append_flatten_replicate_swap, ← hphase']
    simp only [List.append_assoc]
  have hpower : u ++ middle ++ w =
      P ++ U ++ (List.replicate (N - 1) block).flatten ++ V ++ Q := by
    rw [hcut, hrep]
    simp only [List.append_assoc]
  obtain ⟨bLeft, JLeft, hbLeft, hu, _⟩ := hleftLong
  obtain ⟨bRight, JRight, hbRight, hw, _⟩ := hrightLong
  have hspan (B : FreeGroup (Fin m)) (hB : B ^ n ∈ relators n s) (J : ℕ)
      (X : List (Fin m × Bool)) (hX : X <+: (List.replicate J B.toWord).flatten) :
      ¬block ++ marker <:+: X := by
    intro hsub
    have hpre : block ++ (List.replicate 2 b.toWord).flatten <+: block ++ marker :=
      (List.prefix_append_right_inj _).mpr htwo
    exact (hexclude B hB J).1 (hpre.isInfix.trans (hsub.trans hX.isInfix))
  obtain ⟨left, right, hbudget, hinside⟩ := periodic_marker_combined_endpoint_losses
    (u ++ middle ++ w) u middle w P Q U V block marker T
      (List.replicate 2 b.toWord).flatten (List.replicate 2 e.toWord).flatten rfl
      hblock hphase' (N - 1) (by omega) hpower htwo hesuffix hsmall
      (hspan bLeft hbLeft JLeft u hu) (hspan bRight hbRight JRight w hw)
      (fun hsub => (hexclude bLeft hbLeft JLeft).2 (hsub.trans hu.isInfix))
      (fun hsub => (hexclude bRight hbRight JRight).1 (hsub.trans hw.isInfix))
  refine ⟨b, block, Z ++ T, L ++ P ++ U, V ++ Q ++ R, N - 1,
    hb, hroot, hrotate, hblockMarker, ?_, ?_, ?_, rfl,
    U, V, marker, T, K, e, hUV, hphase', rfl, rfl, hblock, hmarker, hmarkerLong,
    he, helen, hesuffix, hexclude, left, right, ?_, ?_⟩
  · calc
      A.toWord = L ++ (u ++ middle ++ w) ++ R := by
        simpa only [List.append_assoc] using hword
      _ = _ := by rw [hcut, hrep]; simp only [List.append_assoc]
  · simp only [List.length_append]
    omega
  · have hUlen : U.length ≤ a.toWord.length := by
      have hlen := congrArg List.length hUV
      simp only [List.length_append] at hlen
      omega
    have hmul : N * a.toWord.length = (N - 1) * a.toWord.length + a.toWord.length := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [Nat.add_mul, Nat.one_mul]
    simp only [List.length_append, hblocklen]
    omega
  · omega
  · intro k hk hkM
    have h := hinside k hk hkM
    have hmarklen := (show (List.replicate d b.toWord).flatten <+: marker from ⟨Z, hZ⟩).length_le
    simp only [List.length_append] at h ⊢
    omega

/-- Project the original endpoint-loss statement from the same good phase.
The stronger construction above also retains its fractional prefix,
endpoint exclusions and actual cyclic crop for joint boundary arguments. -/
theorem exists_good_periodic_marker_phase_with_endpoint_losses (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ j, j ≤ s - 1 → RankCoreHypotheses m n j triangles)
    (A : FreeGroup (Fin m)) (L u middle w R : List (Fin m × Bool))
    (hA : A ∈ canonicalWords n (s - 1))
    (hword : A.toWord = L ++ u ++ middle ++ w ++ R)
    (hleft : IsMaximalRankOccurrence n s A L u (middle ++ w ++ R))
    (hright : IsMaximalRankOccurrence n s A (L ++ u ++ middle) w R)
    (hleftLong : ∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n s ∧
      u <+: (List.replicate K b.toWord).flatten ∧ 16 * b.toWord.length ≤ u.length)
    (hrightLong : ∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n s ∧
      w <+: (List.replicate K b.toWord).flatten ∧ 16 * b.toWord.length ≤ w.length)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ j ≤ s, relators n j)) (hc : c ^ n ∈ relators n s)
    (d : ℕ) (hd : d = 15 ∨ d = 30)
    (hcyclic : ∃ phase : ℕ,
      (List.replicate d c.toWord).flatten <:+: a.toWord.rotate phase)
    (N : ℕ) (hN : 15 ≤ N) (P Q : List (Fin m × Bool))
    (hcut : u ++ middle ++ w = P ++ (List.replicate N a.toWord).flatten ++ Q) :
    ∃ b : FreeGroup (Fin m), ∃ block H P' Q' : List (Fin m × Bool), ∃ M : ℕ,
      b ^ n ∈ relators n s ∧ List.IsRotated b.toWord c.toWord ∧
      List.IsRotated block a.toWord ∧ block = (List.replicate d b.toWord).flatten ++ H ∧
      A.toWord = P' ++ (List.replicate M block).flatten ++ Q' ∧
      (L ++ P).length ≤ P'.length ∧
      P'.length + M * block.length ≤ (L ++ P).length + N * a.toWord.length ∧
      M = N - 1 ∧ ∃ left right : ℕ, N + left + right ≤ M + 4 ∧
        ∀ k, left ≤ k → k + right < M →
          (L ++ u).length ≤ P'.length + k * block.length ∧
            P'.length + k * block.length + (List.replicate d b.toWord).flatten.length ≤
              (L ++ u).length + middle.length := by
  obtain ⟨b, block, H, P', Q', M, hb, hroot, hrotate, hblock, hpower,
    hstart, hend, hM, U, V, marker, T, K, e, _hUV, _hVU, _hP, _hQ,
    _hmarker, _hperiod, _hlong, _he, _helen, _hsuffix, _hexclude, hbudget⟩ :=
    exists_good_periodic_marker_phase_with_endpoint_losses_and_fractional_prefix
      m n hm hn hbound s hs hprev A L u middle w R hA hword hleft hright
      hleftLong hrightLong a c ha hcan hnot hc d hd hcyclic N hN P Q hcut
  exact ⟨b, block, H, P', Q', M, hb, hroot, hrotate, hblock, hpower, hstart, hend, hM, hbudget⟩

end BurnsideX.Proof

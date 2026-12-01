/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GoodCyclicMarkerExtensions

/-! # The same selected cyclic marker and its actual original crop -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Retain the already constructed good marker phase together with its
literal original cut. The crop identity applies to every positive exponent. -/
theorem exists_good_cyclic_marker_crop
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ j, j ≤ s - 1 → RankCoreHypotheses m n j triangles)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ j ≤ s, relators n j)) (hc : c ^ n ∈ relators n s)
    (hCyclic : ∃ phase : ℕ,
      (List.replicate 15 c.toWord).flatten <:+: a.toWord.rotate phase) :
    ∃ b a' : FreeGroup (Fin m), ∃ U V H : List (Fin m × Bool),
      b ^ n ∈ relators n s ∧
      a.toWord = U ++ V ∧ a'.toWord = V ++ U ∧
      a'.toWord = (List.replicate 15 b.toWord).flatten ++ H ∧
      List.IsRotated a'.toWord a.toWord ∧ IsPrimitive a' ∧
      IsCyclicallyCanonical n (s - 1) a' ∧ a' ^ n ∉ (⋃ j ≤ s, relators n j) ∧
      U.length ≤ a.toWord.length ∧
      ∀ N : ℕ, 1 ≤ N → (List.replicate N a.toWord).flatten =
        U ++ (List.replicate (N - 1) a'.toWord).flatten ++ V := by
  obtain ⟨b, _e, block, marker, T, K, hb, _he, _hbRot, hRotate, hBlock,
      hMarker, hLong, _heLen, _heSuffix, _hExclude⟩ :=
    exists_good_cyclic_marker_extensions m n hm hn hbound s (by omega) hprev a c ha
      hcan.cyclicallyReduced hnot hc 15 le_rfl hCyclic
  have hMarkerPrefix : (List.replicate 15 b.toWord).flatten <+: marker := by
    apply List.prefix_of_prefix_length_le
      (flatten_replicate_prefix b.toWord (le_max_left 15 K))
      (hMarker.trans (flatten_replicate_prefix b.toWord (le_max_right 15 K)))
    simpa only [PowerRemainder.length_flatten_replicate] using hLong
  obtain ⟨Z, hZ⟩ := hMarkerPrefix
  have hBlockMarker : block = (List.replicate 15 b.toWord).flatten ++ (Z ++ T) := by
    rw [hBlock, ← hZ, List.append_assoc]
  obtain ⟨phase, hPhaseLe, hPhase⟩ := List.isRotated_iff_mod.mp hRotate.symm
  let U := a.toWord.take phase
  let V := a.toWord.drop phase
  have hUV : a.toWord = U ++ V := (List.take_append_drop phase a.toWord).symm
  have hPhaseCut : block = V ++ U := by
    rw [← hPhase, List.rotate_eq_drop_append_take hPhaseLe]
  let a' := FreeGroup.mk block
  have hCyc : FreeGroup.IsCyclicallyReduced block := by
    rw [← hPhase]
    exact cyclicallyReduced_rotate a.toWord hcan.cyclicallyReduced phase
  have hWord' : a'.toWord = block := by
    rw [FreeGroup.toWord_mk, hCyc.isReduced.reduce_eq]
  have hPrim' : IsPrimitive a' := by
    change IsPrimitive (FreeGroup.mk block)
    rw [← hPhase]
    exact ha.rotate phase
  have hCan' : IsCyclicallyCanonical n (s - 1) a' := by
    change IsCyclicallyCanonical n (s - 1) (FreeGroup.mk block)
    rw [← hPhase]
    exact IsCyclicallyCanonical.rotate_of_core m n hm hn hbound (s - 1) hprev hcan phase
  have hNot' : a' ^ n ∉ (⋃ j ≤ s, relators n j) := by
    change (FreeGroup.mk block) ^ n ∉ _
    rw [← hPhase]
    exact rotated_pow_not_mem_relators_upto_of_previous m n hm hn hbound s (by omega)
      hprev a hcan.cyclicallyReduced hnot phase
  refine ⟨b, a', U, V, Z ++ T, hb, hUV, ?_, ?_, ?_, hPrim', hCan', hNot', ?_, ?_⟩
  · simpa only [hWord'] using hPhaseCut
  · simpa only [hWord'] using hBlockMarker
  · simpa only [hWord'] using hRotate
  · have hLength := congrArg List.length hUV
    simp only [List.length_append] at hLength
    omega
  · intro N hN
    have hFirst : (List.replicate N a.toWord).flatten =
        a.toWord ++ (List.replicate (N - 1) a.toWord).flatten := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [List.replicate_succ, List.flatten_cons]
    rw [hFirst, hUV, List.append_assoc, append_flatten_replicate_swap, ← hPhaseCut, hWord']
    simp only [List.append_assoc]

end BurnsideX.Proof

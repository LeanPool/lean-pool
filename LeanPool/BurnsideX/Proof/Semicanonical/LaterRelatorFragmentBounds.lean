/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicMarkerWindows
public import LeanPool.BurnsideX.ART.Word.FourFreePieceMarkerCount

/-! # Later-root bounds in actual retained-factor and four-free-piece outputs -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A later root is cyclically canonical at the earlier old rank and its
n-th power is absent through the earlier current rank. -/
theorem later_relator_root_earlier_data (m n : ℕ) (i s : ℕ)
    (hn : 0 < n) (hi : 2 ≤ i) (his : i < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ j, j ≤ s - 1 → RankCoreHypotheses m n j triangles)
    (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n s) :
    IsCyclicallyCanonical n (i - 1) b ∧ b ^ n ∉ (⋃ j ≤ i, relators n j) := by
  have hcyc := cyclicallyCanonical_of_pow_mem_relators n s hn (by omega) b hb
  refine ⟨IsCyclicallyCanonical.mono_rank_of_core hprev hcyc (by omega), ?_⟩
  have hnot := relator_not_mem_earlier_of_definition n s hn (by omega) (b ^ n) hb
  intro hearly
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hearly
  obtain ⟨hji, hbj⟩ := Set.mem_iUnion.mp hj
  exact hnot (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨by omega, hbj⟩⟩)

/-- A later-rank fractional power in an earlier relator fraction is
shorter than two LATER periods. Both actual starting phases are allowed. -/
theorem different_rank_relator_fraction_length_lt_two (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (i s : ℕ)
    (hi : 2 ≤ i) (his : i < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ j, j ≤ s - 1 → RankCoreHypotheses m n j triangles)
    (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n i) (hb : b ^ n ∈ relators n s)
    (M K : ℕ) (u : List (Fin m × Bool))
    (hua : u <:+: (List.replicate M a.toWord).flatten)
    (hub : u <:+: (List.replicate K b.toWord).flatten) :
    u.length < 2 * b.toWord.length := by
  obtain ⟨hcan, hnot⟩ := later_relator_root_earlier_data m n i s (by omega) hi his hprev b hb
  have hbprim := (root_properties_of_pow_mem_relators n s (by omega) (by omega) b hb).1
  exact new_relator_overlap_lt_two_periods m n hm hn hbound i hi
    (fun j hj => hprev j (by omega)) b a hbprim hcan hnot ha K M u hub hua

/-- At earlier rank i ≥ 3, nesting supplies an actual rank-i cyclic
marker in the later root. An old free cap excludes that marker. The
rank-two case is intentionally not asserted: its marker may have rank one. -/
theorem old_free_cap_later_relator_fraction_length_lt_two (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (i s : ℕ)
    (hi : 3 ≤ i) (his : i < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ j, j ≤ s - 1 → RankCoreHypotheses m n j triangles)
    (D b : FreeGroup (Fin m)) (hD : IsPowerFreeModulo n (i - 1) 15 D)
    (hb : b ^ n ∈ relators n s) (K : ℕ) (u : List (Fin m × Bool))
    (huD : u <:+: D.toWord) (hub : u <:+: (List.replicate K b.toWord).flatten) :
    u.length < 2 * b.toWord.length := by
  obtain ⟨hcan, hnot⟩ :=
    later_relator_root_earlier_data m n i s (by omega) (by omega) his hprev b hb
  have hbprim := (root_properties_of_pow_mem_relators n s (by omega) (by omega) b hb).1
  obtain ⟨c, _, _, hc, hmarker⟩ := exists_rank_relator_cyclicPowerSubword m n hm hn hbound i hi
    (hprev (i - 1) (by omega)) b hbprim hcan hnot
  apply current_relator_free_overlap_lt_two_periods n i b c hc hmarker K u D.toWord
    ?_ hub huD
  intro d hd hsub
  have hdprim := (root_properties_of_pow_mem_relators n i (by omega) (by omega) d hd).1
  have hdnot := relator_not_mem_earlier_of_definition n i (by omega) (by omega) (d ^ n) hd
  exact (isPowerFreeModulo_iff n (i - 1) 15 D).mp hD d hdprim hdnot hsub

private theorem exists_four_positioned_cyclic_markers_of_six_period_trace
    {α : Type*} (period marker word u : List α) (K : ℕ)
    (hperiod : u <:+: (List.replicate K period).flatten)
    (hlong : 6 * period.length ≤ u.length)
    (hu : u <:+: word)
    (hmarker : ∃ i : ℕ, marker <:+: period.rotate i) :
    ∃ start : ℕ, ∀ k : ℕ, k < 4 → ∃ L R : List α,
      word = L ++ marker ++ R ∧ L.length = start + k * period.length := by
  obtain ⟨P, Q, hcut, hpre⟩ := exists_cyclic_cut_of_replicate_infix period u K hperiod
  let a := Q ++ P
  have haLen : a.length = period.length := by
    simp only [a, hcut, List.length_append, Nat.add_comm]
  obtain ⟨i, hi⟩ := hmarker
  have hrot : List.IsRotated a period := by
    dsimp only [a]
    rw [hcut]
    exact List.isRotated_append
  obtain ⟨j, hj⟩ := hrot.trans
    (show List.IsRotated period (period.rotate i) from ⟨i, rfl⟩)
  have hmarkerDouble : marker <:+: a ++ a := by
    apply hi.trans
    rw [← hj]
    exact rotate_isInfix_double a j
  obtain ⟨S, T, hST⟩ := hmarkerDouble
  have hSix : (List.replicate 6 a).flatten <+: u := by
    apply List.prefix_of_prefix_length_le
      (flatten_replicate_prefix a (show 6 ≤ K + 7 by omega))
      (hpre.trans (flatten_replicate_prefix a (show K + 1 ≤ K + 7 by omega)))
    simpa only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id, haLen] using hlong
  obtain ⟨tail, htail⟩ := hSix
  obtain ⟨U, V, hUV⟩ := hu
  refine ⟨U.length + S.length, ?_⟩
  intro k hk
  refine ⟨U ++ (List.replicate k a).flatten ++ S,
    T ++ (List.replicate (4 - k) a).flatten ++ tail ++ V, ?_, ?_⟩
  · have hCount : k + 2 + (4 - k) = 6 := by omega
    have hPower : (List.replicate 6 a).flatten =
        (List.replicate k a).flatten ++ (a ++ a) ++
          (List.replicate (4 - k) a).flatten := by
      rw [← hCount, List.replicate_add, List.flatten_append,
        List.replicate_add, List.flatten_append]
      simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil]
    rw [← hUV, ← htail, hPower, ← hST]
    simp only [List.append_assoc]
  · simp only [List.length_append, List.length_flatten, List.map_replicate,
      List.sum_replicate, nsmul_eq_mul, Nat.cast_id, haLen]
    omega

/-- Four separate old free pieces have a six-bound at a later rank. The
same cyclic marker phase is used in all four pieces. No concatenation is
declared free, and no independent two-period estimates are added. -/
theorem not_hasLargeRankPower_later_of_four_old_free_pieces (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (i s : ℕ)
    (hi : 3 ≤ i) (his : i < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ j, j ≤ s - 1 → RankCoreHypotheses m n j triangles)
    (B D₀ D₁ D₂ D₃ : FreeGroup (Fin m))
    (hword : B.toWord = D₀.toWord ++ D₁.toWord ++ D₂.toWord ++ D₃.toWord)
    (h₀ : IsPowerFreeModulo n (i - 1) 15 D₀)
    (h₁ : IsPowerFreeModulo n (i - 1) 15 D₁)
    (h₂ : IsPowerFreeModulo n (i - 1) 15 D₂)
    (h₃ : IsPowerFreeModulo n (i - 1) 15 D₃) :
    ¬HasLargeRankPower n s 6 B := by
  intro hlarge
  obtain ⟨b, hbprim, _, hb, K, u, hperiod, hu, hlong⟩ :=
    (hasLargeRankPower_iff n s 6 B).mp hlarge
  obtain ⟨hcan, hnot⟩ :=
    later_relator_root_earlier_data m n i s (by omega) (by omega) his hprev b hb
  obtain ⟨c, hcprim, _, hc, hmarker⟩ := exists_rank_relator_cyclicPowerSubword
    m n hm hn hbound i hi (hprev (i - 1) (by omega)) b hbprim hcan hnot
  obtain ⟨rotation, hM⟩ := (isCyclicPowerSubword_iff c b).mp hmarker
  let marker := (List.replicate 15 c.toWord).flatten
  have hMarkerLen : marker.length ≤ b.toWord.length := by
    simpa only [List.length_rotate] using hM.length_le
  have hMarkerFree (D : FreeGroup (Fin m))
      (hD : IsPowerFreeModulo n (i - 1) 15 D) : ¬marker <:+: D.toWord :=
    (isPowerFreeModulo_iff n (i - 1) 15 D).mp hD c hcprim
      (relator_not_mem_earlier_of_definition n i (by omega) (by omega) (c ^ n) hc)
  obtain ⟨start, hMarkers⟩ :=
    exists_four_positioned_cyclic_markers_of_six_period_trace b.toWord marker
      B.toWord u K hperiod (by exact_mod_cast hlong.le) hu ⟨rotation, hM⟩
  have hCount := periodic_marker_count_le_three_of_four_free_pieces B.toWord marker
    D₀.toWord D₁.toWord D₂.toWord D₃.toWord 4 start b.toWord.length
    hMarkerLen hword hMarkers (by
      intro F hF
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl | rfl | rfl
      · exact hMarkerFree D₀ h₀
      · exact hMarkerFree D₁ h₁
      · exact hMarkerFree D₂ h₂
      · exact hMarkerFree D₃ h₃)
  omega

end BurnsideX.Proof

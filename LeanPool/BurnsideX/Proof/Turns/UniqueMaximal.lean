/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Maximal
public import LeanPool.BurnsideX.Proof.Turns.Alignment
public import LeanPool.BurnsideX.ART.Word.PeriodGluing

/-!
# Uniqueness of maximal prolongations of long rank occurrences

Phase alignment is proved before comparing period lengths. An overlap of one
whole common period then makes the union periodic, contradicting a strict
enlargement of either maximal occurrence.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Nested maximal fractional intervals coincide, including their literal
contexts. This uses interval maximality, not a choice of preferred witnesses. -/
theorem IsMaximalRankOccurrence.eq_of_interval_containment {m n j : ℕ}
    (A : FreeGroup (Fin m)) (L₁ u₁ R₁ L₂ u₂ R₂ : List (Fin m × Bool))
    (hmax₁ : IsMaximalRankOccurrence n j A L₁ u₁ R₁)
    (hmax₂ : IsMaximalRankOccurrence n j A L₂ u₂ R₂)
    (hstart : L₁.length ≤ L₂.length)
    (hend : L₂.length + u₂.length ≤ L₁.length + u₁.length) :
    L₁ = L₂ ∧ u₁ = u₂ ∧ R₁ = R₂ := by
  obtain ⟨_, hword₁, hperiod₁, _⟩ :=
    (isMaximalRankOccurrence_iff n j A L₁ u₁ R₁).mp hmax₁
  obtain ⟨_, hword₂, _, hbound₂⟩ :=
    (isMaximalRankOccurrence_iff n j A L₂ u₂ R₂).mp hmax₂
  have hlen := hbound₂ L₁ u₁ R₁ hword₁ hperiod₁ hstart hend
  have hleft₁ : L₁ <+: A.toWord :=
    ⟨u₁ ++ R₁, by simpa only [List.append_assoc] using hword₁.symm⟩
  have hleft₂ : L₂ <+: A.toWord :=
    ⟨u₂ ++ R₂, by simpa only [List.append_assoc] using hword₂.symm⟩
  have hLeq : L₁ = L₂ :=
    (List.prefix_of_prefix_length_le hleft₁ hleft₂ hstart).eq_of_length (by omega)
  subst L₂
  have htail : u₁ ++ R₁ = u₂ ++ R₂ := by
    apply List.append_cancel_left (as := L₁)
    simpa only [List.append_assoc] using hword₁.symm.trans hword₂
  have hprefix : u₁ <+: u₂ ++ R₂ := by
    rw [← htail]
    exact List.prefix_append _ _
  have hueq : u₁ = u₂ :=
    (List.prefix_of_prefix_length_le hprefix (List.prefix_append _ _) hlen).eq_of_length (by omega)
  subst u₂
  exact ⟨rfl, rfl, List.append_cancel_left htail⟩

/-- A maximal occurrence cannot acquire a nonempty right extension by gluing
another word of the same period across one whole period of overlap. -/
theorem IsMaximalRankOccurrence.right_extension_eq_nil {m n j : ℕ}
    (A : FreeGroup (Fin m)) (L U V W R T : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n j A L (U ++ V) R)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n j)
    (han : a.toWord ≠ []) (K : ℕ)
    (hfirst : U ++ V <+: (List.replicate K a.toWord).flatten)
    (hsecond : List.HasPeriod (V ++ W) a.toWord.length)
    (hoverlap : a.toWord.length ≤ V.length)
    (hunion : A.toWord = L ++ (U ++ V ++ W) ++ T) : W = [] := by
  have hfirstPeriod : List.HasPeriod (U ++ V) a.toWord.length :=
    (hasPeriod_flatten_replicate a.toWord K).infix hfirst.isInfix
  have hperiod := hasPeriod_append_of_overlap U V W a.toWord.length hfirstPeriod hsecond hoverlap
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr han
  have hK : 0 < K := by
    have hlen := hfirst.length_le
    simp only [List.length_append, List.length_flatten, List.map_replicate,
      List.sum_replicate, nsmul_eq_mul, Nat.cast_id] at hlen
    by_contra hzero
    have hKzero : K = 0 := by omega
    rw [hKzero, zero_mul] at hlen
    omega
  have hapower : a.toWord <+: (List.replicate K a.toWord).flatten := by
    have h := flatten_replicate_prefix a.toWord (show 1 ≤ K by omega)
    simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil] using h
  have haprefix : a.toWord <+: U ++ V :=
    List.prefix_of_prefix_length_le hapower hfirst (by simp only [List.length_append]; omega)
  have haunion : a.toWord <+: U ++ V ++ W :=
    haprefix.trans (List.prefix_append _ _)
  obtain ⟨N, hfull⟩ := exists_replicate_prefix_of_hasPeriod a.toWord (U ++ V ++ W)
    han haunion hperiod
  have hbound := ((isMaximalRankOccurrence_iff n j A L (U ++ V) R).mp hmax).2.2.2
    L (U ++ V ++ W) T hunion ⟨a, N, ha, hfull⟩ le_rfl (by
      simp only [List.length_append]
      omega)
  apply List.length_eq_zero_iff.mp
  simp only [List.length_append] at hbound
  omega

/-- A maximal occurrence containing a long aligned fractional word has the
same period length as that word. The period at the containing occurrence's
start is allowed to be a cyclic shift; phase alignment precedes comparison. -/
theorem IsMaximalRankOccurrence.exists_period_length_eq_of_long_infix
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (j : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ j - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (L v R : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n j A L v R)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n j)
    (u : List (Fin m × Bool)) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hlong : 16 * a.toWord.length ≤ u.length) (hsub : u <:+: v) :
    ∃ b : FreeGroup (Fin m), ∃ N : ℕ, b ^ n ∈ relators n j ∧
      v <+: (List.replicate N b.toWord).flatten ∧ b.toWord.length = a.toWord.length := by
  obtain ⟨hj, _, ⟨b, N, hb, hv⟩, _⟩ :=
    (isMaximalRankOccurrence_iff n j A L v R).mp hmax
  refine ⟨b, N, hb, hv, ?_⟩
  exact rank_period_length_eq_of_long_overlap m n hm hn hbound j hj hprev
    a b ha hb u K N hu (hsub.trans hv.isInfix) hlong

/-- The crossing configuration is rigid when its actual overlap contains the
same long fractional word. The two period witnesses may start in different
phases; only their proved equal lengths are used in gluing the union. -/
theorem IsMaximalRankOccurrence.eq_of_long_overlap_decomposition
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (j : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ j - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (L P V W R₁ R₂ : List (Fin m × Bool))
    (hmax₁ : IsMaximalRankOccurrence n j A L (P ++ V) R₁)
    (hmax₂ : IsMaximalRankOccurrence n j A (L ++ P) (V ++ W) R₂)
    (hunion : A.toWord = L ++ (P ++ V ++ W) ++ R₂)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n j)
    (u : List (Fin m × Bool)) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hlong : 16 * a.toWord.length ≤ u.length) (hsub : u <:+: V) :
    L = L ++ P ∧ P ++ V = V ++ W ∧ R₁ = R₂ := by
  have hsub₁ : u <:+: P ++ V := hsub.trans List.infix_append_right
  have hsub₂ : u <:+: V ++ W := hsub.trans List.infix_append_left
  obtain ⟨b, N, hb, hfirst, hblen⟩ := hmax₁.exists_period_length_eq_of_long_infix
    m n hm hn hbound j hprev A L (P ++ V) R₁ a ha u K hu hlong hsub₁
  obtain ⟨c, M, hc, hsecond, hclen⟩ := hmax₂.exists_period_length_eq_of_long_infix
    m n hm hn hbound j hprev A (L ++ P) (V ++ W) R₂ a ha u K hu hlong hsub₂
  have hsecondPeriod := (hasPeriod_flatten_replicate c.toWord M).infix hsecond.isInfix
  rw [hclen, ← hblen] at hsecondPeriod
  have hj := ((isMaximalRankOccurrence_iff n j A L (P ++ V) R₁).mp hmax₁).1
  have hbprim := (root_properties_of_pow_mem_relators n j (by omega) hj b hb).1
  have hbnonempty : b.toWord ≠ [] := fun h => hbprim.ne_one (FreeGroup.toWord_eq_nil_iff.mp h)
  have hV : b.toWord.length ≤ V.length := by
    have hlen := hsub.length_le
    rw [hblen]
    omega
  have hW := hmax₁.right_extension_eq_nil A L P V W R₁ R₂ b hb hbnonempty N
    hfirst hsecondPeriod hV hunion
  subst W
  have hmax₂' : IsMaximalRankOccurrence n j A (L ++ P) V R₂ := by
    simpa only [List.append_nil] using hmax₂
  simpa only [List.append_nil] using
    hmax₁.eq_of_interval_containment A L (P ++ V) R₁ (L ++ P) V R₂ hmax₂'
      (by simp only [List.length_append]; omega)
      (by simp only [List.length_append]; omega)

/-- A fractional occurrence containing sixteen periods has a unique maximal
prolongation. Literal interval containment fixes the occurrence's position;
phase alignment fixes period lengths before the overlapping intervals glue. -/
theorem IsMaximalRankOccurrence.eq_of_contains_long_occurrence
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (j : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ j - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (L u R : List (Fin m × Bool))
    (hword : A.toWord = L ++ u ++ R)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n j) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hlong : 16 * a.toWord.length ≤ u.length)
    (L₁ u₁ R₁ L₂ u₂ R₂ : List (Fin m × Bool))
    (hmax₁ : IsMaximalRankOccurrence n j A L₁ u₁ R₁)
    (hmax₂ : IsMaximalRankOccurrence n j A L₂ u₂ R₂)
    (hleft₁ : L₁.length ≤ L.length)
    (hright₁ : L.length + u.length ≤ L₁.length + u₁.length)
    (hleft₂ : L₂.length ≤ L.length)
    (hright₂ : L.length + u.length ≤ L₂.length + u₂.length) :
    L₁ = L₂ ∧ u₁ = u₂ ∧ R₁ = R₂ := by
  have hinfix : ∀ L' u' R' M v S : List (Fin m × Bool),
      A.toWord = L' ++ u' ++ R' → A.toWord = M ++ v ++ S →
      M.length ≤ L'.length → L'.length + u'.length ≤ M.length + v.length → u' <:+: v := by
    intro L' u' R' M v S h₁ h₂ hleft hright
    have hp₁ : L' <+: A.toWord := ⟨u' ++ R', by simpa only [List.append_assoc] using h₁.symm⟩
    have hp₂ : M <+: A.toWord := ⟨v ++ S, by simpa only [List.append_assoc] using h₂.symm⟩
    obtain ⟨P, hP⟩ := List.prefix_of_prefix_length_le hp₂ hp₁ hleft
    have htail : P ++ u' ++ R' = v ++ S := by
      apply List.append_cancel_left (as := M)
      simpa only [← hP, List.append_assoc] using h₁.symm.trans h₂
    have hlen := congrArg List.length hP
    simp only [List.length_append] at hlen
    have hpu : P ++ u' <+: v ++ S := ⟨R', htail⟩
    have hpuv := List.prefix_of_prefix_length_le hpu (List.prefix_append v S)
      (by simp only [List.length_append]; omega)
    exact List.infix_append_right.trans hpuv.isInfix
  have hcross : ∀ L₁ u₁ R₁ L₂ u₂ R₂ : List (Fin m × Bool),
      A.toWord = L₁ ++ u₁ ++ R₁ → A.toWord = L₂ ++ u₂ ++ R₂ →
      L₁.length ≤ L₂.length → L₂.length ≤ L₁.length + u₁.length →
      L₁.length + u₁.length ≤ L₂.length + u₂.length →
      ∃ P V W : List (Fin m × Bool), L₂ = L₁ ++ P ∧ u₁ = P ++ V ∧
        u₂ = V ++ W ∧ R₁ = W ++ R₂ := by
    intro L₁ u₁ R₁ L₂ u₂ R₂ hw₁ hw₂ hstart hmeet hend
    have hp₁ : L₁ <+: A.toWord := ⟨u₁ ++ R₁, by simpa only [List.append_assoc] using hw₁.symm⟩
    have hp₂ : L₂ <+: A.toWord := ⟨u₂ ++ R₂, by simpa only [List.append_assoc] using hw₂.symm⟩
    obtain ⟨P, hP⟩ := List.prefix_of_prefix_length_le hp₁ hp₂ hstart
    have htail : u₁ ++ R₁ = P ++ u₂ ++ R₂ := by
      apply List.append_cancel_left (as := L₁)
      simpa only [← hP, List.append_assoc] using hw₁.symm.trans hw₂
    have hPlen := congrArg List.length hP
    simp only [List.length_append] at hPlen
    have hPpref : P <+: u₁ ++ R₁ := ⟨u₂ ++ R₂, by simpa only [List.append_assoc] using htail.symm⟩
    obtain ⟨V, hV⟩ := List.prefix_of_prefix_length_le hPpref (List.prefix_append u₁ R₁) (by omega)
    have hmid : V ++ R₁ = u₂ ++ R₂ := by
      apply List.append_cancel_left (as := P)
      simpa only [← hV, List.append_assoc] using htail
    have hVlen := congrArg List.length hV
    simp only [List.length_append] at hVlen
    have hVpref : V <+: u₂ ++ R₂ := ⟨R₁, hmid⟩
    obtain ⟨W, hW⟩ := List.prefix_of_prefix_length_le hVpref (List.prefix_append u₂ R₂) (by omega)
    have hR : R₁ = W ++ R₂ := by
      apply List.append_cancel_left (as := V)
      simpa only [← hW, List.append_assoc] using hmid
    exact ⟨P, V, W, hP.symm, hV.symm, hW.symm, hR⟩
  have horiented : ∀ L₁ u₁ R₁ L₂ u₂ R₂ : List (Fin m × Bool),
      IsMaximalRankOccurrence n j A L₁ u₁ R₁ → IsMaximalRankOccurrence n j A L₂ u₂ R₂ →
      L₁.length ≤ L.length → L.length + u.length ≤ L₁.length + u₁.length →
      L₂.length ≤ L.length → L.length + u.length ≤ L₂.length + u₂.length →
      L₁.length ≤ L₂.length → L₁ = L₂ ∧ u₁ = u₂ ∧ R₁ = R₂ := by
    intro L₁ u₁ R₁ L₂ u₂ R₂ hmax₁ hmax₂ hleft₁ hright₁ hleft₂ hright₂ hstart
    by_cases hend : L₂.length + u₂.length ≤ L₁.length + u₁.length
    · exact hmax₁.eq_of_interval_containment A L₁ u₁ R₁ L₂ u₂ R₂ hmax₂ hstart hend
    · have hw₁ := ((isMaximalRankOccurrence_iff n j A L₁ u₁ R₁).mp hmax₁).2.1
      have hw₂ := ((isMaximalRankOccurrence_iff n j A L₂ u₂ R₂).mp hmax₂).2.1
      obtain ⟨P, V, W, hL₂, hu₁, hu₂, hR₁⟩ := hcross L₁ u₁ R₁ L₂ u₂ R₂
        hw₁ hw₂ hstart (by omega) (by omega)
      have hVword : A.toWord = L₂ ++ V ++ (W ++ R₂) := by
        rw [hw₂, hu₂]
        simp only [List.append_assoc]
      have hLlen := congrArg List.length hL₂
      have hUlen := congrArg List.length hu₁
      simp only [List.length_append] at hLlen hUlen
      have hsub : u <:+: V := hinfix L u R L₂ V (W ++ R₂) hword hVword hleft₂ (by omega)
      have hunion : A.toWord = L₁ ++ (P ++ V ++ W) ++ R₂ := by
        rw [hw₁, hu₁, hR₁]
        simp only [List.append_assoc]
      have hm₁ : IsMaximalRankOccurrence n j A L₁ (P ++ V) R₁ := by
        simpa only [hu₁] using hmax₁
      have hm₂ : IsMaximalRankOccurrence n j A (L₁ ++ P) (V ++ W) R₂ := by
        simpa only [hL₂, hu₂] using hmax₂
      have heq := hm₁.eq_of_long_overlap_decomposition m n hm hn hbound j hprev
        A L₁ P V W R₁ R₂ hm₂ hunion a ha u K hu hlong hsub
      simpa only [hL₂, hu₁, hu₂] using heq
  by_cases hstart : L₁.length ≤ L₂.length
  · exact horiented L₁ u₁ R₁ L₂ u₂ R₂ hmax₁ hmax₂ hleft₁ hright₁ hleft₂ hright₂ hstart
  · obtain ⟨hL, hu, hR⟩ := horiented L₂ u₂ R₂ L₁ u₁ R₁ hmax₂ hmax₁
      hleft₂ hright₂ hleft₁ hright₁ (by omega)
    exact ⟨hL.symm, hu.symm, hR.symm⟩

end BurnsideX.Proof

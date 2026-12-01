/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.PrefixTurn
public import LeanPool.BurnsideX.Proof.Turns.Prolongation
public import LeanPool.BurnsideX.Proof.Turns.ComplementWitnessUniqueness
public import LeanPool.BurnsideX.Proof.Turns.CommonPrefixCut

/-! # Prefix turns determine the same maximal complement's left cut -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The left contexts of actual maximal complements are equal when their
original maximal occurrences have a common left endpoint and nested words.
Arbitrary Type-2 witnesses are compared with a freshly constructed pair
having a common long prefix trace. -/
theorem rank_complement_left_context_eq_of_prefix_turns (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a : FreeGroup (Fin m)) (A B : Bool → FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (hA : ∀ t, A t ∈ canonicalWords n (r - 1))
    (L : List (Fin m × Bool)) (u R : Bool → List (Fin m × Bool))
    (hmax : ∀ t, IsMaximalRankOccurrence n r (A t) L (u t) (R t))
    (K : Bool → ℕ) (hu : ∀ t, u t <+: (List.replicate (K t) a.toWord).flatten)
    (hprefix : u false <+: u true)
    (hlo : ∀ t, 16 * a.toWord.length ≤ (u t).length)
    (hhi : ∀ t, (u t).length ≤ (n - 46) * a.toWord.length)
    (hB : ∀ t, B t = rankCanonicalForm n (r - 1)
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk (u t) * FreeGroup.mk (R t)))
    (oldP oldD₁ oldD₂ oldD₃ oldE oldRoot : Bool → FreeGroup (Fin m))
    (oldMiddle oldTail : Bool → List (Fin m × Bool))
    (observer : Bool → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (hOld : ∀ t, RankComplementDiagramHypotheses m n r L
      ((a ^ n)⁻¹ * FreeGroup.mk (u t)).toWord (B t)
      (oldP t) (oldD₁ t) (oldD₂ t) (oldD₃ t) (oldE t) (oldRoot t)
      (oldMiddle t) (oldTail t) (observer t) a.toWord.length) :
    (observer false).1 = (observer true).1 := by
  obtain ⟨B₁, p, d₁, d₂, d₃, q, e₁, e₂, e₃, middle, hD, hL, hturns,
    x, c, hc, hclen, hxperiod, hxlong, hx, _⟩ :=
    exists_prefix_rank_turns m n hm hn hbound r hr hprev
      a A ha hA L u R hmax K hu hprefix hlo hhi
  have hB₁ (t : Bool) : B₁ t = B t := by
    exact (hturns t).2.1.trans (by simpa only [mul_assoc] using (hB t).symm)
  have hE (t : Bool) := (hturns t).2.2.1
  have hR (t : Bool) := (hturns t).2.2.2.2.1
  have hraw (t : Bool) := (hturns t).2.2.2.2.2.1
  have hwordB (t : Bool) : (B t).toWord =
      p.toWord ++ d₃.toWord ++ middle t ++ (e₃ t).toWord ++ (q t).toWord := by
    simpa only [hB₁ t] using (hturns t).2.2.2.2.2.2.1
  have hsize (t : Bool) : (u t).length ≤ n * a.toWord.length :=
    (hhi t).trans (Nat.mul_le_mul_right a.toWord.length (Nat.sub_le n 46))
  have huN (t : Bool) : u t <+: (List.replicate n a.toWord).flatten :=
    prefix_replicate_of_prefix_length_le a.toWord (u t) (K t) n (hu t) (hsize t)
  have hmiddleLong (t : Bool) : 16 * a.toWord.length ≤ (middle t).length :=
    hxlong.trans (hx t).length_le
  have hfresh (t : Bool) :
      ∃ fresh : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
      ∃ root : FreeGroup (Fin m),
        RankComplementDiagramHypotheses m n r L ((a ^ n)⁻¹ * FreeGroup.mk (u t)).toWord
          (B t) p d₁ d₂ d₃ (e₁ t) root (middle t)
          ((e₃ t).toWord ++ (q t).toWord) fresh a.toWord.length := by
    have hframe : (A t).toWord =
        p.toWord ++ d₁.toWord ++ u t ++ (e₂ t).toWord ++ (q t).toWord := by
      simpa only [hL, hR t, List.append_assoc] using
        ((isMaximalRankOccurrence_iff n r (A t) L (u t) (R t)).mp (hmax t)).2.1
    obtain ⟨M, v₁, v₂, T, b, J, hmaxV, hb, hperiod, hblen, hcapL, _, _, _, _, _⟩ :=
      exists_bounded_maximal_complement_prolongation m n hm hn hbound r hr hprev
        (A t) (B t) a ((a ^ n)⁻¹ * FreeGroup.mk (u t)) p (q t) d₁ d₂ d₃ (e₁ t) (e₂ t) (e₃ t)
        (hA t) ha hD (hE t) (u t) (middle t) hframe (hwordB t) (huN t) rfl (hraw t)
        ((Nat.mul_le_mul_right a.toWord.length (by omega : 15 ≤ 16)).trans (hlo t)) (hmiddleLong t)
    have hcapLen := congrArg List.length hcapL
    simp only [List.length_append] at hcapLen
    refine ⟨(M, v₁ ++ middle t ++ v₂, T), b, {
      triangle := hD
      free_right := (hE t).free.1
      left := hL
      raw := hraw t
      word := by simpa only [List.append_assoc] using hwordB t
      maximal := hmaxV
      relator := hb
      fractional := ⟨J, hperiod⟩
      period_length := hblen
      contains_start := by dsimp only; omega
      contains_end := by dsimp only; simp only [List.length_append]; omega }⟩
  choose fresh freshRoot hFresh using hfresh
  have hainv : a⁻¹ ^ n ∈ relators n r := by
    rw [inv_pow]
    exact relators_inv_of_core n r (by omega) hr hprev (a ^ n) ha
  have hcomp (t : Bool) := complement_prefix_and_length a
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).2
    n (u t) (K t) (hu t) (hsize t) ((a ^ n)⁻¹ * FreeGroup.mk (u t)) rfl
  have hVlong (t : Bool) :
      46 * (a⁻¹).toWord.length ≤ ((a ^ n)⁻¹ * FreeGroup.mk (u t)).toWord.length := by
    have hsum := (hcomp t).2
    have hupper := hhi t
    have hsplit : (n - 46) * a.toWord.length + 46 * a.toWord.length = n * a.toWord.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 46 ≤ n)]
    simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length]
    omega
  have hBcan (t : Bool) : B t ∈ canonicalWords n (r - 1) := by
    rw [hB t]
    exact rankCanonicalForm_mem (hprev (r - 1) le_rfl) _
  have hsame (t : Bool) : observer t = fresh t := by
    exact (rank_complement_witness_data_eq m n hm hn hbound r hr hprev
      a⁻¹ hainv L ((a ^ n)⁻¹ * FreeGroup.mk (u t)).toWord n (hcomp t).1 (hVlong t)
      (B t) (hBcan t) (oldP t) (oldD₁ t) (oldD₂ t) (oldD₃ t) (oldE t) (oldRoot t)
      p d₁ d₂ d₃ (e₁ t) (freshRoot t) (oldMiddle t) (oldTail t)
      (middle t) ((e₃ t).toWord ++ (q t).toWord) (observer t) (fresh t)
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hOld t)
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hFresh t)).1
  have hrest (t : Bool) : ∃ rest : List (Fin m × Bool), middle t = x ++ rest := by
    obtain ⟨rest, hrest⟩ := hx t
    exact ⟨rest, hrest.symm⟩
  choose rest hrest using hrest
  let P := p.toWord ++ d₃.toWord
  let tail := fun t => rest t ++ (e₃ t).toWord ++ (q t).toWord
  have hword (t : Bool) : (B t).toWord = P ++ x ++ tail t := by
    simpa only [P, tail, hrest t, List.append_assoc] using hwordB t
  have hstart (t : Bool) : (fresh t).1.length ≤ P.length := by
    simpa only [P, List.length_append] using (hFresh t).contains_start
  have hend (t : Bool) : P.length + x.length ≤ (fresh t).1.length + (fresh t).2.1.length := by
    have hstop := (hFresh t).contains_end
    have hlen := (hx t).length_le
    simp only [P, List.length_append]
    omega
  have hleft := maximal_left_context_eq_of_common_prefix_trace m n hm hn hbound r hr hprev
    (B false) (B true) c hc P x (tail false) (tail true)
    (fresh false).1 (fresh false).2.1 (fresh false).2.2
    (fresh true).1 (fresh true).2.1 (fresh true).2.2 n (hword false) (hword true)
    hxperiod (by simpa only [hclen] using hxlong)
    (hFresh false).maximal (hFresh true).maximal (hstart false) (hend false) (hstart true)
        (hend true)
  simpa only [hsame false, hsame true] using hleft

/-- The order of the two original occurrence lengths need not be supplied:
their words are prefixes of the same relator word, so one contains the
other. Consequently the maximal complements have the same left context
whenever the original left context and aligned period agree. -/
theorem rank_complement_left_context_eq_of_common_left_context (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a : FreeGroup (Fin m)) (A B : Bool → FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (hA : ∀ t, A t ∈ canonicalWords n (r - 1))
    (L : List (Fin m × Bool)) (u R : Bool → List (Fin m × Bool))
    (hmax : ∀ t, IsMaximalRankOccurrence n r (A t) L (u t) (R t))
    (K : Bool → ℕ) (hu : ∀ t, u t <+: (List.replicate (K t) a.toWord).flatten)
    (hlo : ∀ t, 16 * a.toWord.length ≤ (u t).length)
    (hhi : ∀ t, (u t).length ≤ (n - 46) * a.toWord.length)
    (hB : ∀ t, B t = rankCanonicalForm n (r - 1)
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk (u t) * FreeGroup.mk (R t)))
    (oldP oldD₁ oldD₂ oldD₃ oldE oldRoot : Bool → FreeGroup (Fin m))
    (oldMiddle oldTail : Bool → List (Fin m × Bool))
    (observer : Bool → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (hOld : ∀ t, RankComplementDiagramHypotheses m n r L
      ((a ^ n)⁻¹ * FreeGroup.mk (u t)).toWord (B t)
      (oldP t) (oldD₁ t) (oldD₂ t) (oldD₃ t) (oldE t) (oldRoot t)
      (oldMiddle t) (oldTail t) (observer t) a.toWord.length) :
    (observer false).1 = (observer true).1 := by
  have huN (t : Bool) : u t <+: (List.replicate n a.toWord).flatten :=
    prefix_replicate_of_prefix_length_le a.toWord (u t) (K t) n (hu t)
      ((hhi t).trans (Nat.mul_le_mul_right a.toWord.length (Nat.sub_le n 46)))
  by_cases hlen : (u false).length ≤ (u true).length
  · exact rank_complement_left_context_eq_of_prefix_turns m n hm hn hbound r hr hprev
      a A B ha hA L u R hmax K hu
      (List.prefix_of_prefix_length_le (huN false) (huN true) hlen)
      hlo hhi hB oldP oldD₁ oldD₂ oldD₃ oldE oldRoot oldMiddle oldTail observer hOld
  · have hreverse : u true <+: u false :=
      List.prefix_of_prefix_length_le (huN true) (huN false) (by omega)
    have hswap := rank_complement_left_context_eq_of_prefix_turns m n hm hn hbound r hr hprev
      a (fun t => A (!t)) (fun t => B (!t)) ha (fun t => hA (!t))
      L (fun t => u (!t)) (fun t => R (!t)) (fun t => hmax (!t))
      (fun t => K (!t)) (fun t => hu (!t)) hreverse
      (fun t => hlo (!t)) (fun t => hhi (!t)) (fun t => hB (!t))
      (fun t => oldP (!t)) (fun t => oldD₁ (!t)) (fun t => oldD₂ (!t))
      (fun t => oldD₃ (!t)) (fun t => oldE (!t)) (fun t => oldRoot (!t))
      (fun t => oldMiddle (!t)) (fun t => oldTail (!t)) (fun t => observer (!t)) (fun t => hOld
          (!t))
    exact hswap.symm

end BurnsideX.Proof

/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ComplementWitnessUniqueness
public import LeanPool.BurnsideX.ART.Word.OffsetPeriodicGuard

/-! # Actual complement guards with prescribed left and right observer reserves -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Keep an arbitrary prescribed raw guard and both prefix classes in an
actual complement diagram. The two budgets yield an ACTUAL decomposition of
the designated maximal observer with the required separate reserves. -/
theorem rank_complement_diagram_offset_guard (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r) (L V : List (Fin m × Bool))
    (K offset count leftReserve rightReserve : ℕ)
    (hV : V <+: (List.replicate K c.toWord).flatten)
    (hVlong : (offset + count + 15 + rightReserve) * c.toWord.length ≤ V.length)
    (hoffset : 15 + leftReserve ≤ offset)
    (B p d₁ d₂ d₃ e root : FreeGroup (Fin m)) (middle tail : List (Fin m × Bool))
    (observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (h : RankComplementDiagramHypotheses m n r L V B p d₁ d₂ d₃ e root
      middle tail observer c.toWord.length) :
    ∃ x y Q observerLeft observerRight : List (Fin m × Bool),
      V = (List.replicate offset c.toWord).flatten ++
        (List.replicate count c.toWord).flatten ++ Q ∧
      middle = x ++ (List.replicate count c.toWord).flatten ++ y ∧
      (List.replicate offset c.toWord).flatten = d₂.toWord ++ x ∧
      Q = y ++ e.toWord ∧
      B.toWord = (p.toWord ++ d₃.toWord ++ x) ++
        (List.replicate count c.toWord).flatten ++ (y ++ tail) ∧
      observer.2.1 = observerLeft ++ (List.replicate count c.toWord).flatten ++ observerRight ∧
      p.toWord ++ d₃.toWord ++ x = observer.1 ++ observerLeft ∧
      y ++ tail = observerRight ++ observer.2.2 ∧
      leftReserve * c.toWord.length < observerLeft.length ∧
      rightReserve * c.toWord.length < observerRight.length ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators n i))
        (FreeGroup.mk (p.toWord ++ d₃.toWord ++ x)) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators n i))
        (FreeGroup.mk L * c ^ offset) ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators n i))
        (FreeGroup.mk ((p.toWord ++ d₃.toWord ++ x) ++
          (List.replicate count c.toWord).flatten)) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators n i))
        (FreeGroup.mk L * c ^ (offset + count)) := by
  have hd₂ : d₂.toWord <+: V :=
    ⟨middle ++ e.toWord, by simpa only [List.append_assoc] using h.raw.symm⟩
  have he : e.toWord <:+ V := ⟨d₂.toWord ++ middle, h.raw.symm⟩
  have hdshort := rank_fractional_infix_length_lt_of_powerFreeModulo
    m n hm hn hbound r hr hprev c d₂ hc 15 K (IsCanonicalTriangle.free h.triangle).2.1 d₂.toWord
      (List.infix_refl _) (hd₂.isInfix.trans hV.isInfix)
  have heshort := rank_fractional_infix_length_lt_of_powerFreeModulo
    m n hm hn hbound r hr hprev c e hc 15 K h.free_right e.toWord
      (List.infix_refl _) (he.isInfix.trans hV.isInfix)
  obtain ⟨x, y, Q, hraw, hmiddle, hx, hy, hxlong, hylong⟩ :=
    exists_offset_periodic_guard_between_short_caps c.toWord V d₂.toWord middle e.toWord
      K offset count leftReserve rightReserve hV hVlong hoffset h.raw hdshort heshort
  have hmiddlelen := congrArg List.length hmiddle
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hmiddlelen
  have houtput : B.toWord = (p.toWord ++ d₃.toWord ++ x) ++
      (List.replicate count c.toWord).flatten ++ (y ++ tail) := by
    simp only [h.word, hmiddle, List.append_assoc]
  have hstart : observer.1.length ≤ (p.toWord ++ d₃.toWord ++ x).length := by
    have hstart := h.contains_start
    simp only [List.length_append]
    omega
  have hend : (p.toWord ++ d₃.toWord ++ x).length +
      (List.replicate count c.toWord).flatten.length ≤
        observer.1.length + observer.2.1.length := by
    have hend := h.contains_end
    simp only [List.length_append, PowerRemainder.length_flatten_replicate]
    omega
  have hobserver := ((isMaximalRankOccurrence_iff n r B observer.1
    observer.2.1 observer.2.2).mp h.maximal).2.1
  obtain ⟨observerLeft, observerRight, hleft, hright, hbody⟩ :=
    exists_pieces_of_literal_interval_containment B.toWord (p.toWord ++ d₃.toWord ++ x)
      (List.replicate count c.toWord).flatten (y ++ tail)
      observer.1 observer.2.1 observer.2.2 houtput hobserver hstart hend
  have hleftlen := congrArg List.length hleft
  have hbodylen := congrArg List.length hbody
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hleftlen hbodylen
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators (m := m) n i))
  have htriangle : f (d₁ * d₂) = f d₃ := by
    apply QuotientGroup.eq_iff_div_mem.mpr
    simpa only [div_eq_mul_inv] using
      ((isCanonicalTriangle_iff n (r - 1) d₁ d₂ d₃).mp h.triangle).2.2.2
  have hL : FreeGroup.mk L = p * d₁ := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk h.left
  have hxgroup : c ^ offset = d₂ * FreeGroup.mk x := by
    simpa only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord] using
      congrArg FreeGroup.mk hx
  have hclass : f (FreeGroup.mk (p.toWord ++ d₃.toWord ++ x)) =
      f (FreeGroup.mk L * c ^ offset) := by
    calc
      _ = f p * f d₃ * f (FreeGroup.mk x) := by
        simp only [← FreeGroup.mul_mk, FreeGroup.mk_toWord, map_mul]
      _ = f p * f (d₁ * d₂) * f (FreeGroup.mk x) := by rw [htriangle]
      _ = _ := by rw [hL, hxgroup]; simp only [map_mul, mul_assoc]
  refine ⟨x, y, Q, observerLeft, observerRight, hraw, hmiddle, hx, hy, houtput,
    hbody, hleft, hright, ?_, ?_, hclass, ?_⟩
  · have hstart := h.contains_start
    omega
  · have hend := h.contains_end
    omega
  · change f (FreeGroup.mk ((p.toWord ++ d₃.toWord ++ x) ++
        (List.replicate count c.toWord).flatten)) = f (FreeGroup.mk L * c ^ (offset + count))
    rw [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord, map_mul, hclass]
    rw [← map_mul, mul_assoc, ← pow_add]

/-- The left neighbour reserves more than46 periods toward a later own turn. -/
theorem rank_complement_diagram_left_processed_guard (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r) (L V : List (Fin m × Bool))
    (K : ℕ) (hV : V <+: (List.replicate K c.toWord).flatten)
    (hVlong : 123 * c.toWord.length ≤ V.length)
    (B p d₁ d₂ d₃ e root : FreeGroup (Fin m)) (middle tail : List (Fin m × Bool))
    (observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (h : RankComplementDiagramHypotheses m n r L V B p d₁ d₂ d₃ e root
      middle tail observer c.toWord.length) :
    ∃ observerLeft observerRight : List (Fin m × Bool),
      observer.2.1 = observerLeft ++ (List.replicate 16 c.toWord).flatten ++ observerRight ∧
      31 * c.toWord.length < observerLeft.length ∧
      46 * c.toWord.length < observerRight.length ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators n i))
        (FreeGroup.mk (observer.1 ++ observerLeft)) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators n i))
        (FreeGroup.mk L * c ^ 46) ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators n i))
        (FreeGroup.mk ((observer.1 ++ observerLeft) ++
          (List.replicate 16 c.toWord).flatten)) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators n i))
        (FreeGroup.mk L * c ^ 62) := by
  have hbudget : (46 + 16 + 15 + 46) * c.toWord.length ≤ V.length :=
    (Nat.mul_le_mul_right c.toWord.length (by omega : 46 + 16 + 15 + 46 ≤ 123)).trans hVlong
  obtain ⟨x, y, Q, observerLeft, observerRight, _hraw, _hmiddle, _hx, _hy,
    _hword, hbody, hleft, _hright, hreserveLeft, hreserveRight, hstart, hend⟩ :=
    rank_complement_diagram_offset_guard m n hm hn hbound r hr hprev c hc L V
      K 46 16 31 46 hV hbudget (by omega) B p d₁ d₂ d₃ e root middle tail observer h
  refine ⟨observerLeft, observerRight, hbody, hreserveLeft, hreserveRight, ?_, ?_⟩
  · simpa only [hleft] using hstart
  · simpa only [hleft] using hend

/-- The right neighbour uses the later raw[62d,78d] core with more than47 periods before it. -/
theorem rank_complement_diagram_right_processed_guard (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r) (L V : List (Fin m × Bool))
    (K : ℕ) (hV : V <+: (List.replicate K c.toWord).flatten)
    (hVlong : 123 * c.toWord.length ≤ V.length)
    (B p d₁ d₂ d₃ e root : FreeGroup (Fin m)) (middle tail : List (Fin m × Bool))
    (observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (h : RankComplementDiagramHypotheses m n r L V B p d₁ d₂ d₃ e root
      middle tail observer c.toWord.length) :
    ∃ observerLeft observerRight : List (Fin m × Bool),
      observer.2.1 = observerLeft ++ (List.replicate 16 c.toWord).flatten ++ observerRight ∧
      47 * c.toWord.length < observerLeft.length ∧
      30 * c.toWord.length < observerRight.length ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators n i))
        (FreeGroup.mk (observer.1 ++ observerLeft)) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators n i))
        (FreeGroup.mk L * c ^ 62) ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators n i))
        (FreeGroup.mk ((observer.1 ++ observerLeft) ++
          (List.replicate 16 c.toWord).flatten)) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators n i))
        (FreeGroup.mk L * c ^ 78) := by
  have hbudget : (62 + 16 + 15 + 30) * c.toWord.length ≤ V.length :=
    (Nat.mul_le_mul_right c.toWord.length (by omega : 62 + 16 + 15 + 30 ≤ 123)).trans hVlong
  obtain ⟨x, y, Q, observerLeft, observerRight, _hraw, _hmiddle, _hx, _hy,
    _hword, hbody, hleft, _hright, hreserveLeft, hreserveRight, hstart, hend⟩ :=
    rank_complement_diagram_offset_guard m n hm hn hbound r hr hprev c hc L V
      K 62 16 47 30 hV hbudget (by omega) B p d₁ d₂ d₃ e root middle tail observer h
  refine ⟨observerLeft, observerRight, hbody, hreserveLeft, hreserveRight, ?_, ?_⟩
  · simpa only [hleft] using hstart
  · simpa only [hleft] using hend

end BurnsideX.Proof

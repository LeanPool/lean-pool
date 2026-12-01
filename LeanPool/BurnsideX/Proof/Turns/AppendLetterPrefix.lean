/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Interface
public import LeanPool.BurnsideX.ART.Word.ShortSuffixPower

/-! # The same long initial occurrence survives old normalization with a letter -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- An old product triangle can consume fewer than fifteen current periods;
its cancellation with a single letter consumes at most one further letter.
Thus the original left context and 140 whole periods survive from 156. -/
theorem rank_occurrence_prefix_after_letter (m n : ℕ)
    (hn : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : RankCoreHypotheses m n (s - 1) triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (s - 1))
    (L u R : List (Fin m × Bool)) (hwordA : A.toWord = L ++ u ++ R)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n s) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (t : ℕ) (hlong : (t + 16) * a.toWord.length ≤ u.length)
    (x : Fin m × Bool) (hx : FreeGroup.mk [x] ∈ canonicalWords n (s - 1)) :
    L ++ (List.replicate t a.toWord).flatten <+:
      (rankCanonicalForm n (s - 1) (A * FreeGroup.mk [x])).toWord := by
  have hroot := root_properties_of_pow_mem_relators n s (by omega) hs a ha
  have hane : a.toWord ≠ [] := fun h => hroot.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp h)
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr hane
  have hpreLong : (List.replicate (t + 16) a.toWord).flatten <+: u :=
    List.prefix_of_prefix_length_le
      (flatten_replicate_prefix a.toWord (le_max_right K (t + 16)))
      (hu.trans (flatten_replicate_prefix a.toWord (le_max_left K (t + 16))))
      (by simpa only [PowerRemainder.length_flatten_replicate] using hlong)
  obtain ⟨tail, htail⟩ := hpreLong
  have hsplit : (List.replicate (t + 16) a.toWord).flatten =
      (List.replicate t a.toWord).flatten ++ (List.replicate 16 a.toWord).flatten := by
    rw [List.replicate_add, List.flatten_append]
  rcases hselected : triangles (s - 1) A (FreeGroup.mk [x]) with ⟨p, q, X, d₁, d₂, d₃⟩
  have hreal : TriangleRealizes n (s - 1) A (FreeGroup.mk [x]) p q X d₁ d₂ d₃ := by
    simpa only [hselected] using (hcore.triangle A hA _ hx).1
  obtain ⟨htri, hin, hletter, _, hout⟩ :=
    (triangleRealizes_iff n (s - 1) A (FreeGroup.mk [x]) p q X d₁ d₂ d₃).mp hreal
  have hxword : (FreeGroup.mk [x]).toWord = [x] := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq FreeGroup.IsReduced.singleton]
  have hXlen : X.toWord.length ≤ 1 := by
    have hlen := congrArg List.length hletter
    simp only [hxword, List.length_append, FreeGroup.toWord_inv, FreeGroup.invRev_length,
      List.length_singleton] at hlen
    omega
  have hnot := relator_not_mem_earlier_of_definition n s (by omega) hs (a ^ n) ha
  have hfree : ¬(List.replicate 15 a.toWord).flatten <:+: d₁.toWord :=
    (isPowerFreeModulo_iff n (s - 1) 15 d₁).mp htri.free.1 a hroot.1 hnot
  have hno16 : ¬(List.replicate 16 a.toWord).flatten <:+: d₁.toWord ++ X.toWord :=
    not_replicate_infix_append_of_short_right a.toWord d₁.toWord X.toWord 15
      (by omega) hane hfree (by omega)
  have hsplitA :
      (L ++ (List.replicate t a.toWord).flatten) ++
        ((List.replicate 16 a.toWord).flatten ++ tail ++ R) =
          p.toWord ++ (d₁.toWord ++ X.toWord) := by
    calc
      _ = L ++ (((List.replicate t a.toWord).flatten ++
          (List.replicate 16 a.toWord).flatten) ++ tail) ++ R := by
        simp only [List.append_assoc]
      _ = L ++ u ++ R := by rw [← hsplit, htail]
      _ = A.toWord := hwordA.symm
      _ = _ := by simpa only [List.append_assoc] using hin
  have hprefix := isPrefix_of_suffix_avoids
    (L ++ (List.replicate t a.toWord).flatten)
    ((List.replicate 16 a.toWord).flatten ++ tail ++ R)
    p.toWord (d₁.toWord ++ X.toWord) hsplitA
    (fun hsub => hno16 ((List.prefix_append _ _).isInfix.trans
      (show (List.replicate 16 a.toWord).flatten ++ (tail ++ R) <:+:
          d₁.toWord ++ X.toWord from by simpa only [List.append_assoc] using hsub)))
  exact hprefix.trans ⟨d₃.toWord ++ q.toWord, by simpa only [List.append_assoc] using hout.symm⟩

end BurnsideX.Proof

/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.LocalMaximality

/-! # Transport wholly inside an unchanged outside context -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- An occurrence ending strictly inside an unchanged left context is
maximal before replacement exactly when it is maximal afterwards. Its literal
word and aligned root can be retained without changing its measure. -/
theorem maximalRankOccurrence_prefix_interior_iff (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (L u S T₁ T₂ : List (Fin m × Bool)) (hS : S ≠ [])
    (hwordA : A.toWord = L ++ u ++ S ++ T₁)
    (hwordB : B.toWord = L ++ u ++ S ++ T₂) :
    IsMaximalRankOccurrence n r A L u (S ++ T₁) ↔
      IsMaximalRankOccurrence n r B L u (S ++ T₂) := by
  have hheads : (S ++ T₁).head? = (S ++ T₂).head? := by
    cases S with
    | nil => exact False.elim (hS rfl)
    | cons c S => rfl
  constructor
  · intro h
    exact h.of_same_neighbors m n hm hn hbound r hprev A B L u (S ++ T₁) L (S ++ T₂)
      (by simpa only [List.append_assoc] using hwordB) rfl hheads
  · intro h
    exact h.of_same_neighbors m n hm hn hbound r hprev B A L u (S ++ T₂) L (S ++ T₁)
      (by simpa only [List.append_assoc] using hwordA) rfl hheads.symm

/-- An occurrence beginning strictly inside an unchanged right context has
the analogous maximality correspondence. -/
theorem maximalRankOccurrence_suffix_interior_iff (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (L₁ L₂ S u R : List (Fin m × Bool)) (hS : S ≠ [])
    (hwordA : A.toWord = L₁ ++ S ++ u ++ R)
    (hwordB : B.toWord = L₂ ++ S ++ u ++ R) :
    IsMaximalRankOccurrence n r A (L₁ ++ S) u R ↔
      IsMaximalRankOccurrence n r B (L₂ ++ S) u R := by
  have hlast : (L₁ ++ S).getLast? = (L₂ ++ S).getLast? := by
    cases h : S.getLast? with
    | none => exact False.elim (hS (List.getLast?_eq_none_iff.mp h))
    | some c => simp only [List.getLast?_append, h, Option.some_or]
  constructor
  · intro h
    exact h.of_same_neighbors m n hm hn hbound r hprev A B (L₁ ++ S) u R (L₂ ++ S) R
      hwordB hlast rfl
  · intro h
    exact h.of_same_neighbors m n hm hn hbound r hprev B A (L₂ ++ S) u R (L₁ ++ S) R
      hwordA hlast.symm rfl

/-- A maximal occurrence ending before the common-prefix boundary has a
corresponding maximal occurrence with exactly the same start context and word
in the other ambient word. The leftover common context is constructed. -/
theorem exists_maximalRankOccurrence_in_common_prefix (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (P T₁ T₂ L u R : List (Fin m × Bool))
    (hwordA : A.toWord = P ++ T₁) (hwordB : B.toWord = P ++ T₂)
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (hinside : L.length + u.length < P.length) :
    ∃ S : List (Fin m × Bool), S ≠ [] ∧ P = L ++ u ++ S ∧
      R = S ++ T₁ ∧ IsMaximalRankOccurrence n r B L u (S ++ T₂) := by
  have hw := ((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1
  have hp : L ++ u <+: A.toWord := ⟨R, hw.symm⟩
  have hP : P <+: A.toWord := ⟨T₁, hwordA.symm⟩
  obtain ⟨S, hS⟩ := List.prefix_of_prefix_length_le hp hP (by
    simp only [List.length_append]
    omega)
  have hSne : S ≠ [] := by
    intro hzero
    have hlen := congrArg List.length hS
    simp only [hzero, List.length_append, List.length_nil, Nat.add_zero] at hlen
    omega
  have hR : R = S ++ T₁ := by
    apply List.append_cancel_left (as := L ++ u)
    simpa only [← hS, List.append_assoc] using hw.symm.trans hwordA
  have hwordA' : A.toWord = L ++ u ++ S ++ T₁ := by rw [hwordA, ← hS]
  have hwordB' : B.toWord = L ++ u ++ S ++ T₂ := by rw [hwordB, ← hS]
  refine ⟨S, hSne, hS.symm, hR, ?_⟩
  apply (maximalRankOccurrence_prefix_interior_iff m n hm hn hbound r hprev
    A B L u S T₁ T₂ hSne hwordA' hwordB').mp
  simpa only [hR] using hmax

/-- The corresponding existence theorem for occurrences beginning strictly
inside the common right context. The same occurrence word and right context
are retained. -/
theorem exists_maximalRankOccurrence_in_common_suffix (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (T₁ T₂ Q L u R : List (Fin m × Bool))
    (hwordA : A.toWord = T₁ ++ Q) (hwordB : B.toWord = T₂ ++ Q)
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (hinside : u.length + R.length < Q.length) :
    ∃ S : List (Fin m × Bool), S ≠ [] ∧ Q = S ++ u ++ R ∧
      L = T₁ ++ S ∧ IsMaximalRankOccurrence n r B (T₂ ++ S) u R := by
  have hw := ((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1
  have hs : u ++ R <:+ A.toWord := ⟨L, by simpa only [List.append_assoc] using hw.symm⟩
  have hQ : Q <:+ A.toWord := ⟨T₁, hwordA.symm⟩
  obtain ⟨S, hS⟩ := List.suffix_of_suffix_length_le hs hQ (by
    simp only [List.length_append]
    omega)
  have hSne : S ≠ [] := by
    intro hzero
    have hlen := congrArg List.length hS
    simp only [hzero, List.length_append, List.length_nil, Nat.zero_add] at hlen
    omega
  have hL : L = T₁ ++ S := by
    apply List.append_cancel_right (bs := u ++ R)
    simpa only [← hS, List.append_assoc] using hw.symm.trans hwordA
  have hwordA' : A.toWord = T₁ ++ S ++ u ++ R := by
    simpa only [← hS, List.append_assoc] using hwordA
  have hwordB' : B.toWord = T₂ ++ S ++ u ++ R := by
    simpa only [← hS, List.append_assoc] using hwordB
  refine ⟨S, hSne, by simpa only [List.append_assoc] using hS.symm, hL, ?_⟩
  apply (maximalRankOccurrence_suffix_interior_iff m n hm hn hbound r hprev
    A B T₁ T₂ S u R hSne hwordA' hwordB').mp
  simpa only [hL] using hmax

end BurnsideX.Proof

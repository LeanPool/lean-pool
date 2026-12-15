/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PrefixClasses
public import LeanPool.BurnsideX.Proof.Turns.LocalMaximality
public import LeanPool.BurnsideX.Proof.Turns.UniqueMaximal

/-! # Normalized modifications across an actual preserved periodic guard -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Prefix-class injectivity also holds inside an ACTUAL literal factor
of a canonical word; the factor itself need not be canonical. This fixes
the position of a repeated guard inside a shared output middle. -/
theorem RankCoreHypotheses.eq_of_prefixes_of_factor_of_coset_eq {m n r : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : RankCoreHypotheses m n r triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n r)
    (common P Q : List (Fin m × Bool)) (hcommon : common <:+: A.toWord)
    (hP : P <+: common) (hQ : Q <+: common)
    (hclass : QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) (FreeGroup.mk P) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) (FreeGroup.mk Q)) : P =
          Q := by
  obtain ⟨L, R, hword⟩ := hcommon
  have hprefix (X : List (Fin m × Bool)) (hX : X <+: common) : L ++ X <+: A.toWord := by
    obtain ⟨tail, htail⟩ := hX
    refine ⟨tail ++ R, ?_⟩
    rw [← hword, ← htail]
    simp only [List.append_assoc]
  have heq := hprev.eq_of_prefixes_of_coset_eq A hA (L ++ P) (L ++ Q)
    (hprefix P hP) (hprefix Q hQ) (by simp only [← FreeGroup.mul_mk, map_mul, hclass])
  exact List.append_cancel_left heq

/-- The actual starting cut determines a maximal rank occurrence.
No common chosen core or aligned-period convention is needed. -/
theorem IsMaximalRankOccurrence.eq_of_same_start {m n s : ℕ}
    (A : FreeGroup (Fin m)) (L u R M v S : List (Fin m × Bool))
    (hu : IsMaximalRankOccurrence n s A L u R)
    (hv : IsMaximalRankOccurrence n s A M v S) (hstart : L.length = M.length) :
    L = M ∧ u = v ∧ R = S := by
  by_cases hlen : v.length ≤ u.length
  · exact hu.eq_of_interval_containment A L u R M v S hv (by omega) (by omega)
  · have heq := hv.eq_of_interval_containment A M v S L u R hu (by omega) (by omega)
    exact ⟨heq.1.symm, heq.2.1.symm, heq.2.2.symm⟩

/-- The actual ending cut likewise determines a maximal rank occurrence. -/
theorem IsMaximalRankOccurrence.eq_of_same_end {m n s : ℕ}
    (A : FreeGroup (Fin m)) (L u R M v S : List (Fin m × Bool))
    (hu : IsMaximalRankOccurrence n s A L u R)
    (hv : IsMaximalRankOccurrence n s A M v S) (hend : R.length = S.length) :
    L = M ∧ u = v ∧ R = S := by
  have hwordu := ((isMaximalRankOccurrence_iff n s A L u R).mp hu).2.1
  have hwordv := ((isMaximalRankOccurrence_iff n s A M v S).mp hv).2.1
  have hlength := congrArg List.length (hwordu.symm.trans hwordv)
  simp only [List.length_append] at hlength
  by_cases hstart : L.length ≤ M.length
  · exact hu.eq_of_interval_containment A L u R M v S hv hstart (by omega)
  · have heq := hv.eq_of_interval_containment A M v S L u R hu (by omega) (by omega)
    exact ⟨heq.1.symm, heq.2.1.symm, heq.2.2.symm⟩

/-- A literally preserved right tail identifies the actual normalized
prefix class by cancellation in the old quotient. -/
theorem normalized_prefix_class_of_preserved_suffix {m n r : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : RankCoreHypotheses m n r triangles)
    (B : FreeGroup (Fin m)) (inputPrefix outputPrefix suffix : List (Fin m × Bool))
    (hnormal : B = rankCanonicalForm n r (FreeGroup.mk (inputPrefix ++ suffix)))
    (hword : B.toWord = outputPrefix ++ suffix) :
    QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) (FreeGroup.mk outputPrefix) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) (FreeGroup.mk
          inputPrefix) := by
  have hcoset := rankCanonicalForm_preserves_coset hprev (FreeGroup.mk (inputPrefix ++ suffix))
  rw [← hnormal] at hcoset
  have hgroup : B = FreeGroup.mk outputPrefix * FreeGroup.mk suffix := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hword
  rw [hgroup, ← FreeGroup.mul_mk, map_mul, map_mul] at hcoset
  exact mul_right_cancel hcoset

/-- A normalized modification whose displayed current guard and full left
context survive can be transplanted to any canonical left context carrying
the same guard. IH11 constructs the actual canonical splice; cancellation
in the old quotient identifies its unchanged output suffix. -/
theorem rankCanonicalForm_suffix_of_preserved_marker_left_context
    {m n r : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : RankCoreHypotheses m n r triangles)
    (b : FreeGroup (Fin m)) (hb : IsPrimitive b)
    (hnot : b ^ n ∉ (⋃ i ≤ r, relators n i))
    (A B V : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n r)
    (L T L' T' : List (Fin m × Bool))
    (hAword : A.toWord = L ++ (List.replicate 15 b.toWord).flatten ++ T)
    (hBword : B.toWord = L' ++ (List.replicate 15 b.toWord).flatten ++ T')
    (hB : B = rankCanonicalForm n r (FreeGroup.mk L' * b ^ 15 * V)) :
    (rankCanonicalForm n r (FreeGroup.mk L * b ^ 15 * V)).toWord =
      L ++ (List.replicate 15 b.toWord).flatten ++ T' := by
  have hBcan : B ∈ canonicalWords n r := by rw [hB]; exact rankCanonicalForm_mem hprev _
  have hsource : FreeGroup.mk (L ++ (List.replicate 15 b.toWord).flatten ++ T) ∈
      canonicalWords n r ∧ FreeGroup.IsReduced (L ++ (List.replicate 15 b.toWord).flatten ++
          T) := by
    rw [← hAword, FreeGroup.mk_toWord]
    exact ⟨hA, FreeGroup.isReduced_toWord⟩
  have houtput : FreeGroup.mk (L' ++ (List.replicate 15 b.toWord).flatten ++ T') ∈
      canonicalWords n r ∧ FreeGroup.IsReduced (L' ++ (List.replicate 15 b.toWord).flatten ++
          T') := by
    rw [← hBword, FreeGroup.mk_toWord]
    exact ⟨hBcan, FreeGroup.isReduced_toWord⟩
  obtain ⟨hsplice, hred⟩ := canonicalWords_marker_splice hprev b hb hnot L T L' T' hsource houtput
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators (m := m) n i))
  have hBgroup : B = FreeGroup.mk L' * b ^ 15 * FreeGroup.mk T' := by
    simpa only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord] using
      congrArg FreeGroup.mk hBword
  have hcoset : f B = f (FreeGroup.mk L' * b ^ 15 * V) := by
    rw [hB]
    exact rankCanonicalForm_preserves_coset hprev _
  rw [hBgroup, map_mul, map_mul, map_mul, map_mul] at hcoset
  have htail : f (FreeGroup.mk T') = f V := mul_left_cancel hcoset
  have hnormal : rankCanonicalForm n r (FreeGroup.mk L * b ^ 15 * V) =
      rankCanonicalForm n r (FreeGroup.mk (L ++ (List.replicate 15 b.toWord).flatten ++ T')) := by
    apply (hprev.classify _ _).mpr
    change f (FreeGroup.mk L * b ^ 15 * V) =
      f (FreeGroup.mk (L ++ (List.replicate 15 b.toWord).flatten ++ T'))
    simp only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord, map_mul]
    rw [htail]
  rw [hnormal, hprev.fixed _ hsplice, FreeGroup.toWord_mk, hred.reduce_eq]

/-- The corresponding splice at a preserved right guard. The output
prefix is retained literally by the same quotient cancellation argument. -/
theorem rankCanonicalForm_prefix_of_preserved_marker_right_context
    {m n r : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : RankCoreHypotheses m n r triangles)
    (b : FreeGroup (Fin m)) (hb : IsPrimitive b)
    (hnot : b ^ n ∉ (⋃ i ≤ r, relators n i))
    (A B V : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n r)
    (T R T' R' : List (Fin m × Bool))
    (hAword : A.toWord = T ++ (List.replicate 15 b.toWord).flatten ++ R)
    (hBword : B.toWord = T' ++ (List.replicate 15 b.toWord).flatten ++ R')
    (hB : B = rankCanonicalForm n r (V * b ^ 15 * FreeGroup.mk R')) :
    (rankCanonicalForm n r (V * b ^ 15 * FreeGroup.mk R)).toWord =
      T' ++ (List.replicate 15 b.toWord).flatten ++ R := by
  have hBcan : B ∈ canonicalWords n r := by rw [hB]; exact rankCanonicalForm_mem hprev _
  have hsource : FreeGroup.mk (T ++ (List.replicate 15 b.toWord).flatten ++ R) ∈
      canonicalWords n r ∧ FreeGroup.IsReduced (T ++ (List.replicate 15 b.toWord).flatten ++
          R) := by
    rw [← hAword, FreeGroup.mk_toWord]
    exact ⟨hA, FreeGroup.isReduced_toWord⟩
  have houtput : FreeGroup.mk (T' ++ (List.replicate 15 b.toWord).flatten ++ R') ∈
      canonicalWords n r ∧ FreeGroup.IsReduced (T' ++ (List.replicate 15 b.toWord).flatten ++
          R') := by
    rw [← hBword, FreeGroup.mk_toWord]
    exact ⟨hBcan, FreeGroup.isReduced_toWord⟩
  obtain ⟨hsplice, hred⟩ := canonicalWords_marker_splice hprev b hb hnot T' R' T R houtput hsource
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators (m := m) n i))
  have hBgroup : B = FreeGroup.mk T' * b ^ 15 * FreeGroup.mk R' := by
    simpa only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord] using
      congrArg FreeGroup.mk hBword
  have hcoset : f B = f (V * b ^ 15 * FreeGroup.mk R') := by
    rw [hB]
    exact rankCanonicalForm_preserves_coset hprev _
  rw [hBgroup, map_mul, map_mul, map_mul, map_mul] at hcoset
  have hhead : f (FreeGroup.mk T') = f V := mul_right_cancel (mul_right_cancel hcoset)
  have hnormal : rankCanonicalForm n r (V * b ^ 15 * FreeGroup.mk R) =
      rankCanonicalForm n r (FreeGroup.mk (T' ++ (List.replicate 15 b.toWord).flatten ++ R)) := by
    apply (hprev.classify _ _).mpr
    change f (V * b ^ 15 * FreeGroup.mk R) =
      f (FreeGroup.mk (T' ++ (List.replicate 15 b.toWord).flatten ++ R))
    simp only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord, map_mul]
    rw [hhead]
  rw [hnormal, hprev.fixed _ hsplice, FreeGroup.toWord_mk, hred.reduce_eq]

/-- A normalized modification between two actual preserved guards has
the same literal central output after BOTH external contexts are changed
to those of another canonical source. The two splices are constructed
successively, so neither common output nor row equality is assumed. -/
theorem rankCanonicalForm_middle_of_two_preserved_markers
    {m n r : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : RankCoreHypotheses m n r triangles)
    (b c : FreeGroup (Fin m)) (hb : IsPrimitive b) (hc : IsPrimitive c)
    (hbnot : b ^ n ∉ (⋃ i ≤ r, relators n i))
    (hcnot : c ^ n ∉ (⋃ i ≤ r, relators n i))
    (A B V : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n r)
    (L T R L' T' R' : List (Fin m × Bool))
    (hAword : A.toWord = L ++ (List.replicate 15 b.toWord).flatten ++ T ++
      (List.replicate 15 c.toWord).flatten ++ R)
    (hBword : B.toWord = L' ++ (List.replicate 15 b.toWord).flatten ++ T' ++
      (List.replicate 15 c.toWord).flatten ++ R')
    (hB : B = rankCanonicalForm n r
      (FreeGroup.mk L' * b ^ 15 * V * c ^ 15 * FreeGroup.mk R')) :
    (rankCanonicalForm n r
      (FreeGroup.mk L * b ^ 15 * V * c ^ 15 * FreeGroup.mk R)).toWord =
      L ++ (List.replicate 15 b.toWord).flatten ++ T' ++
        (List.replicate 15 c.toWord).flatten ++ R := by
  have hleft := rankCanonicalForm_suffix_of_preserved_marker_left_context hprev b hb hbnot
    A B (V * c ^ 15 * FreeGroup.mk R') hA L
    (T ++ (List.replicate 15 c.toWord).flatten ++ R) L'
    (T' ++ (List.replicate 15 c.toWord).flatten ++ R')
    (by simpa only [List.append_assoc] using hAword)
    (by simpa only [List.append_assoc] using hBword)
    (by simpa only [mul_assoc] using hB)
  let C := rankCanonicalForm n r (FreeGroup.mk L * b ^ 15 * V * c ^ 15 * FreeGroup.mk R')
  have hCword : C.toWord = (L ++ (List.replicate 15 b.toWord).flatten ++ T') ++
      (List.replicate 15 c.toWord).flatten ++ R' := by
    simpa only [C, mul_assoc, List.append_assoc] using hleft
  have hright := rankCanonicalForm_prefix_of_preserved_marker_right_context hprev c hc hcnot
    A C (FreeGroup.mk L * b ^ 15 * V) hA
    (L ++ (List.replicate 15 b.toWord).flatten ++ T) R
    (L ++ (List.replicate 15 b.toWord).flatten ++ T') R'
    (by simpa only [List.append_assoc] using hAword) hCword rfl
  exact hright

/-- Current guards make equality of the ACTUAL central old-quotient
classes literal. The external contexts may differ. The canonical splice
is constructed before fixed-word classification is used. -/
theorem literal_middle_eq_of_two_canonical_guards_and_class_eq
    {m n r : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : RankCoreHypotheses m n r triangles)
    (b c : FreeGroup (Fin m)) (hb : IsPrimitive b) (hc : IsPrimitive c)
    (hbnot : b ^ n ∉ (⋃ i ≤ r, relators n i))
    (hcnot : c ^ n ∉ (⋃ i ≤ r, relators n i))
    (A B : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n r) (hB : B ∈ canonicalWords n r)
    (L T R L' T' R' : List (Fin m × Bool))
    (hAword : A.toWord = L ++ (List.replicate 15 b.toWord).flatten ++ T ++
      (List.replicate 15 c.toWord).flatten ++ R)
    (hBword : B.toWord = L' ++ (List.replicate 15 b.toWord).flatten ++ T' ++
      (List.replicate 15 c.toWord).flatten ++ R')
    (hclass : QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) (FreeGroup.mk T) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) (FreeGroup.mk T')) :
    T = T' := by
  have hnormalB : B = rankCanonicalForm n r
      (FreeGroup.mk L' * b ^ 15 * FreeGroup.mk T * c ^ 15 * FreeGroup.mk R') := by
    have hBgroup : B = FreeGroup.mk L' * b ^ 15 * FreeGroup.mk T' * c ^ 15 * FreeGroup.mk R' := by
      simpa only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord] using
        congrArg FreeGroup.mk hBword
    have heq := (hprev.classify B
      (FreeGroup.mk L' * b ^ 15 * FreeGroup.mk T * c ^ 15 * FreeGroup.mk R')).mpr (by
        rw [hBgroup]
        simp only [map_mul, hclass])
    simpa only [hprev.fixed B hB] using heq
  have hout := rankCanonicalForm_middle_of_two_preserved_markers hprev b c hb hc hbnot hcnot
    A B (FreeGroup.mk T) hA L T R L' T' R' hAword hBword hnormalB
  have hAgroup : FreeGroup.mk L * b ^ 15 * FreeGroup.mk T * c ^ 15 * FreeGroup.mk R = A := by
    simpa only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord] using
      congrArg FreeGroup.mk hAword.symm
  rw [hAgroup, hprev.fixed A hA, hAword] at hout
  have hout' : (L ++ (List.replicate 15 b.toWord).flatten) ++
      (T ++ ((List.replicate 15 c.toWord).flatten ++ R)) =
      (L ++ (List.replicate 15 b.toWord).flatten) ++
      (T' ++ ((List.replicate 15 c.toWord).flatten ++ R)) := by
    simpa only [List.append_assoc] using hout
  have hcancel := List.append_cancel_left (as := L ++ (List.replicate 15 b.toWord).flatten) hout'
  exact List.append_cancel_right (bs := (List.replicate 15 c.toWord).flatten ++ R) hcancel

/-- Transfer the SAME maximal body inside a common literal middle. Both
actual relative cuts and the adjacent letters stay inside that middle.
This can be applied after a guarded canonical splice, before identifying
the supplied maximal observer by its common long trace. -/
theorem IsMaximalRankOccurrence.in_common_middle (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (L u R left right left' right' common : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n s A L u R)
    (hA : A.toWord = left ++ common ++ right)
    (hB : B.toWord = left' ++ common ++ right')
    (hleft : left.length < L.length)
    (hright : L.length + u.length < left.length + common.length) :
    ∃ P Q : List (Fin m × Bool), common = P ++ u ++ Q ∧ P ≠ [] ∧ Q ≠ [] ∧
      L = left ++ P ∧ R = Q ++ right ∧
      IsMaximalRankOccurrence n s B (left' ++ P) u (Q ++ right') := by
  have hword := ((isMaximalRankOccurrence_iff n s A L u R).mp hmax).2.1
  obtain ⟨P, Q, hL, hR, hcommon⟩ := exists_pieces_of_literal_interval_containment
    A.toWord L u R left common right hword hA hleft.le hright.le
  have hLlen := congrArg List.length hL
  have hcommonlen := congrArg List.length hcommon
  simp only [List.length_append] at hLlen hcommonlen
  have hP : P ≠ [] := by intro hz; simp only [hz, List.length_nil] at hLlen; omega
  have hQ : Q ≠ [] := by intro hz; simp only [hz, List.length_nil] at hcommonlen; omega
  refine ⟨P, Q, hcommon, hP, hQ, hL, hR, ?_⟩
  apply hmax.of_same_neighbors m n hm hn hbound s hprev A B L u R (left' ++ P) (Q ++ right')
  · simpa only [hcommon, List.append_assoc] using hB
  · simp only [hL, List.getLast?_append_of_ne_nil left hP,
      List.getLast?_append_of_ne_nil left' hP]
  · simp only [hR, List.head?_append_of_ne_nil Q hQ]

end BurnsideX.Proof

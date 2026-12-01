/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Interface
public import LeanPool.BurnsideX.ART.Word.Inverse
public import LeanPool.BurnsideX.ART.Word.Boundaries
public import LeanPool.BurnsideX.ART.FiniteStages

/-!
# Rank: Core

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section RankConsequences

variable {m n r : ℕ}
variable {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
  FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}

/-- The next stage's disjointness law alone separates its relators from all
earlier ranks. No global realization theorem is needed. -/
theorem RankCoreHypotheses.rel_not_mem_earlier
    (h : RankCoreHypotheses m n (r + 1) triangles) (x : FreeGroup (Fin m))
    (hx : x ∈ relators n (r + 1)) : x ∉ (⋃ i ≤ r, relators n i) := by
  intro hearly
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hearly
  obtain ⟨hir, hxi⟩ := Set.mem_iUnion.mp hi
  exact Set.disjoint_left.mp (h.rel_disjoint i (Nat.lt_succ_of_le hir)) hxi hx

/-- Local version of next-rank freeness, usable before IH 13 is proved. -/
theorem IsPowerFreeModulo.not_next_rank_power_of_core
    (h : RankCoreHypotheses m n (r + 1) triangles) {exponent : ℕ}
    {x : FreeGroup (Fin m)} (hx : IsPowerFreeModulo n r exponent x)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a) (hrel : a ^ n ∈ relators n (r + 1)) :
    ¬(List.replicate exponent a.toWord).flatten <:+: x.toWord :=
  (isPowerFreeModulo_iff n r exponent x).mp hx a ha (h.rel_not_mem_earlier _ hrel)

/-- Every rank representative is a canonical word at that rank. -/
theorem rankCanonicalForm_mem (h : RankCoreHypotheses m n r triangles)
    (x : FreeGroup (Fin m)) : rankCanonicalForm n r x ∈ canonicalWords n r := by
  rw [h.image]
  exact Set.mem_range_self x

/-- Inverse compatibility preserves the set of canonical representatives. -/
theorem canonicalWords_inv (h : RankCoreHypotheses m n r triangles)
    (x : FreeGroup (Fin m)) (hx : x ∈ canonicalWords n r) :
    x⁻¹ ∈ canonicalWords n r := by
  rw [h.image]
  exact ⟨x⁻¹, by rw [h.inv x, h.fixed x hx]⟩

/-- The inverse-period rule needs only inverse stability at earlier ranks,
so it is available in a finite induction stage. -/
theorem inv_pow_not_mem_rankRelators_upto
    (h : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles) (a : FreeGroup (Fin m))
    (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i)) :
    a⁻¹ ^ n ∉ (⋃ i ≤ r, relators n i) := by
  intro hinv
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hinv
  obtain ⟨hir, hai⟩ := Set.mem_iUnion.mp hi
  have hrel := (h i hir).rel_inv (a⁻¹ ^ n) hai
  rw [inv_pow, inv_inv] at hrel
  exact hnot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hir, hrel⟩⟩)

/-- Bounded-stage inverse freeness; the hypotheses contain no IH 13. -/
theorem IsPowerFreeModulo.inv_upto
    (h : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles)
    {exponent : ℕ} {x : FreeGroup (Fin m)} (hx : IsPowerFreeModulo n r exponent x) :
    IsPowerFreeModulo n r exponent x⁻¹ := by
  apply (isPowerFreeModulo_iff n r exponent x⁻¹).mpr
  intro a ha hnot hsub
  have hsubinv : (List.replicate exponent a⁻¹.toWord).flatten <:+: x.toWord := by
    simpa only [invRev_flatten_replicate, FreeGroup.toWord_inv,
      FreeGroup.invRev_invRev] using invRev_isInfix hsub
  exact (isPowerFreeModulo_iff n r exponent x).mp hx a⁻¹ ha.inv
    (inv_pow_not_mem_rankRelators_upto h a hnot) hsubinv

/-- The source's cyclic-core squaring estimate, using only finite-stage core
laws and the current-rank freeness of the selected triangle sides. -/
theorem cyclicCore_square_power_free
    (hcore : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n r)
    (c : FreeGroup (Fin m)) (hc : IsPrimitive c)
    (hnot : c ^ n ∉ (⋃ i ≤ r, relators n i))
    (hfree : ¬(List.replicate 15 c.toWord).flatten <:+:
      FreeGroup.reduceCyclically A.toWord) :
    ¬(List.replicate 45 c.toWord).flatten <:+:
      FreeGroup.reduceCyclically (rankCanonicalForm n r (A * A)).toWord := by
  have hreal := ((hcore r le_rfl).triangle A hA A hA).1
  generalize htuple : triangles r A A = t at hreal
  obtain ⟨p, q, X, d₁, d₂, d₃⟩ := t
  obtain ⟨htri, _, _, _, hcan⟩ :=
    (triangleRealizes_iff n r A A p q X d₁ d₂ d₃).mp hreal
  obtain ⟨hleft, hright⟩ := hreal.square_body_decompositions
  have h₁ := (isPowerFreeModulo_iff n r 15 d₁⁻¹).mp
    (htri.free.1.inv_upto hcore) c hc hnot
  have h₂ := (isPowerFreeModulo_iff n r 15 d₂⁻¹).mp
    (htri.free.2.1.inv_upto hcore) c hc hnot
  have h₃ := (isPowerFreeModulo_iff n r 15 d₃).mp htri.free.2.2 c hc hnot
  rw [FreeGroup.toWord_inv] at h₁ h₂
  rw [hcan]
  exact cyclic_smoothing_power_free c.toWord
    (FreeGroup.reduceCyclically.conjugator A.toWord)
    (FreeGroup.reduceCyclically A.toWord) p.toWord q.toWord
    d₁.toWord d₂.toWord d₃.toWord 15 hleft hright hfree h₁ h₂ h₃

/-- Idempotence follows from the range description and the fixed-word law. -/
theorem canonicalWords_marker_splice (h : RankCoreHypotheses m n r triangles)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i))
    (L₁ R₁ L₂ R₂ : List (Fin m × Bool))
    (h₁ : FreeGroup.mk (L₁ ++ (List.replicate 15 a.toWord).flatten ++ R₁) ∈
      canonicalWords n r ∧
      FreeGroup.IsReduced (L₁ ++ (List.replicate 15 a.toWord).flatten ++ R₁))
    (h₂ : FreeGroup.mk (L₂ ++ (List.replicate 15 a.toWord).flatten ++ R₂) ∈
      canonicalWords n r ∧
      FreeGroup.IsReduced (L₂ ++ (List.replicate 15 a.toWord).flatten ++ R₂)) :
    FreeGroup.mk (L₁ ++ (List.replicate 15 a.toWord).flatten ++ R₂) ∈ canonicalWords n r ∧
      FreeGroup.IsReduced (L₁ ++ (List.replicate 15 a.toWord).flatten ++ R₂) := by
  have hword {T : List (Fin m × Bool)} (hT : FreeGroup.IsReduced T) :
      (FreeGroup.mk T).toWord = T := by rw [FreeGroup.toWord_mk, hT.reduce_eq]
  have hL₁ := hword h₁.2.left_of_append.left_of_append
  have hR₁ := hword h₁.2.right_of_append
  have hL₂ := hword h₂.2.left_of_append.left_of_append
  have hR₂ := hword h₂.2.right_of_append
  have hgroup (L R : List (Fin m × Bool)) :
      FreeGroup.mk (L ++ (List.replicate 15 a.toWord).flatten ++ R) =
        FreeGroup.mk L * a ^ 15 * FreeGroup.mk R := by
    simp only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord]
  have hred₁ : FreeGroup.IsReduced
      ((FreeGroup.mk L₁).toWord ++ (List.replicate 15 a.toWord).flatten ++
        (FreeGroup.mk R₁).toWord) := by rw [hL₁, hR₁]; exact h₁.2
  have hred₂ : FreeGroup.IsReduced
      ((FreeGroup.mk L₂).toWord ++ (List.replicate 15 a.toWord).flatten ++
        (FreeGroup.mk R₂).toWord) := by rw [hL₂, hR₂]; exact h₂.2
  obtain ⟨hmem, hred⟩ := h.extend a ha hnot (FreeGroup.mk L₁) (FreeGroup.mk R₁)
    (FreeGroup.mk L₂) (FreeGroup.mk R₂) hred₁ hred₂
    (by rw [← hgroup]; exact h₁.1) (by rw [← hgroup]; exact h₂.1) 15 le_rfl
  rw [hL₁, hR₂] at hred
  exact ⟨by rw [hgroup]; exact hmem, hred⟩

/-- A canonical word and its doubled smoothing pattern determine every later
periodic word, by IH 11 alone. The marker inside M is retained during splicing. -/
theorem canonicalWords_periodic_pumping (h : RankCoreHypotheses m n r triangles)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i))
    (P M D R : List (Fin m × Bool))
    (hmarker : (List.replicate 15 a.toWord).flatten <:+: M)
    (hbase : FreeGroup.mk (P ++ M ++ R) ∈ canonicalWords n r ∧
      FreeGroup.IsReduced (P ++ M ++ R))
    (hdouble : FreeGroup.mk (P ++ M ++ D ++ M ++ R) ∈ canonicalWords n r ∧
      FreeGroup.IsReduced (P ++ M ++ D ++ M ++ R)) :
    ∀ N : ℕ, FreeGroup.mk (P ++ M ++ (List.replicate N (D ++ M)).flatten ++ R) ∈
      canonicalWords n r ∧
      FreeGroup.IsReduced (P ++ M ++ (List.replicate N (D ++ M)).flatten ++ R) := by
  obtain ⟨U, V, hM⟩ := hmarker
  exact mem_of_marker_splice_pumping
    {L : List (Fin m × Bool) | FreeGroup.mk L ∈ canonicalWords n r ∧ FreeGroup.IsReduced L}
    (List.replicate 15 a.toWord).flatten P M D R U V hM.symm
    (canonicalWords_marker_splice h a ha hnot) hbase hdouble

/-- Idempotence follows from the range description and the fixed-word law. -/
theorem rankCanonicalForm_idem (h : RankCoreHypotheses m n r triangles)
    (x : FreeGroup (Fin m)) :
    rankCanonicalForm n r (rankCanonicalForm n r x) = rankCanonicalForm n r x :=
  h.fixed _ (rankCanonicalForm_mem h x)

/-- Rank representatives preserve the coset in the existing quotient group. -/
theorem rankCanonicalForm_preserves_coset (h : RankCoreHypotheses m n r triangles)
    (x : FreeGroup (Fin m)) :
    QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i))
        (rankCanonicalForm n r x) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) x :=
  (h.classify _ _).mp (rankCanonicalForm_idem h x)

/-- The source's power formula when the cyclic core contains a protected
45-fold next period. The square determines one smoothing middle; IH 11 pumps
that same middle, and quotient classification identifies all positive powers. -/
theorem TriangleRealizes.canonical_powers_of_marked_core
    (h : RankCoreHypotheses m n r triangles)
    {A p q X d₁ d₂ d₃ : FreeGroup (Fin m)}
    (hA : A ∈ canonicalWords n r) (hreal : TriangleRealizes n r A A p q X d₁ d₂ d₃)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i))
    (hmarker : (List.replicate 45 a.toWord).flatten <:+: FreeGroup.reduceCyclically A.toWord) :
    ∃ M : List (Fin m × Bool),
      FreeGroup.reduceCyclically A.toWord = d₂.toWord ++ M ++ d₁.toWord ∧
      (List.replicate 15 a.toWord).flatten <:+: M ∧
      ∀ N : ℕ, (rankCanonicalForm n r (A ^ (N + 1))).toWord =
        FreeGroup.reduceCyclically.conjugator A.toWord ++ d₂.toWord ++ M ++
          (List.replicate N (d₃.toWord ++ M)).flatten ++ d₁.toWord ++
            FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator A.toWord) := by
  obtain ⟨htri, _, _, _, hcan⟩ := (triangleRealizes_iff n r A A p q X d₁ d₂ d₃).mp hreal
  obtain ⟨hleft, hright⟩ := hreal.square_body_decompositions
  have hD₁ := (isPowerFreeModulo_iff n r 15 d₁).mp htri.free.1 a ha hnot
  have hD₂ := (isPowerFreeModulo_iff n r 15 d₂).mp htri.free.2.1 a ha hnot
  let P := FreeGroup.reduceCyclically.conjugator A.toWord
  obtain ⟨M, hW, hp, hq, hM⟩ := protected_smoothing_middle a.toWord P
    (FreeGroup.reduceCyclically A.toWord) (FreeGroup.invRev P)
    p.toWord q.toWord d₁.toWord d₂.toWord hleft hright hD₁ hD₂ hmarker
  have hrawA : A.toWord = (P ++ d₂.toWord) ++ M ++ (d₁.toWord ++ FreeGroup.invRev P) := by
    have hdecomp := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically A.toWord
    rw [hW] at hdecomp
    simpa only [List.append_assoc] using hdecomp.symm
  have hraw₂ : (rankCanonicalForm n r (A * A)).toWord =
      (P ++ d₂.toWord) ++ M ++ d₃.toWord ++ M ++ (d₁.toWord ++ FreeGroup.invRev P) := by
    rw [hcan, hp, hq]
    simp only [List.append_assoc]
  have hbase : FreeGroup.mk ((P ++ d₂.toWord) ++ M ++ (d₁.toWord ++ FreeGroup.invRev P)) ∈
      canonicalWords n r ∧
      FreeGroup.IsReduced ((P ++ d₂.toWord) ++ M ++ (d₁.toWord ++ FreeGroup.invRev P)) := by
    rw [← hrawA, FreeGroup.mk_toWord]
    exact ⟨hA, FreeGroup.isReduced_toWord⟩
  have hdouble : FreeGroup.mk ((P ++ d₂.toWord) ++ M ++ d₃.toWord ++ M ++
      (d₁.toWord ++ FreeGroup.invRev P)) ∈ canonicalWords n r ∧
      FreeGroup.IsReduced ((P ++ d₂.toWord) ++ M ++ d₃.toWord ++ M ++
        (d₁.toWord ++ FreeGroup.invRev P)) := by
    rw [← hraw₂, FreeGroup.mk_toWord]
    exact ⟨rankCanonicalForm_mem h _, FreeGroup.isReduced_toWord⟩
  have hpump := canonicalWords_periodic_pumping h a ha hnot (P ++ d₂.toWord) M
    d₃.toWord (d₁.toWord ++ FreeGroup.invRev P) hM hbase hdouble
  let L : FreeGroup (Fin m) := FreeGroup.mk (P ++ d₂.toWord ++ M)
  let b : FreeGroup (Fin m) := FreeGroup.mk (d₃.toWord ++ M)
  let R : FreeGroup (Fin m) := FreeGroup.mk (d₁.toWord ++ FreeGroup.invRev P)
  have hgroup (N : ℕ) : FreeGroup.mk ((P ++ d₂.toWord) ++ M ++
      (List.replicate N (d₃.toWord ++ M)).flatten ++ (d₁.toWord ++ FreeGroup.invRev P)) =
      L * b ^ N * R := by
    simp only [L, b, R, FreeGroup.pow_mk, FreeGroup.mul_mk, List.append_assoc]
  have hAgroup : A = L * R := by
    have heq := congrArg FreeGroup.mk hrawA
    simpa only [L, R, ← FreeGroup.mul_mk, FreeGroup.mk_toWord, mul_assoc] using heq
  have h₂group : rankCanonicalForm n r (A * A) = L * b * R := by
    have heq := congrArg FreeGroup.mk hraw₂
    simpa only [L, b, R, ← FreeGroup.mul_mk, FreeGroup.mk_toWord, mul_assoc] using heq
  let φ := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators (m := m) n i))
  have hAq : φ A = φ L * φ R := by rw [← map_mul, ← hAgroup]
  have h₂q : (φ A) ^ 2 = φ L * φ b * φ R := by
    calc
      _ = φ (A * A) := by rw [map_mul, pow_two]
      _ = φ (rankCanonicalForm n r (A * A)) := (rankCanonicalForm_preserves_coset h _).symm
      _ = _ := by rw [h₂group, map_mul, map_mul]
  have hquot := pow_succ_of_square_smoothing (φ A) (φ L) (φ b) (φ R) hAq h₂q
  refine ⟨M, hW, hM, ?_⟩
  intro N
  have heq : rankCanonicalForm n r (A ^ (N + 1)) =
      FreeGroup.mk ((P ++ d₂.toWord) ++ M ++ (List.replicate N (d₃.toWord ++ M)).flatten ++
        (d₁.toWord ++ FreeGroup.invRev P)) := by
    calc
      _ = rankCanonicalForm n r (FreeGroup.mk ((P ++ d₂.toWord) ++ M ++
          (List.replicate N (d₃.toWord ++ M)).flatten ++ (d₁.toWord ++ FreeGroup.invRev P))) := by
        apply (h.classify _ _).mpr
        change φ (A ^ (N + 1)) = _
        rw [hgroup, map_mul, map_mul, map_pow, map_pow]
        exact hquot N
      _ = _ := h.fixed _ (hpump N).1
  have hword := congrArg FreeGroup.toWord heq
  rw [FreeGroup.toWord_mk, (hpump N).2.reduce_eq] at hword
  simpa only [List.append_assoc] using hword

/-- Finite-stage composition uses only the core laws at the two indicated ranks. -/
theorem rankCanonicalForm_comp_of_core {i j : ℕ}
    (hi : RankCoreHypotheses m n i triangles) (hj : RankCoreHypotheses m n j triangles)
    (hij : i ≤ j) (x : FreeGroup (Fin m)) :
    rankCanonicalForm n j (rankCanonicalForm n i x) = rankCanonicalForm n j x := by
  apply (hj.classify _ _).mpr
  exact QuotientGroup.eq_iff_div_mem.mpr (rankNormalClosure_mono hij
    (QuotientGroup.eq_iff_div_mem.mp (rankCanonicalForm_preserves_coset hi x)))

/-- Replacing the left factor by its rank representative does not change the
rank representative of the product. -/
theorem rankCanonicalForm_mul_left (h : RankCoreHypotheses m n r triangles)
    (x y : FreeGroup (Fin m)) :
    rankCanonicalForm n r (rankCanonicalForm n r x * y) = rankCanonicalForm n r (x * y) := by
  apply (h.classify _ _).mpr
  rw [map_mul, map_mul, rankCanonicalForm_preserves_coset h x]

/-- The corresponding right-factor replacement law. -/
theorem rankCanonicalForm_mul_right (h : RankCoreHypotheses m n r triangles)
    (x y : FreeGroup (Fin m)) :
    rankCanonicalForm n r (x * rankCanonicalForm n r y) = rankCanonicalForm n r (x * y) := by
  apply (h.classify _ _).mpr
  rw [map_mul, map_mul, rankCanonicalForm_preserves_coset h y]

/-- The canonical sets decrease at arbitrary ranks, not only consecutive ranks. -/
theorem canonicalWords_antitone (h : ∀ i, RankCoreHypotheses m n i triangles) :
    ∀ i j, i ≤ j → canonicalWords (m := m) n j ⊆ canonicalWords n i := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ j hij ih =>
    have hnext : canonicalWords (m := m) n (j + 1) ⊆ canonicalWords n j := by
      simpa only [Nat.add_sub_cancel] using (h (j + 1)).nested (Nat.zero_lt_succ j)
    exact hnext.trans ih

/-- Bounded-stage nesting of canonical sets. The induction uses only core
laws at indices through the stated bound, so it is available in construction. -/
theorem canonicalWords_antitone_upto
    (h : ∀ j, j ≤ r → RankCoreHypotheses m n j triangles) :
    ∀ i j, i ≤ j → j ≤ r → canonicalWords (m := m) n j ⊆ canonicalWords n i := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => intro _; exact Set.Subset.rfl
  | succ j hij ih =>
    intro hjr
    have hnext : canonicalWords (m := m) n (j + 1) ⊆ canonicalWords n j := by
      simpa only [Nat.add_sub_cancel] using (h (j + 1) hjr).nested (Nat.zero_lt_succ j)
    exact hnext.trans (ih (by omega))

/-- Canonicalizing a prefix ending in thirty periods preserves everything
through its first fifteen periods. This derives the boundary control from the
existing IH 12 statement with the corrected triangle predicate, without adding
an existence hypothesis or a new field to the rank interface. -/
theorem periodic_prefix_retained (h : RankCoreHypotheses m n r triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n r)
    (P a : FreeGroup (Fin m)) (hp : P.toWord <+: A.toWord) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i)) (L : List (Fin m × Bool))
    (hP : P.toWord = L ++ (List.replicate 30 a.toWord).flatten) :
    L ++ (List.replicate 15 a.toWord).flatten <+:
      (rankCanonicalForm n r P).toWord := by
  obtain ⟨p, d₁, d₃, htri, hleft, hcan⟩ := h.prefix_triangle A hA P hp
  have hno : ¬(List.replicate 15 a.toWord).flatten <:+: d₁.toWord :=
    (isPowerFreeModulo_iff n r 15 d₁).mp htri.free.1 a ha hnot
  have hsplit : (L ++ (List.replicate 15 a.toWord).flatten) ++
      (List.replicate 15 a.toWord).flatten = p.toWord ++ d₁.toWord := by
    calc
      _ = L ++ (List.replicate (15 + 15) a.toWord).flatten := by
        rw [List.append_assoc, ← List.flatten_append, ← List.replicate_add]
      _ = P.toWord := hP.symm
      _ = _ := hleft
  exact (isPrefix_of_suffix_avoids _ _ _ _ hsplit hno).trans ⟨d₃.toWord, hcan.symm⟩

/-- In a product of canonical words, a protected periodic block after the
maximum possible left cancellation prevents the smoothing triangle from reaching
the trailing suffix. This is the product version of the context barrier. -/
theorem periodic_suffix_retained_in_product (h : RankCoreHypotheses m n r triangles)
    (A B : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n r) (hB : B ∈ canonicalWords n r)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i)) (U T : List (Fin m × Bool))
    (hBword : B.toWord = U ++ (List.replicate 15 a.toWord).flatten ++ T)
    (hshort : A.toWord.length ≤ U.length) :
    T <:+ (rankCanonicalForm n r (A * B)).toWord := by
  have hreal := (h.triangle A hA B hB).1
  generalize htuple : triangles r A B = t at hreal
  obtain ⟨p, q, X, d₁, d₂, d₃⟩ := t
  obtain ⟨htri, hleft, hright, _, hcan⟩ :=
    (triangleRealizes_iff n r A B p q X d₁ d₂ d₃).mp hreal
  have hXlen := congrArg List.length hleft
  simp only [List.length_append] at hXlen
  have hP : X⁻¹.toWord.length ≤ U.length := by
    rw [FreeGroup.toWord_inv, FreeGroup.invRev_length]
    omega
  have hno : ¬(List.replicate 15 a.toWord).flatten <:+: d₂.toWord :=
    (isPowerFreeModulo_iff n r 15 d₂).mp htri.free.2.1 a ha hnot
  have htail : T <:+ q.toWord := isSuffix_of_middle_avoids U
    (List.replicate 15 a.toWord).flatten T X⁻¹.toWord d₂.toWord q.toWord
      (hBword.symm.trans hright) hP hno
  exact htail.trans ⟨p.toWord ++ d₃.toWord, hcan.symm⟩

/-- A later canonicalization absorbs an earlier one, by monotonicity of the
rank kernels and preservation of the earlier coset. -/
theorem rankCanonicalForm_comp_of_le (h : ∀ i, RankCoreHypotheses m n i triangles)
    {i j : ℕ} (hij : i ≤ j) (x : FreeGroup (Fin m)) :
    rankCanonicalForm n j (rankCanonicalForm n i x) = rankCanonicalForm n j x := by
  apply ((h j).classify _ _).mpr
  have hmem : rankCanonicalForm n i x / x ∈
      Subgroup.normalClosure (⋃ k ≤ i, relators n k) :=
    QuotientGroup.eq_iff_div_mem.mp (rankCanonicalForm_preserves_coset (h i) x)
  exact QuotientGroup.eq_iff_div_mem.mpr (rankNormalClosure_mono hij hmem)

/-- A later canonical product can be computed after canonicalizing both inputs
at an earlier rank. -/
theorem rankCanonicalForm_mul_comp_of_le (h : ∀ i, RankCoreHypotheses m n i triangles)
    {i j : ℕ} (hij : i ≤ j) (x y : FreeGroup (Fin m)) :
    rankCanonicalForm n j (rankCanonicalForm n i x * rankCanonicalForm n i y) =
      rankCanonicalForm n j (x * y) := by
  calc
    rankCanonicalForm n j (rankCanonicalForm n i x * rankCanonicalForm n i y) =
        rankCanonicalForm n j
          (rankCanonicalForm n j (rankCanonicalForm n i x) *
            rankCanonicalForm n j (rankCanonicalForm n i y)) := by
      rw [rankCanonicalForm_mul_left (h j), rankCanonicalForm_mul_right (h j)]
    _ = rankCanonicalForm n j (rankCanonicalForm n j x * rankCanonicalForm n j y) := by
      rw [rankCanonicalForm_comp_of_le h hij, rankCanonicalForm_comp_of_le h hij]
    _ = rankCanonicalForm n j (x * y) := by
      rw [rankCanonicalForm_mul_left (h j), rankCanonicalForm_mul_right (h j)]

/-- Once a rank sequence is constant, its value belongs to every canonical set. -/
theorem rankCanonicalForm_persistent_of_stable
    (h : ∀ i, RankCoreHypotheses m n i triangles) (x : FreeGroup (Fin m)) (s : ℕ)
    (hs : ∀ i, s ≤ i → rankCanonicalForm n i x = rankCanonicalForm n s x) :
    ∀ i, rankCanonicalForm n s x ∈ canonicalWords n i := by
  intro i
  by_cases hi : i ≤ s
  · exact canonicalWords_antitone h i s hi (rankCanonicalForm_mem (h s) x)
  · have hsi : s ≤ i := (lt_of_not_ge hi).le
    rw [← hs i hsi]
    exact rankCanonicalForm_mem (h i) x

/-- Cube-free words lie in every canonical set, by IH 4 and the exponent bound. -/
theorem IsCubeFree.mem_canonicalWords
    (h : ∀ i, RankCoreHypotheses m n i triangles) (hbound : 491 ≤ n)
    {x : FreeGroup (Fin m)} (hx : IsCubeFree x.toWord) :
    ∀ i, x ∈ canonicalWords n i := by
  have h483 : 483 ≤ n := (Nat.le_add_right 483 8).trans hbound
  have hthreshold : (3 : ℚ) ≤ (rankImmediateThreshold n : ℚ) := by
    have hNat : 3 ≤ rankImmediateThreshold n :=
      le_rankImmediateThreshold_of_twice_add_le
        (show 3 * 2 + 153 ≤ n from (Nat.le_add_right 159 324).trans h483)
    simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).mpr hNat
  intro i
  induction i with
  | zero =>
    rw [canonicalWords_zero]
    exact Set.mem_univ x
  | succ i ih =>
    apply (h (i + 1)).immediate (Nat.zero_lt_succ i) x
    · simpa using ih
    · exact IsCubeFree.not_hasLargeRankPower n (i + 1) _ hthreshold hx

/-- Corrected `can_stabilization_aux`: coherence between the selected consecutive
triangles suffices for stabilization of the product of two persistent words. -/
theorem rankCanonicalForm_mul_stabilizes_of_persistent
    (h : ∀ i, RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (hA : ∀ i, A ∈ canonicalWords n i)
    (hB : ∀ i, B ∈ canonicalWords n i) :
    ∃ r, ∀ i, r ≤ i → rankCanonicalForm n i (A * B) = rankCanonicalForm n r (A * B) := by
  let t := fun i => triangles i A B
  let p := fun i => (t i).1
  let q := fun i => (t i).2.1
  let X := fun i => (t i).2.2.1
  let d₁ := fun i => (t i).2.2.2.1
  let d₂ := fun i => (t i).2.2.2.2.1
  let d₃ := fun i => (t i).2.2.2.2.2
  have hreal (i : ℕ) :
      TriangleRealizes n i A B (p i) (q i) (X i) (d₁ i) (d₂ i) (d₃ i) := by
    exact ((h i).triangle A (hA i) B (hB i)).1
  have hstep (i : ℕ) : X (i + 1) = X i ∧
      (p (i + 1)).toWord <+: (p i).toWord ∧
      (q (i + 1)).toWord <:+ (q i).toWord ∧
      (d₁ (i + 1) = d₁ i → d₂ (i + 1) = d₂ i → d₃ (i + 1) = d₃ i) := by
    have hc := ((h (i + 1)).triangle A (hA (i + 1)) B (hB (i + 1))).2
      (Nat.zero_lt_succ i)
    simpa only [Nat.add_sub_cancel] using hc
  apply exists_eventually_eq_of_prefix_suffix_succ
    (fun i => (p i).toWord) (fun i => (q i).toWord)
    (fun i => rankCanonicalForm n i (A * B))
    (fun i => (hstep i).2.1) (fun i => (hstep i).2.2.1)
  intro i hp hq
  have hp' : p (i + 1) = p i := FreeGroup.toWord_injective hp
  have hq' : q (i + 1) = q i := FreeGroup.toWord_injective hq
  have hd₁ : d₁ (i + 1) = d₁ i := by
    have heq : p i * d₁ (i + 1) * X i = p i * d₁ i * X i := by
      calc
        p i * d₁ (i + 1) * X i = A := by
          simpa only [hp', (hstep i).1] using (hreal (i + 1)).left.symm
        _ = p i * d₁ i * X i := (hreal i).left
    exact mul_left_cancel (mul_right_cancel heq)
  have hd₂ : d₂ (i + 1) = d₂ i := by
    have heq : (X i)⁻¹ * d₂ (i + 1) * q i = (X i)⁻¹ * d₂ i * q i := by
      calc
        (X i)⁻¹ * d₂ (i + 1) * q i = B := by
          simpa only [hq', (hstep i).1] using (hreal (i + 1)).right.symm
        _ = (X i)⁻¹ * d₂ i * q i := (hreal i).right
    exact mul_left_cancel (mul_right_cancel heq)
  have hd₃ := (hstep i).2.2.2 hd₁ hd₂
  calc
    rankCanonicalForm n (i + 1) (A * B) = p (i + 1) * d₃ (i + 1) * q (i + 1) :=
      (hreal (i + 1)).product
    _ = p i * d₃ i * q i := by rw [hp', hq', hd₃]
    _ = rankCanonicalForm n i (A * B) := (hreal i).product.symm

/-- Stabilization is closed under multiplication. Earlier canonicalizations of
the inputs are persistent, and later canonicalizations absorb those replacements. -/
theorem rankCanonicalForm_mul_stabilizes
    (h : ∀ i, RankCoreHypotheses m n i triangles) (x y : FreeGroup (Fin m))
    (hx : ∃ s, ∀ i, s ≤ i → rankCanonicalForm n i x = rankCanonicalForm n s x)
    (hy : ∃ s, ∀ i, s ≤ i → rankCanonicalForm n i y = rankCanonicalForm n s y) :
    ∃ s, ∀ i, s ≤ i → rankCanonicalForm n i (x * y) = rankCanonicalForm n s (x * y) := by
  obtain ⟨rx, hx⟩ := hx
  obtain ⟨ry, hy⟩ := hy
  let R := max rx ry
  have hxR : ∀ i, R ≤ i → rankCanonicalForm n i x = rankCanonicalForm n R x := by
    intro i hi
    exact (hx i ((le_max_left _ _).trans hi)).trans (hx R (le_max_left _ _)).symm
  have hyR : ∀ i, R ≤ i → rankCanonicalForm n i y = rankCanonicalForm n R y := by
    intro i hi
    exact (hy i ((le_max_right _ _).trans hi)).trans (hy R (le_max_right _ _)).symm
  obtain ⟨t, ht⟩ := rankCanonicalForm_mul_stabilizes_of_persistent h
    (rankCanonicalForm n R x) (rankCanonicalForm n R y)
    (rankCanonicalForm_persistent_of_stable h x R hxR)
    (rankCanonicalForm_persistent_of_stable h y R hyR)
  refine ⟨max R t, ?_⟩
  intro i hi
  calc
    rankCanonicalForm n i (x * y) =
        rankCanonicalForm n i (rankCanonicalForm n R x * rankCanonicalForm n R y) :=
      (rankCanonicalForm_mul_comp_of_le h ((le_max_left _ _).trans hi) x y).symm
    _ = rankCanonicalForm n t (rankCanonicalForm n R x * rankCanonicalForm n R y) :=
      ht i ((le_max_right _ _).trans hi)
    _ = rankCanonicalForm n (max R t) (rankCanonicalForm n R x * rankCanonicalForm n R y) :=
      (ht (max R t) (le_max_right _ _)).symm
    _ = rankCanonicalForm n (max R t) (x * y) :=
      rankCanonicalForm_mul_comp_of_le h (le_max_left _ _) x y

end RankConsequences

end BurnsideX.Proof

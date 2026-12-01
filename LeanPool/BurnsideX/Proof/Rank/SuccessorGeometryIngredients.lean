/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryPeriodicLocality
public import LeanPool.BurnsideX.Proof.Rank.GeometryProductPreparation
public import LeanPool.BurnsideX.Proof.Rank.GeometryPrefixPreparation

/-! # The immediate shared ingredients of successor-rank geometry

The three ingredients are assembled together over the next named frontier:
mixed-power/context locality, actual product seams and their protected folds,
and one-sided terminal preparation. Their repaired requirements remain explicit.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- IH 11: derive current periodic gluing from the same
normalization and selected preceding construction as its sibling ingredients.
Periodic certification locality and its eligibility changes remain in this proof. -/
theorem rank_periodic_gluing_succ (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hnormal : RankNormalizationHypotheses m n (r + 1)) :
    RankPeriodicGluingHypotheses m n (r + 1) := by
  have hset := rank_canonical_set_succ m n hm hn hbound r hr triangles hprev
  refine ⟨?_⟩
  intro a ha hnot L₁ R₁ L₂ R₂ hred₁ hred₂ hcan₁ hcan₂ N hN
  have hnotOld : a ^ n ∉ (⋃ i ≤ r, relators n i) := by
    intro hearly
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hearly
    obtain ⟨hir, hrel⟩ := Set.mem_iUnion.mp hi
    exact hnot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨by omega, hrel⟩⟩)
  have hcan₁Old : L₁ * a ^ 15 * R₁ ∈ canonicalWords n r := by
    simpa only [show r + 1 - 1 = r by omega] using hset.nested hcan₁
  have hcan₂Old : L₂ * a ^ 15 * R₂ ∈ canonicalWords n r := by
    simpa only [show r + 1 - 1 = r by omega] using hset.nested hcan₂
  obtain ⟨hmixed, hred⟩ := (hprev r le_rfl).extend a ha hnotOld
    L₁ R₁ L₂ R₂ hred₁ hred₂ hcan₁Old hcan₂Old N hN
  have hscan := rank_mixed_period_bound_succ m n hm hn hbound r hr triangles hprev
    hset a ha hnot L₁ R₁ L₂ R₂ hred₁ hred₂ hcan₁ hcan₂ N hN hmixed hred
  have hfixed := rank_periodic_fixed_point_succ m n hm hn hbound r hr triangles hprev
    hnormal a ha hnot L₁ R₁ L₂ R₂ hred₁ hred₂ hcan₁ hcan₂ N hN hmixed hred hscan
  refine ⟨?_, hred⟩
  rw [hnormal.image]
  exact ⟨L₁ * a ^ N * R₂, hfixed⟩

/-- The repaired product-triangle construction: construct
an actual corrected triangle coherent with the SAME incoming selected witness.
This includes preliminary and inverse-product geometry, protected folding at
equality/crossing, its canonical ambient inclusions, and the final coherence
implication. At rank two the incoming side shape comes from `hprev`.
It is not a law for every standalone admissible triangle. -/
theorem exists_rank_product_triangle_succ (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hnormal : RankNormalizationHypotheses m n (r + 1))
    (hgluing : RankPeriodicGluingHypotheses m n (r + 1))
    (A B : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r + 1))
    (hB : B ∈ canonicalWords n (r + 1)) :
    ∃ t : FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m),
      let (p, q, X, d₁, d₂, d₃) := t
      TriangleRealizes n (r + 1) A B p q X d₁ d₂ d₃ ∧
        (let (p₀, q₀, X₀, e₁, e₂, e₃) := triangles r A B;
          X = X₀ ∧ p.toWord <+: p₀.toWord ∧ q.toWord <:+ q₀.toWord ∧
            (d₁ = e₁ → d₂ = e₂ → d₃ = e₃)) := by
  have hprepare := fun A hA B hB => exists_rank_product_seam_succ m n hm hn hbound r hr
    triangles hprev hnormal hgluing A B hA hB
  rcases hselected : triangles r A B with ⟨p₀, q₀, X, e₁, e₂, e₃⟩
  have hprep := hprepare A hA B hB
  rw [hselected] at hprep
  obtain ⟨p, q, M₁, M₂, M₃, hseam, hp, hq, haligned⟩ := hprep
  obtain ⟨P, Q, d₁, d₂, d₃, hleft, hright, hred, hout,
    hfree₁, hfree₂, hsub₃, hP, hQ, hstill⟩ :=
      exists_rank_product_protected_folds_succ m n hm hn hbound r hr triangles hprev
        hnormal hgluing hprepare A B p₀ q₀ X e₁ e₂ e₃ p q M₁ M₂ M₃
        hA hB hselected hseam hp hq haligned
  have hfree₃ := hseam.output_free.of_infix hsub₃
  have hrelation := rank_product_seam_mem_normalClosure hnormal
    A B P Q X d₁ d₂ d₃ hleft hright hout
  have htri := (isCanonicalTriangle_iff n (r + 1) d₁ d₂ d₃).mpr
    ⟨hfree₁, hfree₂, hfree₃, hrelation⟩
  have hAOld : A ∈ canonicalWords n r := by
    simpa only [show r + 1 - 1 = r by omega] using hnormal.nested (by omega) hA
  have hBOld : B ∈ canonicalWords n r := by
    simpa only [show r + 1 - 1 = r by omega] using hnormal.nested (by omega) hB
  have hold := (hprev r le_rfl).triangle A hAOld B hBOld
  rw [hselected] at hold
  have hold := hold.1
  refine ⟨(P, Q, X, d₁, d₂, d₃),
    (triangleRealizes_iff n (r + 1) A B P Q X d₁ d₂ d₃).mpr
      ⟨htri, hleft, hright, hred, hout⟩, ?_⟩
  refine ⟨rfl, hP, hQ, ?_⟩
  intro he₁ he₂
  have hnewA : A = P * d₁ * X := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hleft
  have hnewB : B = X⁻¹ * d₂ * Q := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hright
  have hPeq : P = p₀ := by
    rw [he₁] at hnewA
    exact mul_right_cancel (mul_right_cancel (hnewA.symm.trans hold.left))
  have hQeq : Q = q₀ := by
    rw [he₂] at hnewB
    exact mul_left_cancel (hnewB.symm.trans hold.right)
  have hsame := congrArg FreeGroup.toWord (hstill hPeq hQeq)
  rw [hout, hPeq, hQeq] at hsame
  have hOldout := ((triangleRealizes_iff n r A B p₀ q₀ X e₁ e₂ e₃).mp hold).2.2.2.2
  rw [hOldout] at hsame
  apply FreeGroup.toWord_injective
  exact List.append_cancel_left (List.append_cancel_right hsame)

/-- IH 12: produce prefix witnesses with the SAME
provisionally stronger current-rank triangle predicate. Only normalization,
gluing and selected product geometry are available at the new rank; a current
Core containing this prefix law is not assumed. -/
theorem rank_prefix_triangle_succ (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hnormal : RankNormalizationHypotheses m n (r + 1))
    (hproducts : RankProductGeometryHypotheses m n (r + 1) triangles) :
    ∀ A ∈ canonicalWords (m := m) n (r + 1), ∀ a : FreeGroup (Fin m),
      a.toWord <+: A.toWord → ∃ p d₁ d₃ : FreeGroup (Fin m),
        IsCanonicalTriangle n (r + 1) d₁ 1 d₃ ∧ a.toWord = p.toWord ++ d₁.toWord ∧
        (rankCanonicalForm n (r + 1) a).toWord = p.toWord ++ d₃.toWord := by
  intro A hA a ha
  have hAOld : A ∈ canonicalWords n r := by
    simpa only [show r + 1 - 1 = r by omega] using hnormal.nested (by omega) hA
  obtain ⟨p₀, e₁, e₃, hboundary⟩ :=
    exists_rank_prefix_boundary m n r hn triangles (hprev r le_rfl) A a hAOld ha
  obtain ⟨p, M₁, M₃, hleft, hout, hp, hfree⟩ :=
    exists_rank_prefix_terminal_seam_succ m n hm hn hbound r hr triangles hprev hnormal
      hproducts A a p₀ e₁ e₃ hA ha hboundary
  obtain ⟨W, d₁, d₃, hfold₁, hfold₃, hfree₁⟩ :=
    exists_rank_prefix_protected_fold_succ m n hm hn hbound r hr triangles hprev hnormal
      hproducts A a p₀ e₁ e₃ p M₁ M₃ hA ha hboundary hleft hout hp hfree
  have hrelation := rank_prefix_seam_mem_normalClosure hnormal a p M₁ M₃ hleft hout
  have htri := isCanonicalTriangle_of_left_fold n (r + 1) M₁ 1 M₃ W d₁ d₃
    hfold₁ hfold₃ hfree₁ (isPowerFreeModulo_one n (r + 1) 15 (by omega)) hfree hrelation
  have hraw : a.toWord = (p.toWord ++ W.toWord) ++ d₁.toWord := by
    rw [hleft, hfold₁, List.append_assoc]
  have hpWred : FreeGroup.IsReduced (p.toWord ++ W.toWord) := by
    have hared : FreeGroup.IsReduced a.toWord := FreeGroup.isReduced_toWord
    rw [hraw] at hared
    exact hared.left_of_append
  have hpWword : (p * W).toWord = p.toWord ++ W.toWord := by
    rw [FreeGroup.toWord_mul, hpWred.reduce_eq]
  refine ⟨p * W, d₁, d₃, htri, ?_, ?_⟩
  · rw [hpWword]
    exact hraw
  · rw [hpWword, hout, hfold₃, List.append_assoc]

end BurnsideX.Proof

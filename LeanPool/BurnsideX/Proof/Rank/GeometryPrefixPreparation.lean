/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryPrefixIngredients
public import LeanPool.BurnsideX.Proof.Rank.GeometryFoldIngredients

/-! # One-sided terminal preparation and folding

IH 12 is assembled from an output-free terminal seam and an actual common
prefix fold. Neither ingredient assumes a complete new prefix triangle.
The inherited rank-one prefix witness is chosen to be trivial, rather than
assigning a shape to every existential old-rank prefix witness.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Choose the proved trivial prefix witness at old rank one; at higher
old ranks, choose the existing IH 12 witness. This is proof-level choice,
and does not implement the paper's deferred canonical operation. -/
theorem exists_rank_prefix_boundary (m n r : ℕ) (hn : Odd n)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : RankConstructionHypotheses m n r triangles)
    (A a : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n r)
    (ha : a.toWord <+: A.toWord) :
    ∃ p₀ e₁ e₃ : FreeGroup (Fin m), RankPrefixBoundaryHypotheses m n r a p₀ e₁ e₃ := by
  by_cases hrank : r = 1
  · subst r
    have hacan := canonicalWords_one_subword n hn A a hA ha.isInfix
    have hfree := isPowerFreeModulo_one (m := m) n 1 15 (by omega)
    refine ⟨a, 1, 1, ⟨?_, ?_, ?_, fun _ => ⟨rfl, rfl⟩⟩⟩
    · apply (isCanonicalTriangle_iff n 1 1 1 1).mpr
      refine ⟨hfree, hfree, hfree, ?_⟩
      simpa only [one_mul, inv_one] using
        (Subgroup.one_mem (Subgroup.normalClosure (⋃ i ≤ 1, relators (m := m) n i)))
    · simp only [FreeGroup.toWord_one, List.append_nil]
    · rw [rankOne_fixed n hn a hacan, FreeGroup.toWord_one, List.append_nil]
  · obtain ⟨p₀, e₁, e₃, htri, hleft, hout⟩ := hprev.prefix_triangle A hA a ha
    exact ⟨p₀, e₁, e₃, ⟨htri, hleft, hout, fun h => (hrank h).elim⟩⟩

/-- Higher, one-sided winner locality at a literal prefix endpoint. It
produces a terminal seam with a free normalized side only. The raw side is
deliberately not claimed free; proving that after a compatible fold is the
separate inverse-product ingredient below. -/
theorem exists_rank_prefix_terminal_seam_succ (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hnormal : RankNormalizationHypotheses m n (r + 1))
    (hproducts : RankProductGeometryHypotheses m n (r + 1) triangles)
    (A a p₀ e₁ e₃ : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r + 1))
    (ha : a.toWord <+: A.toWord)
    (hboundary : RankPrefixBoundaryHypotheses m n r a p₀ e₁ e₃) :
    ∃ p M₁ M₃ : FreeGroup (Fin m),
      a.toWord = p.toWord ++ M₁.toWord ∧
      (rankCanonicalForm n (r + 1) a).toWord = p.toWord ++ M₃.toWord ∧
      p.toWord <+: p₀.toWord ∧ IsPowerFreeModulo n (r + 1) 15 M₃ := by
  have hset := rank_canonical_set_succ m n hm hn hbound r hr triangles hprev
  have hlaws := rank_winner_output_laws_succ m n hm hn hbound r hr triangles hprev
  have hsmall := rank_old_prefix_normal_form_bound m n hm hn hbound r hr triangles hprev
    hset A a p₀ e₁ e₃ hA ha hboundary
  have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hmargin : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 154)
      (rankCanonicalForm n r a) := fun hlarge =>
    hsmall (hlarge.mono_threshold (by linarith only [hnQ]))
  have hmu : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123)
      (rankCanonicalForm n r a) := fun hlarge =>
    hmargin (hlarge.mono_threshold (by linarith))
  have hcan : rankCanonicalForm n r a ∈ canonicalWords n r :=
    rankCanonicalForm_mem (hprev r le_rfl).toRankCoreHypotheses a
  obtain ⟨W, hwinner⟩ := hlaws.exists_output _
    (by simpa only [Nat.add_sub_cancel] using hcan) hmu
  have hCanW := rankCanonicalForm_eq_winner_output_of_margin_succ m n hm hn hbound r hr
    triangles hprev hlaws hnormal _ W hcan hmargin hwinner
  have hcoset : QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
        (rankCanonicalForm n r a) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) a :=
    QuotientGroup.eq_iff_div_mem.mpr (rankNormalClosure_mono (Nat.le_succ r)
      (QuotientGroup.eq_iff_div_mem.mp
        (rankCanonicalForm_preserves_coset (hprev r le_rfl).toRankCoreHypotheses a)))
  have hnext : rankCanonicalForm n (r + 1) a = W :=
    ((hnormal.classify _ _).mpr hcoset.symm).trans hCanW
  obtain ⟨p, M₁, M₃, hleft, hout, hp, hfree⟩ :=
    exists_rank_prefix_winner_terminal_seam m n hm hn hbound r hr triangles hprev
      hnormal hproducts hset A a p₀ e₁ e₃ W hA ha hboundary hwinner
  exact ⟨p, M₁, M₃, hleft, by rw [hnext]; exact hout, hp, hfree⟩

/-- Higher, the one-sided inverse-product fold. It returns an ACTUAL common
prefix of the raw and normalized seams and a free raw residual. The image
residual is just a suffix of the already free normalized seam, so its
freeness is derived outside this ingredient. The old witness supplies the
protected boundary; at rank two its first side is proved to be the identity.
Canonical ambient inclusion is explicit through `A`, `ha` and the seam
decomposition. This is not a triangle or a normal-closure existence theorem. -/
theorem exists_rank_prefix_protected_fold_succ (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hnormal : RankNormalizationHypotheses m n (r + 1))
    (hproducts : RankProductGeometryHypotheses m n (r + 1) triangles)
    (A a p₀ e₁ e₃ p M₁ M₃ : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r + 1)) (ha : a.toWord <+: A.toWord)
    (hboundary : RankPrefixBoundaryHypotheses m n r a p₀ e₁ e₃)
    (hleft : a.toWord = p.toWord ++ M₁.toWord)
    (hout : (rankCanonicalForm n (r + 1) a).toWord = p.toWord ++ M₃.toWord)
    (hp : p.toWord <+: p₀.toWord) (hfree : IsPowerFreeModulo n (r + 1) 15 M₃) :
    ∃ W d₁ d₃ : FreeGroup (Fin m),
      M₁.toWord = W.toWord ++ d₁.toWord ∧
      M₃.toWord = W.toWord ++ d₃.toWord ∧
      IsPowerFreeModulo n (r + 1) 15 d₁ := by
  let C := rankCanonicalForm n (r + 1) a
  let D := rankCanonicalForm n (r + 1) (a⁻¹ * A)
  have hCcan : C ∈ canonicalWords n (r + 1) := by
    rw [hnormal.image]
    exact ⟨a, rfl⟩
  have hDcan : D ∈ canonicalWords n (r + 1) := by
    rw [hnormal.image]
    exact ⟨a⁻¹ * A, rfl⟩
  have hproduct : rankCanonicalForm n (r + 1) (C * D) = A := by
    have hclass := (hnormal.classify (C * D) A).mpr (by
      rw [map_mul, hnormal.preserves_coset a,
        hnormal.preserves_coset (a⁻¹ * A), map_mul, map_inv, mul_inv_cancel_left])
    exact hclass.trans (hnormal.fixed A hA)
  rcases hselected : triangles (r + 1) C D with ⟨F, G, X, f₁, f₂, f₃⟩
  have htriangle := hproducts.triangle C hCcan D hDcan
  rw [hselected] at htriangle
  have htriangle := htriangle.1
  have hcut := rank_prefix_inverse_product_cut_comparison m n hm hn hbound r hr
    triangles hprev hnormal hproducts A a p₀ e₁ e₃ p M₁ M₃ C D F G X f₁ f₂ f₃
      hA ha hboundary hleft hout hp hfree rfl rfl hselected htriangle hproduct
  rcases hcut with hrawfree | ⟨W, d₁, d₃, hraw, himage, hside⟩
  · exact ⟨1, M₁, M₃, by simp only [FreeGroup.toWord_one, List.nil_append],
      by simp only [FreeGroup.toWord_one, List.nil_append], hrawfree⟩
  · have hfrees := ((triangleRealizes_iff n (r + 1) C D F G X f₁ f₂ f₃).mp htriangle).1.free
    refine ⟨W, d₁, d₃, hraw, himage, ?_⟩
    rcases hside with h₁ | h₂ | h₃
    · exact hfrees.1.of_infix h₁
    · exact hfrees.2.1.of_infix h₂
    · exact hfrees.2.2.of_infix h₃

end BurnsideX.Proof

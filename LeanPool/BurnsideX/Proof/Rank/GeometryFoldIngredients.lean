/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryFoldComparison
public import LeanPool.BurnsideX.Proof.Rank.RankTwoBoundary
public import LeanPool.BurnsideX.Proof.Rank.OneLetterSuffix
public import LeanPool.BurnsideX.Proof.Rank.GeometryPrefixDivergence

/-! # One-boundary geometric ingredients for compatible folds

Left and right folds retain literal seams and reflect equality with the old
boundary. This reflection is the equality safeguard needed by their consumer.
The prefix comparison is tied to the actual inverse-factor product selected
by the current partial stage, not an arbitrary free correcting word.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

variable (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
  (r : ℕ) (hr : 1 ≤ r)
  (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
  (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
  (hnormal : RankNormalizationHypotheses m n (r + 1))
  (hgluing : RankPeriodicGluingHypotheses m n (r + 1))

include hm hn hbound hr hprev hnormal hgluing in
/-- Higher, compare the ACTUAL inverse product with the left seam, then use
the protected fold. Reaching OR crossing the old boundary stops one letter
before it; an aligned boundary is left unchanged. Its rank-two free-side
proof uses the selected incoming shape, and the higher-rank proof retains
the canonical ambient inclusion. -/
theorem exists_rank_product_left_protected_seam
    (hprepare : ∀ A ∈ canonicalWords (m := m) n (r + 1),
      ∀ B ∈ canonicalWords n (r + 1),
        let (p₀, q₀, X, _, _, _) := triangles r A B
        ∃ p q M₁ M₂ M₃ : FreeGroup (Fin m),
          RankProductSeamHypotheses m n (r + 1) A B p q X M₁ M₂ M₃ ∧
          p.toWord <+: p₀.toWord ∧ q.toWord <:+ q₀.toWord ∧
          (p = p₀ → q = q₀ →
            rankCanonicalForm n (r + 1) (A * B) = rankCanonicalForm n r (A * B)))
    (A B p₀ q₀ X e₁ e₂ e₃ p q M₁ M₂ M₃ : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r + 1)) (hB : B ∈ canonicalWords n (r + 1))
    (hselected : triangles r A B = (p₀, q₀, X, e₁, e₂, e₃))
    (hseam : RankProductSeamHypotheses m n (r + 1) A B p q X M₁ M₂ M₃)
    (hp : p.toWord <+: p₀.toWord) (_hq : q.toWord <:+ q₀.toWord) :
    ∃ P d₁ N : FreeGroup (Fin m),
      RankProductSeamHypotheses m n (r + 1) A B P q X d₁ M₂ N ∧
      IsPowerFreeModulo n (r + 1) 15 d₁ ∧ N.toWord <:+: M₃.toWord ∧
      P.toWord <+: p₀.toWord ∧ (P = p₀ → p = p₀) := by
  by_cases hsame : p = p₀
  · have hAold : A ∈ canonicalWords n r := by
      simpa only [Nat.add_sub_cancel] using hnormal.nested (by omega) hA
    have hBold : B ∈ canonicalWords n r := by
      simpa only [Nat.add_sub_cancel] using hnormal.nested (by omega) hB
    have hold := (hprev r le_rfl).triangle A hAold B hBold
    rw [hselected] at hold
    have hleft := ((triangleRealizes_iff n r A B p₀ q₀ X e₁ e₂ e₃).mp hold.1).2.1
    have hnew := hseam.left
    rw [hsame] at hnew
    have hM₁ : M₁ = e₁ := FreeGroup.toWord_injective
      (List.append_cancel_left (List.append_cancel_right (hnew.symm.trans hleft)))
    refine ⟨p, M₁, M₃, hseam, ?_, List.infix_refl _, hp, fun _ => hsame⟩
    rw [hM₁]
    exact (((triangleRealizes_iff n r A B p₀ q₀ X e₁ e₂ e₃).mp hold.1).1.free.1).mono_rank
      (Nat.le_succ r)
  obtain ⟨P, d, N, hleft, hred, hout, hN, hP, hreflect, hlocation⟩ :=
    exists_rank_left_fold_comparison m n r hr triangles hprev hnormal
      hprepare A B p₀ q₀ X e₁ e₂ e₃ p q M₁ M₂ M₃ hA hB hselected hseam hp hsame
  have hfree : IsPowerFreeModulo n (r + 1) 15 d := by
    rcases hlocation with hsub | ⟨I, J, Y, F₁, F₂, F₃, hinverse, hsub⟩ | ⟨x, hword⟩
    · exact hseam.output_free.of_infix hsub
    · exact hinverse.output_free.of_infix hsub
    · have hAold : A ∈ canonicalWords n r := by
        simpa only [Nat.add_sub_cancel] using hnormal.nested (by omega) hA
      have hBold : B ∈ canonicalWords n r := by
        simpa only [Nat.add_sub_cancel] using hnormal.nested (by omega) hB
      by_cases hrank : r = 1
      · subst r
        have hshape := (hprev 1 le_rfl).rankOne_sides le_rfl A hAold B hBold
        rw [hselected] at hshape
        exact isPowerFreeModulo_two_cons_of_rankOne_side n e₁ d x hshape.1 hword
      · have hold := (hprev r le_rfl).triangle A hAold B hBold
        rw [hselected] at hold
        have he₁ := ((triangleRealizes_iff n r A B p₀ q₀ X e₁ e₂ e₃).mp hold.1).1.free.1
        apply isPowerFreeModulo_cons_of_core m n hm hn hbound (r + 1) (by omega)
          (hprev r le_rfl).toRankCoreHypotheses A e₁ d x
          (by simpa only [Nat.add_sub_cancel] using hAold) hword
          ⟨P.toWord, X.toWord, hleft.symm⟩
        simpa only [Nat.add_sub_cancel] using he₁
  exact ⟨P, d, N, ⟨hleft, hseam.right, hred, hout,
    hseam.output_free.of_infix hN⟩, hfree, hN, hP, hreflect⟩

include hm hn hbound hr hprev hnormal hgluing in
/-- Higher, the right boundary version after the left fold. The left side
and prefix stay literally the same, so its already proved freeness survives.
The old-boundary reflection prevents equality from breaking coherence. -/
theorem exists_rank_product_right_protected_seam
    (hprepare : ∀ A ∈ canonicalWords (m := m) n (r + 1),
      ∀ B ∈ canonicalWords n (r + 1),
        let (p₀, q₀, X, _, _, _) := triangles r A B
        ∃ p q M₁ M₂ M₃ : FreeGroup (Fin m),
          RankProductSeamHypotheses m n (r + 1) A B p q X M₁ M₂ M₃ ∧
          p.toWord <+: p₀.toWord ∧ q.toWord <:+ q₀.toWord ∧
          (p = p₀ → q = q₀ →
            rankCanonicalForm n (r + 1) (A * B) = rankCanonicalForm n r (A * B)))
    (A B p₀ q₀ X e₁ e₂ e₃ p q M₁ M₂ M₃ : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r + 1)) (hB : B ∈ canonicalWords n (r + 1))
    (hselected : triangles r A B = (p₀, q₀, X, e₁, e₂, e₃))
    (hseam : RankProductSeamHypotheses m n (r + 1) A B p q X M₁ M₂ M₃)
    (_hp : p.toWord <+: p₀.toWord) (hq : q.toWord <:+ q₀.toWord) :
    ∃ Q d₂ N : FreeGroup (Fin m),
      RankProductSeamHypotheses m n (r + 1) A B p Q X M₁ d₂ N ∧
      IsPowerFreeModulo n (r + 1) 15 d₂ ∧ N.toWord <:+: M₃.toWord ∧
      Q.toWord <:+ q₀.toWord ∧ (Q = q₀ → q = q₀) := by
  by_cases hsame : q = q₀
  · have hAold : A ∈ canonicalWords n r := by
      simpa only [Nat.add_sub_cancel] using hnormal.nested (by omega) hA
    have hBold : B ∈ canonicalWords n r := by
      simpa only [Nat.add_sub_cancel] using hnormal.nested (by omega) hB
    have hold := (hprev r le_rfl).triangle A hAold B hBold
    rw [hselected] at hold
    have hright := ((triangleRealizes_iff n r A B p₀ q₀ X e₁ e₂ e₃).mp hold.1).2.2.1
    have hnew := hseam.right
    rw [hsame] at hnew
    have hM₂ : M₂ = e₂ := FreeGroup.toWord_injective
      (List.append_cancel_left (List.append_cancel_right (hnew.symm.trans hright)))
    refine ⟨q, M₂, M₃, hseam, ?_, List.infix_refl _, hq, fun _ => hsame⟩
    rw [hM₂]
    exact (((triangleRealizes_iff n r A B p₀ q₀ X e₁ e₂ e₃).mp hold.1).1.free.2.1).mono_rank
      (Nat.le_succ r)
  obtain ⟨Q, d, N, hright, hred, hout, hN, hQ, hreflect, hlocation⟩ :=
    exists_rank_right_fold_comparison m n r hr triangles hprev hnormal
      hprepare A B p₀ q₀ X e₁ e₂ e₃ p q M₁ M₂ M₃ hA hB hselected hseam hq hsame
  have hfree : IsPowerFreeModulo n (r + 1) 15 d := by
    rcases hlocation with hsub | ⟨I, J, Y, F₁, F₂, F₃, hinverse, hsub⟩ | ⟨x, hword⟩
    · exact hseam.output_free.of_infix hsub
    · exact hinverse.output_free.of_infix hsub
    · have hAold : A ∈ canonicalWords n r := by
        simpa only [Nat.add_sub_cancel] using hnormal.nested (by omega) hA
      have hBold : B ∈ canonicalWords n r := by
        simpa only [Nat.add_sub_cancel] using hnormal.nested (by omega) hB
      by_cases hrank : r = 1
      · subst r
        have hshape := (hprev 1 le_rfl).rankOne_sides le_rfl A hAold B hBold
        rw [hselected] at hshape
        exact isPowerFreeModulo_two_append_singleton_of_rankOne_side n e₂ d x hshape.2 hword
      · have hold := (hprev r le_rfl).triangle A hAold B hBold
        rw [hselected] at hold
        have he₂ := ((triangleRealizes_iff n r A B p₀ q₀ X e₁ e₂ e₃).mp hold.1).1.free.2.1
        have hprevCore : ∀ j, j ≤ (r + 1) - 1 → RankCoreHypotheses m n j triangles :=
          fun j hj => (hprev j (by omega)).toRankCoreHypotheses
        apply isPowerFreeModulo_append_singleton_of_core m n hm hn hbound (r + 1)
          (by omega) hprevCore B e₂ d x
          (by simpa only [Nat.add_sub_cancel] using hBold) hword
          ⟨X⁻¹.toWord, Q.toWord, hright.symm⟩
        simpa only [Nat.add_sub_cancel] using he₂
  exact ⟨Q, d, N, ⟨hseam.left, hright, hred, hout,
    hseam.output_free.of_infix hN⟩, hfree, hN, hQ, hreflect⟩

include hm hn hbound hr hprev in
/-- Higher, compare a prefix cut with the actual product of its canonical
image and the canonical remaining factor. Either no fold is needed, or a
common-prefix fold leaves the raw residual inside one of THAT triangle's
free sides. This positional comparison is the missing one-sided geometric
argument; merely having a product triangle does not assert it. -/
theorem rank_prefix_inverse_product_cut_comparison
    (hnormal : RankNormalizationHypotheses m n (r + 1))
    (hproducts : RankProductGeometryHypotheses m n (r + 1) triangles)
    (A a p₀ e₁ e₃ p M₁ M₃ C D F G X f₁ f₂ f₃ : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r + 1)) (ha : a.toWord <+: A.toWord)
    (hboundary : RankPrefixBoundaryHypotheses m n r a p₀ e₁ e₃)
    (hleft : a.toWord = p.toWord ++ M₁.toWord)
    (hout : (rankCanonicalForm n (r + 1) a).toWord = p.toWord ++ M₃.toWord)
    (hp : p.toWord <+: p₀.toWord) (hfree : IsPowerFreeModulo n (r + 1) 15 M₃)
    (hC : C = rankCanonicalForm n (r + 1) a)
    (hD : D = rankCanonicalForm n (r + 1) (a⁻¹ * A))
    (hselected : triangles (r + 1) C D = (F, G, X, f₁, f₂, f₃))
    (htriangle : TriangleRealizes n (r + 1) C D F G X f₁ f₂ f₃)
    (hproduct : rankCanonicalForm n (r + 1) (C * D) = A) :
    IsPowerFreeModulo n (r + 1) 15 M₁ ∨
      ∃ W d₁ d₃ : FreeGroup (Fin m),
        M₁.toWord = W.toWord ++ d₁.toWord ∧ M₃.toWord = W.toWord ++ d₃.toWord ∧
        (d₁.toWord <:+: f₁.toWord ∨ d₁.toWord <:+: f₂.toWord ∨
          d₁.toWord <:+: f₃.toWord) := by
  obtain ⟨W, U, V, hM₁, hM₃, htail⟩ := exists_common_prefix_remainders M₁.toWord M₃.toWord
  have hred₁ : FreeGroup.IsReduced (W ++ U) := by
    rw [← hM₁]
    exact FreeGroup.isReduced_toWord
  have hred₃ : FreeGroup.IsReduced (W ++ V) := by
    rw [← hM₃]
    exact FreeGroup.isReduced_toWord
  let w := FreeGroup.mk W
  let d := FreeGroup.mk U
  let e := FreeGroup.mk V
  have hw : w.toWord = W := by
    change (FreeGroup.mk W).toWord = W
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hred₁.left_of_append]
  have hd : d.toWord = U := by
    change (FreeGroup.mk U).toWord = U
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hred₁.right_of_append]
  have he : e.toWord = V := by
    change (FreeGroup.mk V).toWord = V
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hred₃.right_of_append]
  have hsplit₁ : M₁.toWord = w.toWord ++ d.toWord := by rw [hw, hd]; exact hM₁
  have hsplit₃ : M₃.toWord = w.toWord ++ e.toWord := by rw [hw, he]; exact hM₃
  rcases htail with hU | hV | ⟨x, y, U', V', hxy, hU, hV⟩
  · refine Or.inr ⟨w, d, e, hsplit₁, hsplit₃, Or.inl ?_⟩
    rw [hd, hU]
    exact List.nil_infix
  · by_cases hU : U = []
    · refine Or.inr ⟨w, d, e, hsplit₁, hsplit₃, Or.inl ?_⟩
      rw [hd, hU]
      exact List.nil_infix
    · have hraw : a.toWord = (p.toWord ++ W) ++ U := by
        rw [hleft, hM₁, List.append_assoc]
      have hasplit : a = (p * w) * d := by
        simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hraw
      have hcansplit : rankCanonicalForm n (r + 1) a = p * w := by
        have h := hout
        rw [hM₃, hV, List.append_nil] at h
        simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk h
      let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators (m := m) n i))
      have hq := hnormal.preserves_coset a
      change f (rankCanonicalForm n (r + 1) a) = f a at hq
      rw [hcansplit, hasplit] at hq
      have hq' : f (p * w) = f (p * w) * f d := hq.trans (map_mul f (p * w) d)
      have hdone : f d = 1 := (mul_left_cancel ((mul_one (f (p * w))).trans hq')).symm
      have hmem : d ∈ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i) :=
        (QuotientGroup.eq_one_iff d).mp hdone
      have hdne : d ≠ 1 := by
        intro h
        have h' := congrArg FreeGroup.toWord h
        rw [hd, FreeGroup.toWord_one] at h'
        exact hU h'
      have hdsub : d.toWord <:+: a.toWord :=
        ⟨p.toWord ++ W, [], by simpa only [hd, List.append_nil] using hraw.symm⟩
      exact False.elim (hnormal.subword_ne_one A hA d hdne (hdsub.trans ha.isInfix) hmem)
  · refine Or.inr ⟨w, d, e, hsplit₁, hsplit₃, ?_⟩
    exact rank_prefix_first_divergence_in_triangle m n hm hn hbound r hr triangles hprev
      hnormal hproducts A a p₀ e₁ e₃ p M₁ M₃ C D F G X f₁ f₂ f₃ w d e
      hA ha hboundary hleft hout hp hfree hC hD hselected htriangle hproduct
      hsplit₁ hsplit₃ x y U' V' hxy (by rw [hd]; exact hU) (by rw [he]; exact hV)

end BurnsideX.Proof

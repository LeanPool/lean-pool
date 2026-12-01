/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryAssembly
public import LeanPool.BurnsideX.ART.Word.CommonPrefixRemainders
public import LeanPool.BurnsideX.ART.Word.OccurrenceContainment

/-! # The first prefix divergence in the actual inverse-factor triangle -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher, the actual first-divergence location. After empty remainders
have been excluded by literal cancellation/noncollapse, the remaining raw
tail lies in one of the three free sides of the selected inverse-factor
product. No prefix normal form or free-tail existence is asserted here. -/
theorem rank_prefix_first_divergence_in_triangle (m n : ℕ) (_hm : 2 ≤ m) (_hn : Odd n)
    (_hbound : 491 ≤ n) (r : ℕ) (_hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (_hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hnormal : RankNormalizationHypotheses m n (r + 1))
    (_hproducts : RankProductGeometryHypotheses m n (r + 1) triangles)
    (A a p₀ e₁ e₃ p M₁ M₃ C D F G X f₁ f₂ f₃ W d e : FreeGroup (Fin m))
    (_hA : A ∈ canonicalWords n (r + 1)) (ha : a.toWord <+: A.toWord)
    (_hboundary : RankPrefixBoundaryHypotheses m n r a p₀ e₁ e₃)
    (hleft : a.toWord = p.toWord ++ M₁.toWord)
    (hout : (rankCanonicalForm n (r + 1) a).toWord = p.toWord ++ M₃.toWord)
    (_hp : p.toWord <+: p₀.toWord) (_hfree : IsPowerFreeModulo n (r + 1) 15 M₃)
    (hC : C = rankCanonicalForm n (r + 1) a)
    (hD : D = rankCanonicalForm n (r + 1) (a⁻¹ * A))
    (_hselected : triangles (r + 1) C D = (F, G, X, f₁, f₂, f₃))
    (htriangle : TriangleRealizes n (r + 1) C D F G X f₁ f₂ f₃)
    (hproduct : rankCanonicalForm n (r + 1) (C * D) = A)
    (hsplit₁ : M₁.toWord = W.toWord ++ d.toWord)
    (hsplit₃ : M₃.toWord = W.toWord ++ e.toWord)
    (x y : Fin m × Bool) (U V : List (Fin m × Bool)) (hxy : x ≠ y)
    (hd : d.toWord = x :: U) (he : e.toWord = y :: V) :
    d.toWord <:+: f₁.toWord ∨ d.toWord <:+: f₂.toWord ∨ d.toWord <:+: f₃.toWord := by
  classical
  let J := p.toWord ++ W.toWord
  have hraw : a.toWord = J ++ d.toWord := by
    simpa only [J, hsplit₁, List.append_assoc] using hleft
  have hcan : C.toWord = J ++ e.toWord := by
    rw [hC]
    simpa only [J, hsplit₃, List.append_assoc] using hout
  have hJmax (P : List (Fin m × Bool)) (hPa : P <+: a.toWord)
      (hPC : P <+: C.toWord) : P.length ≤ J.length :=
    common_prefix_length_le_of_first_difference a.toWord C.toWord J U V x y hxy
      (by rw [hraw, hd]) (by rw [hcan, he]) P hPa hPC
  obtain ⟨htri, hCword, hDword, _, houtput⟩ :=
    (triangleRealizes_iff n (r + 1) C D F G X f₁ f₂ f₃).mp htriangle
  have hAword : A.toWord = F.toWord ++ f₃.toWord ++ G.toWord := by
    rwa [hproduct] at houtput
  have hFA : F.toWord <+: A.toWord := ⟨f₃.toWord ++ G.toWord,
    by simpa only [List.append_assoc] using hAword.symm⟩
  have hFC : F.toWord <+: C.toWord := ⟨f₁.toWord ++ X.toWord,
    by simpa only [List.append_assoc] using hCword.symm⟩
  have hstart : F.toWord.length ≤ J.length := by
    by_cases hFa : F.toWord.length ≤ a.toWord.length
    · exact hJmax F.toWord (List.prefix_of_prefix_length_le hFA ha hFa) hFC
    · have haC : a.toWord <+: C.toWord :=
        (List.prefix_of_prefix_length_le ha hFA (by omega)).trans hFC
      have hlen := hJmax a.toWord List.prefix_rfl haC
      have hrawlen := congrArg List.length hraw
      rw [hd] at hrawlen
      simp only [List.length_append, List.length_cons] at hrawlen
      omega
  have hend : a.toWord.length ≤ F.toWord.length + f₃.toWord.length := by
    by_contra hlong
    have hprefix : F.toWord ++ f₃.toWord <+: A.toWord := ⟨G.toWord, hAword.symm⟩
    obtain ⟨H, hH⟩ := List.prefix_of_prefix_length_le hprefix ha (by
      simp only [List.length_append]
      omega)
    obtain ⟨T, hT⟩ := ha
    have hHG : H ++ T = G.toWord := by
      apply List.append_cancel_left (as := F.toWord ++ f₃.toWord)
      calc
        _ = a.toWord ++ T := by rw [← List.append_assoc, hH]
        _ = A.toWord := hT
        _ = _ := hAword
    have hHpos : 0 < H.length := by
      have hlen := congrArg List.length hH
      simp only [List.length_append] at hlen
      omega
    let Z := FreeGroup.mk (X⁻¹.toWord ++ f₂.toWord ++ H)
    have hDsplit : D.toWord = (X⁻¹.toWord ++ f₂.toWord ++ H) ++ T := by
      rw [hDword, ← hHG]
      simp only [List.append_assoc]
    have hred : FreeGroup.IsReduced (X⁻¹.toWord ++ f₂.toWord ++ H) := by
      have h : FreeGroup.IsReduced D.toWord := FreeGroup.isReduced_toWord
      rw [hDsplit] at h
      exact h.left_of_append
    have hZword : Z.toWord = X⁻¹.toWord ++ f₂.toWord ++ H := by
      change (FreeGroup.mk (X⁻¹.toWord ++ f₂.toWord ++ H)).toWord = _
      rw [FreeGroup.toWord_mk, hred.reduce_eq]
    have hZne : Z ≠ 1 := by
      intro hz
      have hlen := congrArg (fun z : FreeGroup (Fin m) => z.toWord.length) hz
      rw [hZword, FreeGroup.toWord_one] at hlen
      simp only [List.length_append, List.length_nil] at hlen
      omega
    have hZsub : Z.toWord <:+: D.toWord := ⟨[], T, by
      simp only [List.nil_append, hZword]
      exact hDsplit.symm⟩
    have hDcan : D ∈ canonicalWords n (r + 1) := by
      rw [hD, hnormal.image]
      exact ⟨a⁻¹ * A, rfl⟩
    let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators (m := m) n i))
    have hCq : f C = f a := by
      rw [hC]
      exact hnormal.preserves_coset a
    have hrawgroup : a = F * f₃ * FreeGroup.mk H := by
      simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using
        congrArg FreeGroup.mk hH.symm
    have hCX : f f₁ * f X = f f₃ * f (FreeGroup.mk H) := by
      rw [htriangle.left, hrawgroup] at hCq
      simp only [map_mul, mul_assoc] at hCq
      exact mul_left_cancel hCq
    have hf₃ : f f₁ * f f₂ = f f₃ := by
      have hrel := ((isCanonicalTriangle_iff n (r + 1) f₁ f₂ f₃).mp htri).2.2.2
      have hzero := (QuotientGroup.eq_one_iff (f₁ * f₂ * f₃⁻¹)).mpr hrel
      change f (f₁ * f₂ * f₃⁻¹) = 1 at hzero
      rw [map_mul, map_mul, map_inv] at hzero
      exact mul_inv_eq_one.mp hzero
    have hX : f X = f f₂ * f (FreeGroup.mk H) := by
      apply mul_left_cancel (a := f f₁)
      rw [hCX, ← hf₃, mul_assoc]
    have hZgroup : Z = X⁻¹ * f₂ * FreeGroup.mk H := by
      change FreeGroup.mk (X⁻¹.toWord ++ f₂.toWord ++ H) = _
      simp only [← FreeGroup.mul_mk, FreeGroup.mk_toWord]
    have hZmem : Z ∈ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i) := by
      apply (QuotientGroup.eq_one_iff Z).mp
      change f Z = 1
      rw [hZgroup, map_mul, map_mul, map_inv, mul_assoc, ← hX, inv_mul_cancel]
    exact hnormal.subword_ne_one D hDcan Z hZne hZsub hZmem
  obtain ⟨T, hT⟩ := ha
  have hrawA : A.toWord = J ++ d.toWord ++ T := by rw [← hraw, hT]
  have hend' : J.length + d.toWord.length ≤ F.toWord.length + f₃.toWord.length := by
    rw [hraw, List.length_append] at hend
    exact hend
  exact Or.inr (Or.inr (isInfix_of_literal_interval_containment A.toWord J d.toWord T
    F.toWord f₃.toWord G.toWord hrawA hAword hstart hend'))

end BurnsideX.Proof

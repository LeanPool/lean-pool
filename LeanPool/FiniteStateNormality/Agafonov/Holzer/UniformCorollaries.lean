/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformStatement
public import Mathlib.Tactic.Ring

/-!
# Corollaries 9, 25 and 27 of Holzer's comparison, conditional form

Holzer, *Multi-head finite automata: data-independent versus
data-dependent computations*, TCS 286 (2002), 97–116: Corollary 9,
Corollary 25 and Corollary 27.

Each corollary is proved from the named statements of `UniformStatement`
(Theorem 6, first half; Lemma 7; Theorems 8, 24 and 26; reduction
closure) taken as hypotheses.  The only closure used for classes with
advice is the elementary absorption `(C/poly)/poly ⊆ C/poly`, proved
here for the prefix convention.
-/

@[expose] public section



namespace Agafonov.Holzer

open Logspace

/-- Dropping the one-way flag enlarges a uniform class. -/
theorem holzerUniformClass_oneWay_subset (k : ℕ) (det : Bool) :
    HolzerUniformClass Bool k det true ⊆ HolzerUniformClass Bool k det false := by
  rintro A ⟨hf, hn, hk, q, M, hd, _, hM⟩
  exact ⟨hf, hn, hk, q, M, hd, fun h => absurd h (by decide), hM⟩

/-- A data-independent language is an ordinary language of the same kind. -/
theorem holzerUniformDiClass_subset (k : ℕ) (det oneWay : Bool)
    (mode : HolzerTrajectory) :
    HolzerUniformDiClass Bool k det oneWay mode ⊆ HolzerUniformClass Bool k det oneWay := by
  rintro A ⟨hf, hn, hk, q, M, hd, ho, _, hM⟩
  exact ⟨hf, hn, hk, q, M, hd, ho, hM⟩

/-- Deterministic logarithmic space is nondeterministic logarithmic space. -/
theorem holzerLogspaceL_subset_NL : LogspaceL ⊆ LogspaceNL := by
  rintro A ⟨c, hc, M, _, hM, hs⟩
  exact ⟨c, hc, M, hM, hs⟩

/-- Advice is monotone in the class. -/
theorem holzerAdvicePoly_mono {C C' : Set (Set (List Bool))} (h : C ⊆ C') :
    HolzerAdvicePoly C ⊆ HolzerAdvicePoly C' := by
  rintro A ⟨S, hS, α, D, d, hD, hα, hA⟩
  exact ⟨S, h hS, α, D, d, hD, hα, hA⟩

/-- Empty advice: a class is inside its advice class. -/
theorem holzerSubset_advicePoly (C : Set (Set (List Bool))) :
    C ⊆ HolzerAdvicePoly C := by
  intro A hA
  refine ⟨A, hA, fun _ => [], 1, 0, Nat.one_pos, fun n => by simp, fun w => by simp⟩

private theorem advice_length_bound (D D' d d' a n b : ℕ)
    (ha : a ≤ D * (n + 1) ^ d) (hb : b ≤ D' * (a + n + 1) ^ d') :
    b + a ≤ (D' * (D + 1) ^ d' + D) * (n + 1) ^ ((d + 1) * d' + d) := by
  have hm : 1 ≤ n + 1 := by omega
  have h1 : a + n + 1 ≤ (D + 1) * (n + 1) ^ (d + 1) := by
    have e1 : (n + 1) ^ d ≤ (n + 1) ^ (d + 1) := Nat.pow_le_pow_right hm (by omega)
    have e2 : n + 1 ≤ (n + 1) ^ (d + 1) := by
      calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
        _ ≤ (n + 1) ^ (d + 1) := Nat.pow_le_pow_right hm (by omega)
    calc a + n + 1 ≤ D * (n + 1) ^ d + (n + 1) := by omega
      _ ≤ D * (n + 1) ^ (d + 1) + (n + 1) ^ (d + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_left D e1) e2
      _ = (D + 1) * (n + 1) ^ (d + 1) := by ring
  have h2 : (a + n + 1) ^ d' ≤ (D + 1) ^ d' * (n + 1) ^ ((d + 1) * d') := by
    calc (a + n + 1) ^ d' ≤ ((D + 1) * (n + 1) ^ (d + 1)) ^ d' :=
          Nat.pow_le_pow_left h1 d'
      _ = (D + 1) ^ d' * (n + 1) ^ ((d + 1) * d') := by rw [mul_pow, ← pow_mul]
  have e3 : (n + 1) ^ ((d + 1) * d') ≤ (n + 1) ^ ((d + 1) * d' + d) :=
    Nat.pow_le_pow_right hm (by omega)
  have e4 : (n + 1) ^ d ≤ (n + 1) ^ ((d + 1) * d' + d) :=
    Nat.pow_le_pow_right hm (by omega)
  calc b + a ≤ D' * ((D + 1) ^ d' * (n + 1) ^ ((d + 1) * d')) + D * (n + 1) ^ d :=
        Nat.add_le_add (hb.trans (Nat.mul_le_mul_left D' h2)) ha
    _ ≤ D' * ((D + 1) ^ d' * (n + 1) ^ ((d + 1) * d' + d)) +
          D * (n + 1) ^ ((d + 1) * d' + d) :=
        Nat.add_le_add (Nat.mul_le_mul_left D' (Nat.mul_le_mul_left _ e3))
          (Nat.mul_le_mul_left D e4)
    _ = (D' * (D + 1) ^ d' + D) * (n + 1) ^ ((d + 1) * d' + d) := by ring

/-- Advice on advice is advice: the advice of the inner class depends only
on the length `|α n| + n`, which the outer advice determines. -/
theorem holzerAdvicePoly_absorb (C : Set (Set (List Bool))) :
    HolzerAdvicePoly (HolzerAdvicePoly C) ⊆ HolzerAdvicePoly C := by
  rintro A ⟨S, ⟨S', hS', β, D', d', hD', hβ, hS⟩, α, D, d, hD, hα, hA⟩
  refine ⟨S', hS', fun n => β ((α n).length + n) ++ α n,
    D' * (D + 1) ^ d' + D, (d + 1) * d' + d, ?_, ?_, ?_⟩
  · have := Nat.mul_pos hD' (Nat.pow_pos (Nat.succ_pos D) : 0 < (D + 1) ^ d')
    omega
  · intro n
    rw [List.length_append]
    exact advice_length_bound D D' d d' _ n _ (hα n) (hβ _)
  · intro w
    have hl : (α w.length ++ w).length = (α w.length).length + w.length :=
      List.length_append
    rw [hA, hS, hl]
    change _ ↔ (β ((α w.length).length + w.length) ++ α w.length) ++ w ∈ S'
    rw [List.append_assoc]

/-- Holzer, Corollary 9, conditional on the cited results. -/
theorem HolzerCorollaryNineStatement_holds (uNC : Set (Set (List Bool)))
    (Red : Set (List Bool → List Bool)) (mode : HolzerTrajectory) :
    HolzerCorollaryNineStatement uNC Red mode := by
  intro h6 h8 h7 hcl
  obtain ⟨_, hU⟩ := h8
  obtain ⟨⟨G1, hG1, hc1⟩, ⟨G2, hG2, hc2⟩⟩ := h7
  have hDiL : uNC ⊆ LogspaceL := by
    rw [hU]
    rintro A ⟨k, hk, hA⟩
    exact h6.1 k hk (holzerUniformDiClass_subset k true false mode hA)
  constructor
  · constructor
    · intro hE A hA
      have h1 : A ∈ LogspaceL := h6.1 2 (by omega) (holzerUniformClass_oneWay_subset 2 true hA)
      rw [← hE, hU] at h1
      exact h1
    · intro hsub
      apply Set.Subset.antisymm hDiL
      intro A hA
      obtain ⟨f, hf, hAf⟩ := hc1 A hA
      apply hcl A G1 f hf hAf
      rw [hU]
      exact hsub hG1
  · constructor
    · intro hE A hA
      have h1 : A ∈ LogspaceNL :=
        h6.2 2 (by omega) (holzerUniformClass_oneWay_subset 2 false hA)
      rw [← hE, hU] at h1
      exact h1
    · intro hsub
      apply Set.Subset.antisymm (hDiL.trans holzerLogspaceL_subset_NL)
      intro A hA
      obtain ⟨f, hf, hAf⟩ := hc2 A hA
      apply hcl A G2 f hf hAf
      rw [hU]
      exact hsub hG2

/-- Holzer, Corollary 25, conditional on the cited results. -/
theorem HolzerCorollaryTwentyFiveStatement_holds
    (Red : Set (List Bool → List Bool)) :
    HolzerCorollaryTwentyFiveStatement Red := by
  intro h6 h24 h7 hcl
  obtain ⟨hDL, _⟩ := h24
  obtain ⟨_, ⟨G2, hG2, hc2⟩⟩ := h7
  constructor
  · intro hE A hA
    have h1 : A ∈ LogspaceNL :=
      h6.2 2 (by omega) (holzerUniformClass_oneWay_subset 2 false hA)
    have h2 : A ∈ HolzerAdvicePoly LogspaceNL := holzerSubset_advicePoly _ h1
    rw [← hE, ← hDL] at h2
    exact h2
  · intro hsub
    have hG : G2 ∈ HolzerAdvicePoly LogspaceL := by
      rw [← hDL]
      exact hsub hG2
    have hNL : LogspaceNL ⊆ HolzerAdvicePoly LogspaceL := by
      intro A hA
      obtain ⟨f, hf, hAf⟩ := hc2 A hA
      exact hcl A G2 f hf hAf hG
    apply Set.Subset.antisymm
    · exact holzerAdvicePoly_mono holzerLogspaceL_subset_NL
    · exact (holzerAdvicePoly_mono hNL).trans (holzerAdvicePoly_absorb _)

/-- Holzer, Corollary 27, conditional on the cited results. -/
theorem HolzerCorollaryTwentySevenStatement_holds
    (Red : Set (List Bool → List Bool)) (mode : HolzerTrajectory) :
    HolzerCorollaryTwentySevenStatement Red mode := by
  intro h6 h26 h7 hcl
  obtain ⟨_, _, hNC⟩ := h26
  obtain ⟨⟨G1, hG1, hc1⟩, ⟨G2, hG2, hc2⟩⟩ := h7
  have hDL : HolzerUniformDiClass Bool 5 true false mode ⊆ LogspaceL := fun A hA =>
    h6.1 5 (by omega) (holzerUniformDiClass_subset 5 true false mode hA)
  have hNCL : HolzerNCOneClass ⊆ HolzerAdvicePoly LogspaceL := by
    rw [hNC]
    exact holzerAdvicePoly_mono hDL
  have habs : ∀ C : Set (Set (List Bool)), C ⊆ HolzerNCOneClass →
      HolzerAdvicePoly C ⊆ HolzerNCOneClass := by
    intro C hC
    rw [hNC]
    refine (holzerAdvicePoly_mono ?_).trans (holzerAdvicePoly_absorb _)
    rw [← hNC]
    exact hC
  constructor
  · constructor
    · intro hE A hA
      have h1 : A ∈ LogspaceL :=
        h6.1 2 (by omega) (holzerUniformClass_oneWay_subset 2 true hA)
      have h2 : A ∈ HolzerAdvicePoly LogspaceL := holzerSubset_advicePoly _ h1
      rw [← hE, hNC] at h2
      exact h2
    · intro hsub
      have hG : G1 ∈ HolzerNCOneClass := by
        rw [hNC]
        exact hsub hG1
      have hLN : LogspaceL ⊆ HolzerNCOneClass := by
        intro A hA
        obtain ⟨f, hf, hAf⟩ := hc1 A hA
        exact hcl A G1 f hf hAf hG
      exact Set.Subset.antisymm hNCL (habs _ hLN)
  · constructor
    · intro hE A hA
      have h1 : A ∈ LogspaceNL :=
        h6.2 2 (by omega) (holzerUniformClass_oneWay_subset 2 false hA)
      have h2 : A ∈ HolzerAdvicePoly LogspaceNL := holzerSubset_advicePoly _ h1
      rw [← hE, hNC] at h2
      exact h2
    · intro hsub
      have hG : G2 ∈ HolzerNCOneClass := by
        rw [hNC]
        exact hsub hG2
      have hLN : LogspaceNL ⊆ HolzerNCOneClass := by
        intro A hA
        obtain ⟨f, hf, hAf⟩ := hc2 A hA
        exact hcl A G2 f hf hAf hG
      exact Set.Subset.antisymm
        (hNCL.trans (holzerAdvicePoly_mono holzerLogspaceL_subset_NL)) (habs _ hLN)

end Agafonov.Holzer

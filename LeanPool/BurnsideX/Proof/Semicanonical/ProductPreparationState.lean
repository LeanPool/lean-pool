/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationInterface
public import LeanPool.BurnsideX.Proof.Turns.ShortMiddle

/-! # Invariant of one unfinished product seam

All words and cuts are parameters. This records proof properties of an actual
seam; it implements neither a preparation algorithm nor a canonical operation.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The common invariant before and after a shrinking seam turn. A still
unbounded state has a 46-free middle, as required for the next seam turn. -/
structure RankProductPreparationStateHypotheses (m n s : ℕ) (κ : ℚ)
    (A B p₀ q₀ X C L Q R U V : FreeGroup (Fin m)) : Prop where
  old_triangle : ∃ e₁ e₂ e₃ : FreeGroup (Fin m),
    TriangleRealizes n (s - 1) A B p₀ q₀ X e₁ e₂ e₃
  canonical : C ∈ canonicalWords n (s - 1)
  coset : QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s, relators n i)) C =
    QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s, relators n i)) (A * B)
  word : C.toWord = L.toWord ++ Q.toWord ++ R.toWord
  left : A.toWord = L.toWord ++ U.toWord ++ X.toWord
  right : B.toWord = X⁻¹.toWord ++ V.toWord ++ R.toWord
  reduced : FreeGroup.IsReduced (L.toWord ++ U.toWord ++ V.toWord ++ R.toWord)
  retained_prefix : L.toWord <+: p₀.toWord
  suffix : R.toWord <:+ q₀.toWord
  middle : ∃ D E : FreeGroup (Fin m), ∃ z : List (Fin m × Bool),
    Q.toWord = D.toWord ++ z ++ E.toWord ∧
    (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
      ¬(List.replicate 15 b.toWord).flatten <:+: D.toWord) ∧
    (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
      ¬(List.replicate 15 b.toWord).flatten <:+: E.toWord) ∧
    (z = [] ∨ ∃ b : FreeGroup (Fin m), ∃ K : ℕ,
      b ^ n ∈ relators n s ∧ z <+: (List.replicate K b.toWord).flatten)
  aligned : L = p₀ → R = q₀ → C = rankCanonicalForm n (s - 1) (A * B)
  nonterminal_middle : HasLargeRankPower n s (κ + 46) C →
    ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
      ¬(List.replicate 46 b.toWord).flatten <:+: Q.toWord

/-- The actual selected old triangle initializes the invariant. Its output
side is 15-free, so the initial 46-free condition needs no bound on the product. -/
theorem rank_product_preparation_initial_state {m n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : RankCoreHypotheses m n (s - 1) triangles) (κ : ℚ)
    (A B p₀ q₀ X e₁ e₂ e₃ : FreeGroup (Fin m))
    (hreal : TriangleRealizes n (s - 1) A B p₀ q₀ X e₁ e₂ e₃) :
    RankProductPreparationStateHypotheses m n s κ A B p₀ q₀ X
      (rankCanonicalForm n (s - 1) (A * B)) p₀ e₃ q₀ e₁ e₂ := by
  obtain ⟨htri, hleft, hright, hred, hword⟩ :=
    (triangleRealizes_iff n (s - 1) A B p₀ q₀ X e₁ e₂ e₃).mp hreal
  have hfree := not_rank_power_fifteen_in_free_fragment n s hn hs e₃
    htri.free.2.2 e₃.toWord (List.infix_refl _)
  refine {
    old_triangle := ⟨e₁, e₂, e₃, hreal⟩
    canonical := rankCanonicalForm_mem hprev (A * B)
    coset := ?_
    word := hword
    left := hleft
    right := hright
    reduced := hred
    retained_prefix := List.prefix_rfl
    suffix := List.suffix_rfl
    middle := ⟨e₃, 1, [], ?_, hfree, ?_, Or.inl rfl⟩
    aligned := fun _ _ => rfl
    nonterminal_middle := ?_ }
  · apply QuotientGroup.eq_iff_div_mem.mpr
    apply rankNormalClosure_mono (by omega : s - 1 ≤ s)
    exact QuotientGroup.eq_iff_div_mem.mp (rankCanonicalForm_preserves_coset hprev (A * B))
  · simp only [FreeGroup.toWord_one, List.append_nil]
  · intro b hb hsub
    have hlen := hsub.length_le
    have hpos := List.length_pos_iff.mpr (fun hz =>
      (root_properties_of_pow_mem_relators n s hn hs b hb).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp hz))
    simp only [FreeGroup.toWord_one, List.length_nil, List.length_flatten,
      List.map_replicate, List.sum_replicate, nsmul_eq_mul, Nat.cast_id] at hlen
    omega
  · intro _ b hb hsub
    exact hfree b hb ((flatten_replicate_prefix b.toWord (show 15 ≤ 46 by omega)).isInfix.trans
        hsub)

end BurnsideX.Proof

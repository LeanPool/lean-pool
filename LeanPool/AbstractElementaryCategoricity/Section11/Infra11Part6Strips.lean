/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Proposition116Clauses

/-!
- result: Proposition 11.6 (Tiled presentations)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:249-253
- step: clause (4), disjoint convex substrips of a tile.
- excerpt: 4400 '4. Tiles may be chosen with µ pairwise disjoint convex substrips, each of size
  µ.'; 4422 'Finally a lexicographic sum, indexed by a linear order of size µ, of dense
  endpoint-free orders of size µ is still dense and endpoint-free and has size µ. Its summands are
  the desired convex substrips.'
- note: pre-decomposition of `proposition_11_6` (Dec 8); interpretation of the statement in
  `Proposition116Clauses.lean`, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open Cardinal

/-- Proposition 11.6(4): a tile at `µ` with `µ` pairwise disjoint convex substrips of size `µ`. -/
theorem infra_11_6_strips (μ : Cardinal.{u}) (hμ : ℵ₀ ≤ μ) : Prop116Strips μ := by
  -- aec.tex 4422: "a lexicographic sum, indexed by a linear order of size µ, of dense
  -- endpoint-free orders of size µ is still dense and endpoint-free and has size µ. Its summands
  -- are the desired convex substrips." Index `ι` of size `µ`; summand `W = ι ×ₗ ℚ`.
  let ι : Type u := μ.ord.ToType
  have hι : #ι = μ := Cardinal.mk_ord_toType μ
  have hW : #(ι ×ₗ ℚ) = μ := by
    change #(ι × ℚ) = μ
    rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_eq_aleph0 ℚ, hι, Cardinal.lift_aleph0]
    exact Cardinal.mul_eq_left hμ hμ (by simp)
  have hT : #(ι ×ₗ (ι ×ₗ ℚ)) = μ := by
    change #(ι × (ι ×ₗ ℚ)) = μ
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hι, hW]
    exact Cardinal.mul_eq_self hμ
  refine ⟨ι ×ₗ (ι ×ₗ ℚ), inferInstance, inferInstance, inferInstance, inferInstance, hT, ι,
    fun i => {p | (ofLex p).1 = i}, hι, ?_, fun i => ⟨?_, ?_⟩⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro p hp hq
    exact hij (hp.symm.trans hq)
  · refine ⟨fun a ha b hb x hx => ?_⟩
    have h1 : (ofLex a).1 ≤ (ofLex x).1 := (Prod.Lex.monotone_fst _ _ hx.1)
    have h2 : (ofLex x).1 ≤ (ofLex b).1 := (Prod.Lex.monotone_fst _ _ hx.2)
    have ha' : (ofLex a).1 = i := ha
    have hb' : (ofLex b).1 = i := hb
    change (ofLex x).1 = i
    exact le_antisymm (hb' ▸ h2) (ha' ▸ h1)
  · rw [← hW]
    refine Cardinal.mk_congr ⟨fun p => (ofLex p.val).2, fun w => ⟨toLex (i, w), rfl⟩,
      fun p => ?_, fun w => rfl⟩
    obtain ⟨p, hp⟩ := p
    have hp' : (ofLex p).1 = i := hp
    apply Subtype.ext
    change toLex (i, (ofLex p).2) = p
    rw [← hp']
    rfl

end
end AEC

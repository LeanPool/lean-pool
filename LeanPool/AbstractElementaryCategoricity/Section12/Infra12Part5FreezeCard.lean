/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.TiledTesting
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part5ExcCard

/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:264-267
- step: the frozen set F (S, all of J₀, every rational position of every exceptional fibre) has
  cardinality at most max(|S|, |J₀|, ℵ₀).
- excerpt: aec.tex 4740 "Freeze the entire initial order J₀, every rational position of every
  exceptional fiber, and all positions of T. The resulting ordered set F has cardinality at most ζ,
  since every fiber is countable."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; uses
  `infra_12_5_exc_card`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_5_freeze_card {J₀ L : Type u} [LinearOrder J₀] [LinearOrder L] {m : ℕ}
    {H : Fin m → Type u}
    [∀ i, LinearOrder (H i)] (e : TiledOrder J₀ H ↪o L) (S : Set L) :
    #(TiledTesting.frozenSet e S) ≤ max (max #S #J₀) aleph0 := by
  classical
  let f : J₀ ⊕ ({p : Σ i, H i // TiledTesting.Exc e S p} × ℚ) → TiledOrder J₀ H :=
    Sum.elim (fun a => toLex (Sum.inl a)) (fun pq => TiledTesting.fib pq.1.val.1 pq.1.val.2 pq.2)
  have hsub : {x | TiledTesting.InFrozen e S x} ⊆ Set.range f := by
    intro x hx
    rcases hxx : ofLex x with a | p
    · refine ⟨Sum.inl a, ?_⟩
      have ex : x = toLex (Sum.inl a) := by rw [← hxx]; rfl
      rw [ex]
      rfl
    · refine ⟨Sum.inr (⟨⟨(ofLex p).1, (ofLex (ofLex p).2).1⟩, hx p hxx⟩,
        (ofLex (ofLex p).2).2.down), ?_⟩
      have ex : x = toLex (Sum.inr p) := by rw [← hxx]; rfl
      rw [ex]
      rfl
  have hM : aleph0 ≤ max (max #S #J₀) aleph0 := le_max_right _ _
  have hS : #S ≤ max (max #S #J₀) aleph0 := (le_max_left _ _).trans (le_max_left _ _)
  have hJ : #J₀ ≤ max (max #S #J₀) aleph0 := (le_max_right _ _).trans (le_max_left _ _)
  have hdom : #(J₀ ⊕ ({p : Σ i, H i // TiledTesting.Exc e S p} × ℚ)) ≤
      max (max #S #J₀) aleph0 := by
    simp only [mk_sum, mk_prod, lift_id, Cardinal.mkRat, lift_aleph0, lift_uzero]
    refine add_le_of_le hM ?_ ?_
    · simp
    · have h1 := infra_12_5_exc_card e S
      calc #{p : Σ i, H i // TiledTesting.Exc e S p} * aleph0
          ≤ #S * aleph0 := mul_le_mul' h1 le_rfl
        _ ≤ max (max #S aleph0) aleph0 := mul_le_max _ _
        _ ≤ max (max #S #J₀) aleph0 := max_le (max_le hS hM) hM
  have h1 : #(e '' {x | TiledTesting.InFrozen e S x}) ≤ max (max #S #J₀) aleph0 :=
    mk_image_le.trans ((mk_le_mk_of_subset hsub).trans (mk_range_le.trans hdom))
  exact (mk_union_le _ _).trans (add_le_of_le hM hS h1)

end
end AEC

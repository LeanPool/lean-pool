/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.Infra67sChartSuborder

/-!
- result: Corollary 6.7 (realization into a larger level), arbitrary working scheme, placement step
- step: at sufficiently closed levels `ν < μ`, `A → B` (level `ν`) and `A → N` (level `μ`) have an
  amalgam at level `μ` over `A`
- excerpt: eventual.pdf p.43 (proof of Corollary 6.7) "Use the countable exhaustion in the
  preceding proof, with all source lists and testing thresholds below ν. Perform the compact
  placement in a chart of N. ... For component strongness, first place the source object at level µ
  by a presentation arrow." and eventual.pdf p.30 (after Definition 5.2) "In a chart for the large
  object, choose finite supports for the requested occurrences. Their union has size at most ν;
  enlarge it to a suborder of size ν and use the presentation arrow. If an already given small
  object is also to be included, put supports for all its occurrences into the request and use
  coherence."
- note: Interpretation (proof route), not a repair. The proof of Corollary 6.7 is split at
  "Saturation at µ therefore realizes their whole joint diagram back in the actual N"; this is the
  part before it, whose output is a level-`µ` object `Z` holding `B` and `N` compatibly over `A`
  (`infra_67s_realize_back` returns to `N`). The chart of `N` is handled as on p.30: a presentation
  suborder `G(S)`, `|S| = ν`, receives `A` (`infra_67s_chart_suborder`); Proposition 6.15 at the
  source level `ν` (`infra_67s_strip_embed`) amalgamates `B` and `G(S)` over `A` and keeps `G(S)`
  on its presentation arrow; the order amalgam `L` of the chart order and the strip order over `S`
  gives `Z = G(L)` with presentation arrows, which exist "including when the source and target
  levels differ" (Definition 5.2(2)). This is the scheme form of the single-model route of
  `exists_strong_embedding_into_larger`. The levels are the testing tail of
  `infra_72_testing_tail`, an eligible subclass of the Convention 5.3 class `T5`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Corollary 6.7, placement step (any scheme).** At sufficiently closed eligible levels
`ν < μ`, arrows `f : A → B` of level-`ν` objects and `i : A → N` into a level-`μ` object have an
amalgam `Z` at level `μ`: permitted `k : B → Z`, `c : N → Z` with `f ≫ k = i ≫ c`. -/
theorem infra_67s_amalgam_at_mu {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν μ, ν ∈ T → μ ∈ T → ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible), ν < μ →
      ∀ (A B : W.Object ν hν) (N : W.Object μ hμ)
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hν B))
        (i : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ N)),
        W.permitted (X := A) (Y := B) f → W.permitted (X := A) (Y := N) i →
        ∃ (Z : W.Object μ hμ) (k : SystemArrow K S (W.asSystem hν B) (W.asSystem hμ Z))
          (c : SystemArrow K S (W.asSystem hμ N) (W.asSystem hμ Z)),
          W.permitted (X := B) (Y := Z) k ∧ W.permitted (X := N) (Y := Z) c ∧
          f.comp k = i.comp c := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  refine ⟨tail.T, tail.subclass, ?_⟩
  intro ν μ hνT hμT hν hμ hνμ A B N f i hf hi
  have hμinf := W.eligible_infinite μ hμ
  have hνinf := W.eligible_infinite ν hν
  have hJ : #(lvlOrder μ) = μ := mk_lvlOrder hμinf
  -- "Perform the compact placement in a chart of N": the chart `N ≅ G(µ)` and a presentation
  -- suborder `G(S)`, `S ⊆ µ` of size `ν`, receiving `A` (eventual.pdf p.30, mixed downward)
  obtain ⟨Sₒ, _, _, _, hS, s, θ, sarr, a, hθ, hsarr, hsv, ha, hai⟩ :=
    infra_67s_chart_suborder hW tail.N hν hμ hνμ A N i hi
  let F := RetFiber ν
  have hJp : #(stripAppend Sₒ F) = ν := stripAppend_card hνinf hS
  let U := tail.N.pres hν Sₒ hS
  have h0 : #PEmpty.{u + 1} < ν := by rw [mk_eq_zero]; exact aleph0_pos.trans_le hνinf
  obtain ⟨φ, hφ, -⟩ := (W.diagram_iso U A _ _ h0).1 (W.diagram_empty U A)
  have hφp := W.structural_iso U A φ hφ
  -- amalgamation at the source level `ν` (Proposition 6.15 twice, as in Theorem 6.6)
  obtain ⟨l, hl, hlv⟩ := infra_67s_strip_embed hW tail hνT hν Sₒ hS hJp B (φ.comp f)
    (W.comp _ _ hφp hf)
  obtain ⟨r, hr, hrv⟩ := infra_67s_strip_embed hW tail hνT hν Sₒ hS hJp U (φ.comp a)
    (W.comp _ _ hφp ha)
  -- keep the suborder `G(S)` on its presentation arrow
  obtain ⟨g, hg, hgv⟩ := infra_67s_strip_embed hW tail hνT hν Sₒ hS hJp _ r hr
  -- the common order over `S` of the chart order and the strip order
  obtain ⟨L, _, _, ι₁, ι₂, hι, hLc⟩ := General.infra_615_order_amalgam s (stripInl Sₒ F)
  have hL : #L = μ := by
    refine le_antisymm (hLc.trans ?_) (hJ.symm.trans_le (mk_le_of_injective ι₁.injective))
    rw [hJ, hJp, add_eq_max hμinf, max_eq_left hνμ.le]
  have : Fact (IsPadded L) :=
    ⟨tail.N.adm_mono (lvlOrder μ) L (ret_padded _) ι₁ (hL.trans hJ.symm)⟩
  -- "Substitution of positions along an order embedding induces an arrow, including when the
  -- source and target levels differ" (Definition 5.2(2))
  obtain ⟨p₁, hp₁, hp₁v⟩ := tail.N.arrow hμ hμ (lvlOrder μ) L ι₁ hJ hL
  obtain ⟨p₂, hp₂, hp₂v⟩ := tail.N.arrow hν hμ (stripAppend Sₒ F) L ι₂ hJp hL
  refine ⟨tail.N.pres hμ L hL, l.comp (g.comp p₂), θ.comp p₁, W.comp _ _ hl (W.comp _ _ hg hp₂),
    W.comp _ _ (W.structural_iso _ _ θ hθ) hp₁, ?_⟩
  apply SystemArrow.ext
  intro v
  apply Language.Embedding.ext
  intro y
  obtain ⟨y', rfl⟩ := (W.isStructIso_bijective U A φ hφ v).surjective y
  obtain ⟨x, rfl⟩ := (tail.N.e hν Sₒ hS v).surjective y'
  obtain ⟨x', hx'⟩ := (tail.N.e hν Sₒ hS v).surjective (a.onVertex v (φ.onVertex v (tail.N.e hν
    Sₒ hS v x)))
  have hθi : θ.onVertex v (i.onVertex v (φ.onVertex v (tail.N.e hν Sₒ hS v x))) =
      sarr.onVertex v (a.onVertex v (φ.onVertex v (tail.N.e hν Sₒ hS v x))) := by
    have := congrArg (fun F => SystemArrow.onVertex F v (φ.onVertex v (tail.N.e hν Sₒ hS v x))) hai
    simpa [SystemArrow.comp] using this
  have hord : (W.template.onOrder ι₂).onVertex v ((W.template.onOrder (stripInl Sₒ F)).onVertex v
    x') =
      (W.template.onOrder ι₁).onVertex v ((W.template.onOrder s).onVertex v x') := by
    obtain ⟨t, rfl⟩ := tail.fs.realize_surjective v x'
    rw [tail.fs.realize_map, tail.fs.realize_map, tail.fs.realize_map, tail.fs.realize_map]
    congr 1
    congr 1
    funext k
    exact (hι (t.pos k)).symm
  change p₂.onVertex v (g.onVertex v (l.onVertex v (f.onVertex v (φ.onVertex v (tail.N.e hν Sₒ hS v
    x))))) =
    p₁.onVertex v (θ.onVertex v (i.onVertex v (φ.onVertex v (tail.N.e hν Sₒ hS v x))))
  have hl1 : l.onVertex v (f.onVertex v (φ.onVertex v (tail.N.e hν Sₒ hS v x))) =
      tail.N.e hν (stripAppend Sₒ F) hJp v
        ((W.template.onOrder (stripInl Sₒ F)).onVertex v x) := hlv v x
  have hr1 : r.onVertex v (a.onVertex v (φ.onVertex v (tail.N.e hν Sₒ hS v x))) =
      tail.N.e hν (stripAppend Sₒ F) hJp v
        ((W.template.onOrder (stripInl Sₒ F)).onVertex v x) := hrv v x
  have hg1 := hgv v x'
  rw [hl1, ← hr1, ← hx', hg1, hp₂v, hθi, ← hx', hsv, hp₁v, hord]

end
end AEC

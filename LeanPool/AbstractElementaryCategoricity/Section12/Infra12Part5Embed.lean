/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.TiledTesting

/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:293-300
- step: coordinatewise domination of valid vectors gives a colour-preserving order embedding of the
  configurations fixing the frozen data: embed the shorter ordinal interval into the longer one and
  the identity on each rational fibre.
- excerpt: aec.tex 4744 "If two valid vectors satisfy α_{i,u} ≤ β_{i,u} at every coordinate, embed
  the shorter ordinal interval into the longer one at each coordinate, and send each full rational
  fiber by the identity on its rational coordinate. Together with the identity on F, these maps
  give an order embedding of the two configurations, fixing the candidate supports and the old
  frozen data. Every old position stays in its tile"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; no hypothesis
  beyond the lemma's data.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_5_embed {lab : Type u} {arity : lab → ℕ} {σ : Cardinal.{u}} {m : ℕ}
    {F : CFrozen lab arity σ m} {v w : LowerSet ↥F.F.T × Fin m → Ordinal.{u}} (W : RLayout F v)
    (W' : RLayout F w) (hvw : ∀ c, v c ≤ w c) :
    ∃ (hI : W.I ↪o W'.I) (hL : W.L ↪o W'.L),
      (∀ i, hL (W.e i) = W'.e (hI i)) ∧ (∀ t, hL (W.ιT t) = W'.ιT t) ∧
        ∀ i, W'.κ (hI i) = W.κ i := by
  classical
  -- the components embed slot by slot
  have hψ : ∀ c col, Nonempty
      ({i : W.I // W.e i ∉ Set.range W.ιT ∧ OrderAmalgam.cut W.ιT (W.e i) = c ∧ W.κ i = col} ↪o
        {i : W'.I // W'.e i ∉ Set.range W'.ιT ∧ OrderAmalgam.cut W'.ιT (W'.e i) = c ∧
          W'.κ i = col}) := by
    intro c col
    obtain ⟨a⟩ := W.comp c col
    obtain ⟨b⟩ := W'.comp c col
    have hle : Ordinal.type (α := (v (c, col)).ToType) (· < ·) ≤
        Ordinal.type (α := (w (c, col)).ToType) (· < ·) := by
      rw [Ordinal.type_toType, Ordinal.type_toType]
      exact hvw (c, col)
    obtain ⟨n⟩ := Ordinal.type_le_iff.mp hle
    let n' : ((v (c, col)).ToType ×ₗ ULift.{u} ℚ) ↪o ((w (c, col)).ToType ×ₗ ULift.{u} ℚ) :=
      OrderEmbedding.ofStrictMono (fun x => toLex (n (ofLex x).1, (ofLex x).2)) (by
        intro x y hxy
        rcases Prod.Lex.lt_iff.mp hxy with h | ⟨h1, h2⟩
        · exact Prod.Lex.lt_iff.mpr (Or.inl (n.map_rel_iff.mpr h))
        · exact Prod.Lex.lt_iff.mpr (Or.inr ⟨congrArg n h1, h2⟩))
    exact ⟨(a.toOrderEmbedding.trans n').trans b.symm.toOrderEmbedding⟩
  let ψ := fun c col => Classical.choice (hψ c col)
  -- the map of the base orders
  have hIex : ∀ i : W.I, ∃ i' : W'.I,
      (∀ t, W.ιT t = W.e i → W'.e i' = W'.ιT t) ∧
      (∀ (h : W.e i ∉ Set.range W.ιT) (c : LowerSet ↥F.F.T) (col : Fin m)
        (hc : OrderAmalgam.cut W.ιT (W.e i) = c) (hcol : W.κ i = col),
        i' = (ψ c col ⟨i, h, hc, hcol⟩).val) ∧ W'.κ i' = W.κ i := by
    intro i
    by_cases h : W.e i ∈ Set.range W.ιT
    · obtain ⟨t, ht⟩ := h
      have hb : t ∈ F.F.base := (W.base_iff t).mp ⟨i, ht.symm⟩
      obtain ⟨i', hi'⟩ := (W'.base_iff t).mpr hb
      refine ⟨i', fun t' ht' => ?_, fun h' => absurd ⟨t, ht⟩ h', ?_⟩
      · rw [hi', W.ιT.injective (ht'.trans ht.symm)]
      · rw [W'.base_col i' t hb hi', W.base_col i t hb ht.symm]
    · refine ⟨(ψ _ _ ⟨i, h, rfl, rfl⟩).val, fun t ht => absurd ⟨t, ht⟩ h,
        fun h' c col hc hcol => ?_, (ψ _ _ ⟨i, h, rfl, rfl⟩).property.2.2⟩
      subst hc
      subst hcol
      rfl
  choose hI hI_T hI_N hI_κ using hIex
  have hI_N' : ∀ i, W.e i ∉ Set.range W.ιT → W'.e (hI i) ∉ Set.range W'.ιT ∧
      OrderAmalgam.cut W'.ιT (W'.e (hI i)) = OrderAmalgam.cut W.ιT (W.e i) := by
    intro i h
    rw [hI_N i h _ _ rfl rfl]
    exact ⟨(ψ _ _ ⟨i, h, rfl, rfl⟩).property.1, (ψ _ _ ⟨i, h, rfl, rfl⟩).property.2.1⟩
  -- the map of the joint orders
  have hLex : ∀ x : W.L, ∃ y : W'.L,
      (∀ t, W.ιT t = x → y = W'.ιT t) ∧ (∀ i, W.e i = x → y = W'.e (hI i)) := by
    intro x
    by_cases hx : x ∈ Set.range W.ιT
    · obtain ⟨t, rfl⟩ := hx
      refine ⟨W'.ιT t, fun t' ht' => by rw [W.ιT.injective ht'], fun i hi => ?_⟩
      exact (hI_T i t hi.symm).symm
    · obtain ⟨i, rfl⟩ := (W.cover x).resolve_left hx
      refine ⟨W'.e (hI i), fun t ht => absurd ⟨t, ht⟩ hx, fun i' hi' => ?_⟩
      rw [W.e.injective hi']
  choose hL hL_T hL_e using hLex
  have hLmono : StrictMono hL := by
    intro x y hxy
    by_cases hx : x ∈ Set.range W.ιT <;> by_cases hy : y ∈ Set.range W.ιT
    · obtain ⟨s, rfl⟩ := hx
      obtain ⟨t, rfl⟩ := hy
      rw [hL_T _ s rfl, hL_T _ t rfl]
      exact W'.ιT.lt_iff_lt.mpr (W.ιT.lt_iff_lt.mp hxy)
    · obtain ⟨s, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := (W.cover y).resolve_left hy
      rw [hL_T _ s rfl, hL_e _ j rfl]
      have hs : s ∈ OrderAmalgam.cut W.ιT (W.e j) := OrderAmalgam.mem_cut.mpr hxy
      rw [← (hI_N' j hy).2] at hs
      exact OrderAmalgam.mem_cut.mp hs
    · obtain ⟨i, rfl⟩ := (W.cover x).resolve_left hx
      obtain ⟨t, rfl⟩ := hy
      rw [hL_e _ i rfl, hL_T _ t rfl]
      have ht : t ∉ OrderAmalgam.cut W.ιT (W.e i) :=
        fun h => lt_asymm (OrderAmalgam.mem_cut.mp h) hxy
      rw [← (hI_N' i hx).2] at ht
      have hle : W'.e (hI i) ≤ W'.ιT t :=
        not_lt.mp fun h => ht (OrderAmalgam.mem_cut.mpr h)
      exact lt_of_le_of_ne hle fun heq => (hI_N' i hx).1 ⟨t, heq.symm⟩
    · obtain ⟨i, rfl⟩ := (W.cover x).resolve_left hx
      obtain ⟨j, rfl⟩ := (W.cover y).resolve_left hy
      rw [hL_e _ i rfl, hL_e _ j rfl]
      have hij : i < j := W.e.lt_iff_lt.mp hxy
      by_cases hc : OrderAmalgam.cut W.ιT (W.e i) = OrderAmalgam.cut W.ιT (W.e j)
      · by_cases hcol : W.κ i = W.κ j
        · rw [hI_N i hx _ _ rfl rfl, hI_N j hy _ _ hc.symm hcol.symm]
          refine W'.e.lt_iff_lt.mpr ?_
          exact (ψ (OrderAmalgam.cut W.ιT (W.e i)) (W.κ i)).lt_iff_lt.mpr
            (show (⟨i, hx, rfl, rfl⟩ : {x : W.I // W.e x ∉ Set.range W.ιT ∧
              OrderAmalgam.cut W.ιT (W.e x) = OrderAmalgam.cut W.ιT (W.e i) ∧
              W.κ x = W.κ i}) < ⟨j, hy, hc.symm, hcol.symm⟩ from hij)
        · have hκlt : W.κ i < W.κ j := lt_of_le_of_ne (W.κ_mono hij.le) hcol
          refine W'.e.lt_iff_lt.mpr ?_
          by_contra hge
          have hle := W'.κ_mono (not_lt.mp hge)
          rw [hI_κ, hI_κ] at hle
          exact absurd hκlt (not_lt.mpr hle)
      · have hle : OrderAmalgam.cut W.ιT (W.e i) ≤ OrderAmalgam.cut W.ιT (W.e j) :=
          OrderAmalgam.cut_mono W.ιT hxy.le
        have hex : ∃ t, t ∈ OrderAmalgam.cut W.ιT (W.e j) ∧
            t ∉ OrderAmalgam.cut W.ιT (W.e i) := by
          by_contra hne
          push Not at hne
          exact hc (le_antisymm hle fun t ht => hne t ht)
        obtain ⟨t, htj, hti⟩ := hex
        rw [← (hI_N' i hx).2] at hti
        rw [← (hI_N' j hy).2] at htj
        exact lt_of_le_of_lt (not_lt.mp fun h => hti (OrderAmalgam.mem_cut.mpr h))
          (OrderAmalgam.mem_cut.mp htj)
  have hcomm : ∀ i, hL (W.e i) = W'.e (hI i) := fun i => hL_e _ i rfl
  have hImono : StrictMono hI := by
    intro i j hij
    refine W'.e.lt_iff_lt.mp ?_
    rw [← hcomm, ← hcomm]
    exact hLmono (W.e.lt_iff_lt.mpr hij)
  exact ⟨OrderEmbedding.ofStrictMono hI hImono, OrderEmbedding.ofStrictMono hL hLmono,
    fun i => hcomm i, fun t => hL_T _ t rfl, fun i => hI_κ i⟩

end
end AEC

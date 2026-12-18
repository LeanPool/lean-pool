/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StDefs

/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:308-309
- step: Let B be a pointed model at a sufficiently closed level much larger than λ₀.
- excerpt: Let B be a pointed model at a sufficiently closed level much larger than $λ_{0}$. (Read
  as the closure tail of the single-model bounds inside the eligible subclass of Proposition 10.6,
  Convention 5.3.)
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **The closure tail is closed under countable suprema** (Convention 5.3, aec.tex 2130: the
refined subclass of a fixed eligible subclass is again closed under suprema of strictly increasing
countable sequences). Every condition defining `General.closureTail` is a strict closure bound
below the level, a membership in the countably sup-closed `T5`, or a lower bound, and each passes
to the supremum. -/
theorem infra_10_7_closureTail_sup {K : AbstractElementaryClass.{u}} (P : SingleModelData K)
    {T5 : Set Cardinal.{u}} (hT5 : CountablySupClosed T5) :
    CountablySupClosed {μ | μ ∈ General.closureTail P T5 ∧ ℵ₀ < μ} where
  sup f hf hstrict := by
    set μ := sSup (Set.range f) with hμ
    have hle : ∀ n, f n ≤ μ := fun n => le_csSup bddAbove_of_small (Set.mem_range_self n)
    have hlt : ∀ n, f n < μ := fun n => (hstrict (Nat.lt_succ_self n)).trans_le (hle (n + 1))
    have hbelow : ∀ x, x < μ → ∃ n, x < f n := by
      intro x hx
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
        (lt_csSup_iff bddAbove_of_small (Set.range_nonempty f)).1 hx
      exact ⟨n, hn⟩
    have hmono : Monotone f := hstrict.monotone
    have hT : ∀ n, f n ∈ General.closureTail P T5 := fun n => (hf n).1
    have hω : ∀ n, ℵ₀ < f n := fun n => (hf n).2
    -- each term is an eligible single-model level
    have hel : ∀ n, f n ∈ P.eligible := fun n =>
      ((hT n).2.1 ℵ₀ le_rfl (hω n)).1.1
    -- a common index above two smaller cardinals
    have htwo : ∀ x y, x < μ → y < μ → ∃ n, x < f n ∧ y < f n := by
      intro x y hx hy
      obtain ⟨n, hn⟩ := hbelow x hx
      obtain ⟨m, hm⟩ := hbelow y hy
      exact ⟨max n m, hn.trans_le (hmono (le_max_left _ _)),
        hm.trans_le (hmono (le_max_right _ _))⟩
    have hω0 : ℵ₀ < μ := (hω 0).trans_le (hle 0)
    have hμeq : μ = ⨆ n, f n := by
      apply le_antisymm
      · exact csSup_le (Set.range_nonempty f) fun x hx => by
          obtain ⟨n, rfl⟩ := hx
          exact le_ciSup (f := f) bddAbove_of_small n
      · exact ciSup_le fun n => hle n
    have hcof : Ordinal.cof μ.ord = ℵ₀ := by
      have hord : μ.ord = ⨆ n, (f n).ord := by rw [hμeq, Ordinal.iSup_ord]
      rw [hord]
      exact cof_iSup_nat_of_strictMono (fun n => (f n).ord)
        (fun i j hij => Cardinal.ord_lt_ord.mpr (hstrict hij))
    have hμel : μ ∈ P.eligible := by
      refine ⟨⟨⟨hω0.le, ⟨(aleph0_pos.trans hω0).ne', fun x hx => ?_⟩, hcof⟩, ?_⟩,
        (hel 0).2.trans_le (hle 0)⟩
      · obtain ⟨n, hn⟩ := hbelow x hx
        exact ((hel n).1.working.strongLimit.isStrongPrelimit hn).trans_le (hle n)
      · intro v hv
        refine ⟨fun θ hθ hθμ => ?_⟩
        obtain ⟨n, hn⟩ := hbelow θ hθμ
        exact (((hel n).1.closed v hv).below θ hθ hn).trans_le (hle n)
    refine ⟨⟨hT5.sup f (fun n => (hT n).1) hstrict, fun σ hσ hσμ => ?_, fun θ hθ => ?_⟩, hω0⟩
    · obtain ⟨n, hn⟩ := hbelow σ hσμ
      have htn := (hT n).2.1 σ hσ hn
      refine ⟨⟨hμel, fun β₀ hβ₀ => ?_⟩, htn.2.trans (hle n)⟩
      obtain ⟨m, hσm, hβm⟩ := htwo σ β₀ hσμ hβ₀
      exact (((hT m).2.1 σ hσ hσm).1.2 β₀ hβm).trans_le (hle m)
    · obtain ⟨n, hn⟩ := hbelow θ hθ
      exact ⟨f n, (hT n).1, hn, hlt n⟩

/-- The sufficiently closed levels of Proposition 10.7: an unbounded class of eligible levels of
the pointed scheme, each a closed single-model level above `λ₀`. -/
theorem infra_10_7_st_tail (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (_hD : D.ProductAxioms) (_hD0 : D.LamClosed) (_hls0 : ls K ≤ D.lam0)
    (W : WorkingScheme K oneVertexShape.{u}) (hlev : ∀ μ ∈ W.eligible, D.lam0 < μ)
    (hT5 : ∃ T5 : Set Cardinal.{u}, EligibleSubclass W.eligible T5) :
    ∃ T : Set Cardinal.{u}, StrongTail W.eligible T ∧ CountablySupClosed T ∧
      ∀ μ ∈ T, ClosedLevel K (singleModelDataOfCategorical K).E (singleModelDataOfCategorical
        K).D (singleModelDataOfCategorical K).g μ ∧ D.lam0 < μ := by
  obtain ⟨T5, hT5⟩ := hT5
  refine ⟨{μ | μ ∈ General.closureTail (singleModelDataOfCategorical K) T5 ∧ ℵ₀ < μ},
    ⟨⟨fun μ hμ => hT5.1 hμ.1.1, fun κ => ?_⟩, fun κ => ?_⟩,
    infra_10_7_closureTail_sup _ hT5.2.2,
    fun μ hμ => ⟨closedLevel_of_closureTail hμ.1 hμ.2, hlev μ (hT5.1 hμ.1.1)⟩⟩
  · obtain ⟨μ, hκ, hcl, h0, -⟩ :=
      general_closedTail_under (singleModelDataOfCategorical K) T5 hT5.2.1 hT5.2.2 id κ
    exact ⟨μ, hκ, hcl, h0⟩
  · -- closure under `σ ↦ 2^σ` makes the closure point a strong limit
    obtain ⟨μ, hκ, hcl, h0, hpow⟩ :=
      general_closedTail_under (singleModelDataOfCategorical K) T5 hT5.2.1 hT5.2.2
        (fun σ => (2 : Cardinal.{u}) ^ σ) κ
    refine ⟨μ, hκ, ⟨hcl, h0⟩, ⟨(aleph0_pos.trans h0).ne', fun x hx => ?_⟩⟩
    by_cases hxω : ℵ₀ ≤ x
    · exact hpow x hxω hx
    · obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.mp (not_le.mp hxω)
      have : (2 : Cardinal.{u}) ^ (m : Cardinal.{u}) < ℵ₀ := by
        exact Cardinal.power_lt_aleph0 (Cardinal.natCast_lt_aleph0 (n :=
          2)) (Cardinal.natCast_lt_aleph0 (n := m))
      exact this.trans h0

end
end AEC

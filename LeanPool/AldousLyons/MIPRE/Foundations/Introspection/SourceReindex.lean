/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module
public import LeanPool.AldousLyons.MIPRE.Foundations.Introspection.HonestCore
public import LeanPool.AldousLyons.MIPRE.Foundations.CL.Downsize
public import LeanPool.AldousLyons.MIPRE.Foundations.GameTransport

/-! # Source-game transport along a concrete coordinate bijection

The value comparison is stated in a value model (Phase 4 of `planning/mipco-track.md`): the
reindexed source game is related to the original one by the coordinate bijection on the
questions, so the two have the same value in every value model (`quantumValue_eq`, through
`ValueModel.eq_of_equiv`); the quantum-value statement is its instance at `ValueModel.tensor`.
-/

@[expose] public section

noncomputable section
namespace MIPRE.Introspection.SourceReindex
open Finset CL

section Reindex

variable {F ι κ A : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] [DecidableEq A] {ℓ : ℕ}
  (e : ι ≃ κ) (L : Bool → CLFun F ι ℓ)
  (D : (ι → F) → (ι → F) → A → A → Bool)

/-- Transport both source question functions along the coordinate equivalence. -/
def family (w : Bool) : CLFun F κ ℓ := (L w).reindex e
/-- Translate the reindexed register questions back before evaluating the original decision
predicate. -/
def decider (x y : κ → F) : A → A → Bool :=
  D ((reindexEquiv e).symm x) ((reindexEquiv e).symm y)

omit [DecidableEq F] [Fintype F] in
theorem exactlyOn (hL : ∀ w, (L w).ExactlyOn univ) (w : Bool) :
    (family e L w).ExactlyOn univ := by
  simpa only [family, Finset.map_univ_equiv] using (hL w).reindex e

omit [DecidableEq A] [DecidableEq F] in
theorem game_mu (x y : κ → F) :
    (Honest.sourceGame (family e L) (decider e D)).μ x y =
      (Honest.sourceGame L D).μ ((reindexEquiv e).symm x) ((reindexEquiv e).symm y) := by
  classical
  change SampledGame.dist _ _ _ _ = SampledGame.dist _ _ _ _
  unfold SampledGame.dist
  rw [← Fintype.card_congr (reindexEquiv (F := F) e).toEquiv]
  congr 1
  refine Fintype.sum_equiv (reindexEquiv e).symm.toEquiv _ _ fun z => ?_
  simp only [family, CLFun.eval_reindex', Prod.mk.injEq, LinearEquiv.coe_toEquiv]
  simp only [LinearEquiv.eq_symm_apply]

/-- Relabel the synchronous strategy on the reindexed question space. -/
abbrev strategy (R : SyncStrategy (Honest.sourceGame L D).doubled) :
    SyncStrategy (Honest.sourceGame (family e L) (decider e D)).doubled :=
  R.relabel _ ((Equiv.refl Bool).prodCongr (reindexEquiv e).symm.toEquiv) (.refl _)

omit [DecidableEq F] in
theorem strategy_isPCC (R : SyncStrategy (Honest.sourceGame L D).doubled) (hR : R.IsPCC) :
    (strategy e L D R).IsPCC := by
  classical
  apply SyncStrategy.isPCC_relabel hR
  intro x y
  simp only [Game.doubled_μ, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, game_mu,
    LinearEquiv.coe_toEquiv]

omit [DecidableEq F] in
theorem strategy_value (R : SyncStrategy (Honest.sourceGame L D).doubled) :
    (strategy e L D R).value = R.value := by
  classical
  apply R.value_relabel _ ((Equiv.refl Bool).prodCongr (reindexEquiv e).symm.toEquiv) (.refl _)
  · intro x y
    simp only [Game.doubled_μ, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, game_mu,
      LinearEquiv.coe_toEquiv]
  · intro x y a b
    rfl

omit [DecidableEq F] in
@[simp] theorem strategy_dimension (R : SyncStrategy (Honest.sourceGame L D).doubled) :
    (strategy e L D R).d = R.d := rfl

end Reindex

section Value

variable {F ι κ A : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] [DecidableEq A] {ℓ : ℕ}
  (ω : ValueModel) (e : ι ≃ κ) (L : Bool → CLFun F ι ℓ)
  (D : (ι → F) → (ι → F) → A → A → Bool)

omit [DecidableEq A] [DecidableEq F] in
/-- The reindexed source game has the value of the original one, in every value model: the
coordinate bijection carries its question law and decision predicate onto the original ones. -/
theorem quantumValue_eq :
    ω.val (Honest.sourceGame (family e L) (decider e D)) = ω.val (Honest.sourceGame L D) := by
  classical
  exact ω.eq_of_equiv _ _ (reindexEquiv e).symm.toEquiv (reindexEquiv e).symm.toEquiv
    (.refl _) (.refl _) (game_mu e L D) (fun _ _ _ _ => rfl)

end Value

end MIPRE.Introspection.SourceReindex
end

end

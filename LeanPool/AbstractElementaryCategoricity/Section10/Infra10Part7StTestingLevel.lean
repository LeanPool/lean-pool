/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StDefs
public import LeanPool.AbstractElementaryCategoricity.Section4.BoundedDiagramLift
public import LeanPool.AbstractElementaryCategoricity.Section4.ClosedLevelTypes

/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:369-377
- step: Bounded testing makes their full types equal.
- note: the level-µ case of `infra_10_7_st_testing`: when both hosts have the size µ of the base,
  agreement of the joint diagrams with every test of the uniform comparison size g(ℵ₀)+LS(K) (read
  below λ₀) gives an amalgam over B identifying the lists. Diagram equality is moved to every
  test size below µ by `StableDiagram.same_relevel` (Prop 4.2), then Theorem 4.11(2)
  (`ClosedLevel.exists_tuple_amalgam`) applies.
- excerpt: Since $ D^{K}$ (x, Z) \(= D^{K} (x_{j},\) Z), the two candidate types over B agree on
  every test of the uniform comparison size. Bounded testing makes their full types equal. This
  proves the converse.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_7_st_testing_level (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) :
    ∀ (μ : Cardinal.{u}), ClosedLevel K (singleModelDataOfCategorical K).E
      (singleModelDataOfCategorical K).D (singleModelDataOfCategorical K).g μ →
    ∀ (B N N₀ : Model K.τ), Model.card B = μ → Model.card N = μ → Model.card N₀ = μ →
    K.Mem B → ∀ (g : Language.Embedding K.τ B.carrier N.carrier)
      (g₀ : Language.Embedding K.τ B.carrier N₀.carrier),
      K.Mem N → K.Mem N₀ → K.Strong g → K.Strong g₀ →
      ∀ (n : ℕ) (xs : Fin n → N.carrier) (ys : Fin n → N₀.carrier),
        (∀ (β : Type u), #β ≤ (singleModelDataOfCategorical K).g aleph0 + ls K → ∀ Z : β →
          B.carrier,
          JointAgree (singleModelDataOfCategorical K).D D.lam0 xs ys (g ∘ Z) (g₀ ∘ Z)) →
        ∃ (N' : Model K.τ) (h : Language.Embedding K.τ N.carrier N'.carrier)
          (h₀ : Language.Embedding K.τ N₀.carrier N'.carrier),
          K.Mem N' ∧ K.Strong h ∧ K.Strong h₀ ∧ Model.card N' = μ ∧ (∀ x, h (g x) = h₀ (g₀ x)) ∧
          ∀ i, h (xs i) = h₀ (ys i) := by
  classical
  intro μ hμ B N N₀ hBc hNc hN₀c hB g g₀ hN hN₀ hg hg₀ n xs ys htest
  set SM := singleModelDataOfCategorical K
  set σ₀ := SM.g aleph0 + ls K
  have hls : aleph0 ≤ ls K := (isLSBound_ls K).1
  have hσ₀inf : aleph0 ≤ σ₀ := hls.trans le_add_self
  have hσ₀l : σ₀ < D.lam0 :=
    Cardinal.add_lt_of_lt (hD0.1.le) (hD0.closedLevel.g_lt le_rfl hD0.1) hD0.closedLevel.ls_lt
  have hσ₀μ : σ₀ < μ :=
    Cardinal.add_lt_of_lt hμ.inf (hμ.g_lt le_rfl hμ.aleph0_lt) hμ.ls_lt
  have hα : #(ULift.{u} (Fin n)) ≤ aleph0 := Cardinal.mk_le_aleph0
  obtain ⟨P, h, h₀, hP, hh, hh₀, hPc, hcomm, hd⟩ := hμ.exists_tuple_amalgam le_rfl hμ.aleph0_lt hα
    B N N₀ g g₀ (fun i => xs i.down) (fun i => ys i.down) hB hN hN₀ hg hg₀ hBc hNc hN₀c
    (by
      intro β hβ ρ hρ hρμ p hjoint h₁ h₂
      have hj0 : #(Fin n ⊕ β) ≤ σ₀ := by
        rw [Cardinal.mk_sum, Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero]
        exact Cardinal.add_le_of_le hσ₀inf (Cardinal.natCast_lt_aleph0.le.trans hσ₀inf) hβ
      have hNt : ∀ τ, aleph0 ≤ τ → τ < μ → SM.D.t τ ≤ Model.card N :=
        fun τ h0 h1 => hNc ▸ (hμ.t_lt h0 h1).le
      have hN₀t : ∀ τ, aleph0 ≤ τ → τ < μ → SM.D.t τ ≤ Model.card N₀ :=
        fun τ h0 h1 => hN₀c ▸ (hμ.t_lt h0 h1).le
      have hs := htest β hβ p σ₀ hσ₀inf hσ₀l hj0 hN hN₀ (hNt _ hσ₀inf hσ₀μ) (hN₀t _ hσ₀inf hσ₀μ)
      have hσ' : max σ₀ ρ < μ := max_lt hσ₀μ hρμ
      have hr := SM.D.same_relevel hj0 hσ₀inf hρ (le_max_left _ _) (le_max_right _ _)
        (le_add_self.trans (le_max_left _ _)) hN hN₀ (hNt _ hσ₀inf hσ₀μ)
        (hN₀t _ hσ₀inf hσ₀μ) (hNt _ (hσ₀inf.trans (le_max_left _ _)) hσ')
        (hN₀t _ (hσ₀inf.trans (le_max_left _ _)) hσ') h₁ h₂ _ _ hs hjoint
        (Sum.map ULift.down id)
      convert hr using 2 <;> (rename_i c; cases c <;> rfl))
  exact ⟨P, h, h₀, hP, hh, hh₀, hPc, hcomm, fun i => hd ⟨i⟩⟩

end
end AEC

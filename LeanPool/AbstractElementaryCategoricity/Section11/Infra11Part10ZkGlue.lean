/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Results

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types), zero axes, gluing the two amalgams
- source: source/openai-tex/build/sections/11-geometric-systems.tex:601-603
- step: an amalgam or type identification over that base already fixes the point
- excerpt: Types in the pointed scheme over a whole pointed base are the underlying K-types: an
  amalgam or type identification over that base already fixes the point.
- reading: the two roots are each amalgamated with the known product `N₀`; cutting both
  amalgams down to size `μ` and amalgamating over `N₀` at the closed level `μ` (no amalgamation
  is assumed elsewhere, aec.tex 457) gives one K-amalgam of the roots identifying both images.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_10_zk_glue (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (μ : Cardinal.{u}) (hμ : LamClosedLevel K μ) (hls : ls K ≤ μ)
    (N₀ Y0 Y1 N0' N1' : Model K.τ)
    (h0 : Language.Embedding K.τ Y0.carrier N0'.carrier)
    (k0 : Language.Embedding K.τ N₀.carrier N0'.carrier)
    (h1 : Language.Embedding K.τ Y1.carrier N1'.carrier)
    (k1 : Language.Embedding K.τ N₀.carrier N1'.carrier) :
    K.Mem N₀ → K.Mem Y0 → K.Mem Y1 → K.Mem N0' → K.Mem N1' →
    K.Strong h0 → K.Strong k0 → K.Strong h1 → K.Strong k1 →
    Model.card N₀ = μ → Model.card Y0 = μ → Model.card Y1 = μ →
    ∃ (N : Model K.τ) (m0 : Language.Embedding K.τ Y0.carrier N.carrier)
      (m1 : Language.Embedding K.τ Y1.carrier N.carrier)
      (c : Language.Embedding K.τ N₀.carrier N.carrier),
      K.Mem N ∧ K.Strong m0 ∧ K.Strong m1 ∧
      (∀ y z, h0 y = k0 z → m0 y = c z) ∧ (∀ y z, h1 y = k1 z → m1 y = c z) := by
  intro hN₀ hY0 hY1 hN0' hN1' hh0 hk0 hh1 hk1 hc₀ hcY0 hcY1
  have hμ0 : ℵ₀ ≤ μ := hμ.1.le
  have hull : ∀ (Y N' : Model K.τ) (h : Language.Embedding K.τ Y.carrier N'.carrier)
      (k : Language.Embedding K.τ N₀.carrier N'.carrier), K.Mem N' → K.Strong h → K.Strong k →
      Model.card Y = μ →
      ∃ (S : Model K.τ) (s : Language.Embedding K.τ S.carrier N'.carrier)
        (h' : Language.Embedding K.τ Y.carrier S.carrier)
        (k' : Language.Embedding K.τ N₀.carrier S.carrier),
        K.Mem S ∧ K.Strong h' ∧ K.Strong k' ∧ Model.card S = μ ∧
        (∀ y, s (h' y) = h y) ∧ (∀ z, s (k' z) = k z) ∧ Function.Injective s := by
    intro Y N' h k hN' hh hk hcY
    have hle : μ ≤ Model.card N' := by
      rw [← hcY]; exact Cardinal.mk_le_of_injective h.injective
    have hA : #(Set.range h ∪ Set.range k : Set N'.carrier) ≤ μ := by
      refine (Cardinal.mk_union_le _ _).trans ?_
      have h1 : #(Set.range h) ≤ μ := hcY ▸ Cardinal.mk_range_le
      have h2 : #(Set.range k) ≤ μ := hc₀ ▸ Cardinal.mk_range_le
      calc #(Set.range h) + #(Set.range k) ≤ μ + μ := add_le_add h1 h2
        _ = μ := Cardinal.add_eq_self hμ0
    obtain ⟨S, s, hS, hs, hcS, hsA⟩ := exists_strong_hull_exact_card K μ hls hμ0 N' hN' hle _ hA
    have ih : ∀ y, ∃ x, s x = h y := fun y => hsA _ (Or.inl ⟨y, rfl⟩)
    have ik : ∀ z, ∃ x, s x = k z := fun z => hsA _ (Or.inr ⟨z, rfl⟩)
    exact ⟨S, s, factorEmbedding h s ih, factorEmbedding k s ik, hS,
      strongFactorEmbedding h s hh hs ih, strongFactorEmbedding k s hk hs ik, hcS,
      fun y => congrArg (fun e => e y) (factorEmbedding_comp h s ih),
      fun z => congrArg (fun e => e z) (factorEmbedding_comp k s ik), s.injective⟩
  obtain ⟨S0, s0, h0', k0', hS0, hh0', hk0', hcS0, hs0h, hs0k, hs0i⟩ :=
    hull Y0 N0' h0 k0 hN0' hh0 hk0 hcY0
  obtain ⟨S1, s1, h1', k1', hS1, hh1', hk1', hcS1, hs1h, hs1k, hs1i⟩ :=
    hull Y1 N1' h1 k1 hN1' hh1 hk1 hcY1
  obtain ⟨P, g0, g1, hP, hg0, hg1, -, hcomm⟩ := ClosedLevel.amalgamation hμ.closedLevel N₀ S0 S1
    k0' k1' hN₀ hS0 hS1 hk0' hk1' hc₀ hcS0 hcS1
  refine ⟨P, g0.comp h0', g1.comp h1', g0.comp k0', hP, K.strong_trans _ _ hh0' hg0,
    K.strong_trans _ _ hh1' hg1, fun y z hyz => ?_, fun y z hyz => ?_⟩
  · have : h0' y = k0' z := hs0i (by rw [hs0h, hs0k, hyz])
    simp only [Language.Embedding.comp_apply, this]
  · have : h1' y = k1' z := hs1i (by rw [hs1h, hs1k, hyz])
    simp only [Language.Embedding.comp_apply, this, hcomm]

end
end AEC

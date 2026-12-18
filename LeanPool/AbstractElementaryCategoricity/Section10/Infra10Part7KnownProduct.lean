/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part6PB

/-!
- result: Proposition 10.7 (Change of base for the geometry)
- source: source/openai-tex/build/sections/10-geometry.tex:322-338
- step: A product can be witnessed by successive free realizations in models containing all
  preceding entries.
- excerpt: Proof. A product can be witnessed by successive free realizations in models containing
  all preceding entries. Each realization is outside that model by Lemma 10.1. ... A known product
  of the $ p^{B} $ has this same joint diagram with Z: products of free lifts are free lifts of
  products, and one may restrict the resulting type to $ M_{0} $ together with Z.

A known product of `n` copies of `p^B` over a large pointed `B`: successive free realizations
`ys_0, …, ys_{n-1}` in one extension `N₀`, each realizing `p₀` and outside a strong submodel of
`N₀` containing `B` and the preceding entries (Proposition 10.6: `p^B` exists, as the mixed free
extension of `p₀`; Lemma 10.1 keeps it nonalgebraic).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

private theorem realizes_map {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (hD : D.ProductAxioms) (M N : Model K.τ)
    (f : Language.Embedding K.τ D.M0.carrier M.carrier)
    (g : Language.Embedding K.τ M.carrier N.carrier)
    (hM : K.Mem M) (hN : K.Mem N) (hf : K.Strong f) (hg : K.Strong g) {x : M.carrier}
    (hx : D.realizes M f x) : D.realizes N (g.comp f) (g x) := by
  have h := (hD.map_strong M N f g [x] hM hN hf hg).mp ((D.singleton M f x).mpr hx)
  simpa [D.singleton] using h

/-- Successive nonalgebraic free realizations over an actual pointed model. The construction
of `p^B` works at the specified closed level without choosing a fixed-diagram scheme. -/
theorem infra_10_7_known_product_at (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed)
    (μ : Cardinal.{u}) (hμ : LamClosedLevel K μ) (hlμ : D.lam0 < μ) :
    ∀ (n : ℕ) (B : PointedModel K D), K.Mem B.M → Model.card B.M = μ →
      ∃ (N₀ : Model K.τ)
        (g₀ : Language.Embedding K.τ B.M.carrier N₀.carrier)
        (ys : List N₀.carrier),
        K.Mem N₀ ∧ K.Strong g₀ ∧ Model.card N₀ = μ ∧ ys.length = n ∧
        (∀ y ∈ ys, D.realizes N₀ (g₀.comp B.copy) y) ∧
        ∀ i : Fin ys.length,
          ∃ (M' : Model K.τ) (k : Language.Embedding K.τ M'.carrier N₀.carrier)
            (b : Language.Embedding K.τ B.M.carrier M'.carrier),
            K.Mem M' ∧ K.Strong k ∧ K.Strong b ∧ (∀ x, k (b x) = g₀ x) ∧
            (∀ j : Fin ys.length, j < i → ∃ y, k y = ys.get j) ∧
            ∀ y, k y ≠ ys.get i := by
  intro n
  induction n with
  | zero =>
    intro B hB hBc
    refine ⟨B.M, Language.Embedding.refl K.τ _, [], hB, K.strong_refl _ hB, hBc,
      rfl, by simp, ?_⟩
    intro i
    exact absurd i.isLt (by simp)
  | succ n ih =>
    intro B hB hBc
    obtain ⟨H, g, y0, hH, hg, hHc, hout0, hy0⟩ :=
      infra_10_6_pB_seed K D hD hD0 μ hμ hlμ B.M B.copy hB B.copy_strong hBc
    let B' : PointedModel K D :=
      ⟨H, g.comp B.copy, K.strong_trans _ _ B.copy_strong hg,
        D.Delta_strong B.M H B.copy g hB hH hg B.hasDiagram⟩
    obtain ⟨N₀, g₁, ys', hN₀, hg₁, hcN₀, hlen, hreal, hwit⟩ := ih B' hH hHc
    refine ⟨N₀, g₁.comp g, g₁ y0 :: ys', hN₀,
      K.strong_trans _ _ hg hg₁, hcN₀, by simp [hlen], ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · have := realizes_map D hD H N₀ _ g₁ hH hN₀
          (K.strong_trans _ _ B.copy_strong hg) hg₁ hy0
        simpa [Language.Embedding.comp_assoc] using this
      · have := hreal y hy
        simpa only [B', Language.Embedding.comp_assoc] using this
    · rintro ⟨_ | j, hj⟩
      · refine ⟨B.M, g₁.comp g, Language.Embedding.refl K.τ _, hB,
          K.strong_trans _ _ hg hg₁, K.strong_refl _ hB, fun x => rfl, ?_, ?_⟩
        · rintro ⟨j, hj'⟩ hlt
          exact absurd hlt (Nat.not_lt_zero _)
        · intro y hy
          exact hout0 y (g₁.injective (by simpa using hy))
      · have hj' : j < ys'.length := by simpa using hj
        obtain ⟨M', k, b₁, hM', hk, hb₁, hkb, hprev, hout⟩ := hwit ⟨j, hj'⟩
        refine ⟨M', k, b₁.comp g, hM', hk,
          K.strong_trans _ _ hg hb₁, fun x => by simp [hkb], ?_, ?_⟩
        · rintro ⟨_ | j', hj''⟩ hlt
          · exact ⟨b₁ y0, by simpa using hkb y0⟩
          · have hlt' : j' < j := by
              have : j' + 1 < j + 1 := hlt
              omega
            obtain ⟨y, hy⟩ := hprev ⟨j', by simpa using hj''⟩ hlt'
            exact ⟨y, by simpa using hy⟩
        · intro y hy
          exact hout y (by simpa using hy)

theorem infra_10_7_known_product (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (_hls0 : ls K ≤ D.lam0)
    (W : WorkingScheme K oneVertexShape.{u}) (_hW : IsWorkingPackage W)
    (hlev : ∀ μ ∈ W.eligible, D.lam0 < μ)
    (_hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (C : PointedCopies D W) (hPS : C.IsPointedScheme) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      ∀ (T : Set Cardinal.{u}) (B : PointedModel K D), C.IsLargeObject T lam B → K.Mem B.M →
        ∀ n : ℕ,
        ∃ (N₀ : Model K.τ) (g₀ : Language.Embedding K.τ B.M.carrier N₀.carrier)
          (ys : List N₀.carrier),
          K.Mem N₀ ∧ K.Strong g₀ ∧ Model.card N₀ = Model.card B.M ∧ ys.length = n ∧
          (∀ y ∈ ys, D.realizes N₀ (g₀.comp B.copy) y) ∧
          ∀ i : Fin ys.length,
            ∃ (M' : Model K.τ) (k : Language.Embedding K.τ M'.carrier N₀.carrier)
              (b : Language.Embedding K.τ B.M.carrier M'.carrier),
              K.Mem M' ∧ K.Strong k ∧ K.Strong b ∧ (∀ x, k (b x) = g₀ x) ∧
              (∀ j : Fin ys.length, j < i → ∃ y, k y = ys.get j) ∧
              ∀ y, k y ≠ ys.get i := by
  refine ⟨2 ^ D.lam0, Cardinal.cantor _, ?_⟩
  intro T B hBW hB n
  obtain ⟨μ, hμ, -, -, hBc⟩ := hBW.card_eq
  obtain ⟨N₀, g₀, ys, h1, h2, h3, h4⟩ :=
    infra_10_7_known_product_at K D hD hD0 μ (hPS.1 μ hμ) (hlev μ hμ) n B hB hBc
  exact ⟨N₀, g₀, ys, h1, h2, h3.trans hBc.symm, h4⟩

end
end AEC

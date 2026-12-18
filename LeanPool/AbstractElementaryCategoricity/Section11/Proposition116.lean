/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part6Template
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part6Presents
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part6Rank
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part6Arrows
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part6Rich
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part6Strips

/-!
# Proposition 11.6 (Tiled presentations)

aec.tex 4388–4422. The statement and its clauses are in `Proposition116Clauses.lean`; the
definitions in `TiledOrders.lean`, `TiledEmbedding.lean`, `PointedOrderTemplate.lean`,
`TiledPresentation.lean`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_6_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ T : PointedOrderTemplate D, ∃ μ0 : Cardinal.{u},
      (∀ μ, μ0 ≤ μ → ℵ₀ ≤ μ →
        Prop116Presents T n L μ ∧ Prop116Rank T n L μ ∧ Prop116Rich T n L μ ∧
          Prop116Strips μ) ∧
      ∀ μ ν, μ0 ≤ μ → ℵ₀ ≤ μ → μ0 ≤ ν → ℵ₀ ≤ ν → Prop116Arrows T n L μ ν := by
  obtain ⟨T⟩ := infra_11_6_template K D hD hD0
  obtain ⟨a, ha⟩ := infra_11_6_presents K D hD hD0 hls0 hL T
  obtain ⟨b, hb⟩ := infra_11_6_rank K D hD hD0 hls0 hL T
  obtain ⟨c, hc⟩ := infra_11_6_arrows K D hD hls0 hL T
  obtain ⟨e, he⟩ := infra_11_6_rich K D hD hD0 hls0 hL T
  refine ⟨T, a ⊔ b ⊔ c ⊔ e, fun μ hμ h0 => ?_, fun μ ν hμ h0 hν h1 => ?_⟩
  · simp only [sup_le_iff] at hμ
    exact ⟨ha μ hμ.1.1.1 h0, hb μ hμ.1.1.2 h0, he μ hμ.2 h0, infra_11_6_strips μ h0⟩
  · simp only [sup_le_iff] at hμ hν
    exact hc μ ν hμ.1.2 h0 hν.1.2 h1

/-- **Proposition 11.6** (Tiled presentations), aec.tex 4388: "Let L be admissible and let µ be
sufficiently large for the pointed pregeometry and the no-proper-pair conclusion. The order template
E gives a presentation in G_L as follows. Choose a fixed initial order carrying the whole
enumeration of M_0. For each active label t, choose a tile T_t, preceded by a buffer B_t, and
concatenate these finitely many pairs after the initial order, in any fixed order. Every tile and
buffer is a dense linear order without endpoints of size µ. In vertex s retain the initial order,
all buffers, and just the tiles with labels t ⊆ s. These presentations have the following
properties. 1. Each active relative piece has rank µ. 2. Order embeddings of the corresponding
tiles and buffers, fixing the initial pointed data, induce arrows, including between different
eligible levels. 3. A presentation has an extension by an arrow gaining µ independent
complementary coordinates at every active label simultaneously. 4. Tiles may be chosen with µ
pairwise disjoint convex substrips, each of size µ. Further insertions of such substrips preserve
the preceding assertions and the naturalness of the underlying K-diagrams. No categoricity
assumption about G_L is used here."

**Restated with all clauses (Dec 8); interpretation, not a repair** (see `Proposition116Clauses`):
for a fixed pointed template `T` (Theorem 2.6 with `M₀` in the initial order) and all
`µ ≥ µ₀`: `Prop116Presents` (the presentation is an object of `G_L` uniform at `µ`),
`Prop116Rank` (1), `Prop116Arrows` (2, any two levels `µ, ν ≥ µ₀`), `Prop116Rich` (3) and
`Prop116Strips` (4). No categoricity of `G_L` is assumed. The former statement (a pointed uniform
system exists) is the first clause applied to any tiled datum. -/
theorem proposition_11_6 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ T : PointedOrderTemplate D, ∃ μ0 : Cardinal.{u},
      (∀ μ, μ0 ≤ μ → ℵ₀ ≤ μ →
        Prop116Presents T n L μ ∧ Prop116Rank T n L μ ∧ Prop116Rich T n L μ ∧
          Prop116Strips μ) ∧
      ∀ μ ν, μ0 ≤ μ → ℵ₀ ≤ μ → μ0 ≤ ν → ℵ₀ ≤ ν → Prop116Arrows T n L μ ν :=
  infra_11_6_assemble K D hD hD0 hls0 hL

end
end AEC

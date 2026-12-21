/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.UpperTree
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5UnionSystemInf
public import LeanPool.AbstractElementaryCategoricity.Section11.TiledRich
public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1110Pos
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScRootIso

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:172-177
- step: (e) limit stage: a coherent chain of fewer than µ pointed systems uniform at µ in G_L on a
  has a pointed union uniform at µ (chain property of the working scheme, Lemma 11.5).
- excerpt: aec.tex 4716 "At a limit i ≤ ε, take unions along each branch and in the reference
  chain. The lower-dimensional working scheme has the chain and common-upper-bound properties, and
  these unions have size µ. The coherent boundary maps have unions which are onto the reference
  boundary: each previous reference vertex was already the image of the corresponding branch
  vertex."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): piece of `infra_12_3_act_upper` (split (a)–(h) of
  its file note). The union of the coherent boundary maps is built from these unions in
  `infra_12_3_up_tree`.
- note: proved (Dec 15): the union of Lemma 11.5 (`infra_11_5_union_system_inf`, pieces the unions
  of the images of the pieces), whose cocone maps carry pieces into pieces and so are geometric
  arrows (`PointedSystemEmb.toGeometricArrow`), as in `infra_11_10_tb_limit`. INTERPRETATION (Dec
  15): `ChainUnionAt` is stated for any well-ordered index type of size below µ (the stages i < ℓ
  are reindexed by `ℓ.ToType` in the tree).
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_3_up_limit (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    {m : ℕ} {L : Set (Finset (Fin m))} (hL : Admissible m L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T, ChainUnionAt D m L μ := by
  classical
  obtain ⟨T0, hT0, -⟩ := infra_11_9_sc_root_iso K D hD hD0 hls0 hL
  refine ⟨_, hT0.tail ℵ₀, fun μ hμ => ?_⟩
  have hμinf : ℵ₀ ≤ μ := hμ.2
  intro I _ _ _ hI Z PZ hZ inc hinc hcoh
  have hcard : ∀ i, (Z i).LargeVertices D := fun i t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective ((PZ i).copy t).injective
  let F : ∀ {i j : I}, i ≤ j → PointedSystemMap (PZ i) (PZ j) :=
    fun {i j} h => (inc i j h).toPointedSystemMap (hinc i j h)
  have hF : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) t,
      (F (hij.trans hjk)).onVertex t = ((F hjk).onVertex t).comp ((F hij).onVertex t) := by
    intro i j k hij hjk t
    ext x
    exact (hcoh i j k hij hjk t x).symm
  obtain ⟨U, PU, g0, hU, hg0, hcov0, hpiece0⟩ := infra_11_5_union_system_inf K D hD hls0 hL μ
    hμinf I Z PZ hZ F hF (Or.inl hI.le) (fun i => (Z i).piece) (fun i => (PZ i).piece_witnessing)
    (fun {i j} hij s hs => (inc i j hij).extends_piece s hs)
  let GE : ∀ i, PointedSystemEmb (PZ i) PU := fun i =>
    { onVertex := (g0 i).onVertex
      onVertex_strong := (g0 i).onVertex_strong
      comm := (g0 i).comm
      pointed := (g0 i).pointed }
  let G : ∀ i, GeometricArrow K (Z i) U := fun i =>
    (GE i).toGeometricArrow hD hls0 (hcard i) (fun s hs => by
      rintro _ ⟨x, hx, rfl⟩
      rw [hpiece0 s hs]
      exact Set.mem_iUnion.2 ⟨i, x, hx, rfl⟩)
  refine ⟨U, PU, hU, G, fun i => (g0 i).pointed, fun i j h t x => ?_, fun t y => hcov0 t y⟩
  exact DFunLike.congr_fun (hg0 h t) x

end
end AEC

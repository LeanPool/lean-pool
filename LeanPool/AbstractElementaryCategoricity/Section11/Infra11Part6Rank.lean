/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Proposition116Clauses
import LeanPool.AbstractElementaryCategoricity.Section10.Results
import LeanPool.AbstractElementaryCategoricity.Section11.Lemma115Union
import LeanPool.AbstractElementaryCategoricity.Section11.TiledRank
import LeanPool.AbstractElementaryCategoricity.Section11.TiledRich

/-!
- result: Proposition 11.6 (Tiled presentations)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:227-255
- step: clause (1), rank of the relative pieces.
- excerpt: 4396 '1. Each active relative piece has rank µ.'; 4414 'For an active t, omit T_t from
  I_t. ... By Corollary 10.10, each successor adds a point of P. ... There are µ choices, so the
  rank over the proper lower vertices is at least µ. It is at most µ by the size of X_t. This
  proves the first assertion, including the root case t = ∅.'
- note: pre-decomposition of `proposition_11_6` (Dec 8); interpretation of the statement in
  `Proposition116Clauses.lean`, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- Proposition 11.6(1): every relative basis at an active label has cardinality `μ`. -/
theorem infra_11_6_rank (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) {n : ℕ}
      {L : Set (Finset (Fin n))} (_hL : Admissible n L) :
    ∀ T : PointedOrderTemplate D, ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → ℵ₀ ≤ μ →
      Prop116Rank T n L μ := by
  classical
  intro T
  obtain ⟨lam, hlam, noPair, -, -⟩ := corollary_10_10 K D hD hD0 hls0
  refine ⟨max lam (#T.J₀), ?_⟩
  intro μ hμ hinf σ d hd X PX pres s hs B hB
  obtain ⟨p⟩ := pres
  obtain ⟨hlevel, hJ⟩ := max_le_iff.mp hμ
  let t : SlotLabel σ := ⟨s, hs⟩
  have hX : X.LargeVertices D := fun r => D.card_eq ▸ mk_le_of_injective (PX.copy r).injective
  have upper : Model.card (X.vertex s) ≤ μ := calc
    Model.card (X.vertex s) = Model.card (T.E.obj (d.Vertex s)) := mk_congr (p.iso s).toEquiv
    _ ≤ #(d.Vertex s) + T.E.ell := T.E.card_upper
    _ ≤ μ := add_le_of_le hinf (d.vertex_card_le hd hinf hJ s)
      (T.E.ell_eq ▸ hls0.trans (hlam.le.trans hlevel))
  let I := μ.ord.ToType
  obtain ⟨e⟩ : Nonempty (I ≃ d.tile t) :=
    Cardinal.eq.mp ((mk_ord_toType μ).trans (hd.1 t).2.2.2.symm)
  let before (i : I) := e.symm ⁻¹' Set.Iio i
  let through (i : I) := e.symm ⁻¹' Set.Iic i
  have gain (i : I) : ∃ x ∈ p.cutPoints t (through i), x ∉ p.cutPoints t (before i) := by
    have h : before i ⊆ through i := Set.preimage_mono Set.Iio_subset_Iic_self
    apply p.cutPoints_gain t h (z := e i) (by simp [through]) (by simp [before])
    let A := TiledPresentation.cutModel (T := T) t (before i)
    let A' := TiledPresentation.cutModel (T := T) t (through i)
    have : Nonempty (d.cut t (before i)) := d.cutNonempty t _
    have : Nonempty (d.cut t (through i)) := d.cutNonempty t _
    exact noPair A A' _ (T.E.map_strong (d.cutIncl t h)) (TiledPresentation.cutIncl_pointed t h)
      (hlevel.trans ((d.cut_card_ge t hd _).trans T.E.card_lower))
  choose x hit fresh using gain
  let M := PX.mat hD hls0 hX s
  let C := RelativeSpan K X s
  have base (i : I) : C ⊆ p.cutPoints t (before i) := by
    rw [show C = M.closure (X.lowerPts s) from X.relativeSpan_eq_closure hD hls0 PX hX s]
    apply Set.Subset.trans (M.closure_subset_closure ?_) (p.cutPoints_closed t hD hls0 hX _)
    rintro _ ⟨r, hr, z, hz, rfl⟩
    exact p.lower_mem_cutPoints t _ hr hz
  obtain ⟨inj, ind⟩ := independent_gains M C x (fun i => p.cutPoints t (before i)) base
    (fun _ => p.cutPoints_closed t hD hls0 hX _)
    (fun i => (PX.mat_E hD hls0 hX s) ▸ p.cutPoints_ground t _ (hit i))
    (fun {j i} h => p.cutPoints_mono t (U := through j) (V := before i)
      (Set.preimage_mono (Set.Iic_subset_Iio.mpr h)) (hit j))
    fresh
  apply le_antisymm ((mk_set_le B).trans upper)
  calc μ = #(Set.range x) := (mk_ord_toType μ).symm.trans (mk_range_eq x inj).symm
       _ ≤ #B := ind.cardinalMk_le_isBase (PX.isRelBasis_isBase hD hls0 hX hB)

end
end AEC

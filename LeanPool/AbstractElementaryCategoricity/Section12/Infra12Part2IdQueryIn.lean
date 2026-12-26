/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section11.TiledPresentation

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:439-441
- step: (i4) every term of a designated part J_A that is the vertex order of a proper face, read in
  the top, is the transport along h of a boundary occurrence.
- excerpt: aec.tex 4770 "The finite family of these designated parts is exactly a parameter layout
  covered by Lemma 12.5."; 4778 "Prescribe its joint comparisons with B⁺ by transport along h"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_ident` (levels closed
  under the Lemma 12.5 bound `infra_12_2_id_levels`, the tiled order as Lemma 12.5's rationally
  tiled order `infra_12_2_id_bridge`, boundary occurrences as designated-part terms
  `infra_12_2_id_query_out`, designated-part terms as boundary occurrences
  `infra_12_2_id_query_in`, agreement of two outputs on a bounded query `infra_12_2_id_agree`,
  transfer of the prescribed value `infra_12_2_id_back`, and the assembly, which amalgamates the
  two enlargements over J and applies Lemma 12.5); no hypothesis beyond `infra_12_2_fw_ident`'s
  own, except the outputs of the earlier steps of the same proof.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_2_id_query_in {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    (Tm : PointedOrderTemplate D) {n : ℕ} {L : Set (Finset (Fin n))} {σ' : ActiveLabel L ↪ ℕ}
    (d : TiledOrders Tm.J₀ σ') {X Y : GeometricSystem K n L} {PY : Y.IsPointed D}
    (h : PrescribedBoundaryIso K X Y) (pY : TiledPresentation Tm d PY) {m : ℕ}
    {H : Fin m → Type u} [∀ i, LinearOrder (H i)] (φ : d.Vertex Finset.univ ≃o TiledOrder Tm.J₀ H)
    (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (A : Finset (Fin m))
    (hA : ∀ x ∈ TiledOrder.part A, ∃ p : d.Vertex s, φ (d.incl (Finset.subset_univ s) p) = x)
    (r : SupportTerm Tm.E.lab Tm.E.arity ↥(TiledOrder.part (J₀ := Tm.J₀) (H := H) A)) :
    ∃ x : (X.vertex s).carrier,
      Tm.E.realize (SupportTerm.along
          ((OrderEmbedding.subtype _).trans φ.symm.toOrderEmbedding) r) =
        pY.iso Finset.univ (Y.le (Finset.subset_univ s) (h.onFace s hs x)) := by
  classical
  have hpos : ∀ k, ∃ p : d.Vertex s, φ (d.incl (Finset.subset_univ s) p) = (r.pos k).val :=
    fun k => hA _ (r.pos k).property
  choose P hP using hpos
  have hPmono : StrictMono P := by
    intro k l hkl
    have h1 := r.increasing hkl
    have h2 : φ (d.incl (Finset.subset_univ s) (P k)) < φ (d.incl (Finset.subset_univ s)
      (P l)) := by
      rw [hP, hP]; exact h1
    exact (d.incl (Finset.subset_univ s)).lt_iff_lt.mp (φ.lt_iff_lt.mp h2)
  let r' : SupportTerm Tm.E.lab Tm.E.arity (d.Vertex s) := ⟨r.label, P, hPmono⟩
  obtain ⟨y, hy⟩ : ∃ y, pY.iso s y = Tm.E.realize r' :=
    ⟨(pY.iso s).symm (Tm.E.realize r'), by simp⟩
  obtain ⟨x, hx⟩ : ∃ x, h.onFace s hs x = y := ⟨(h.onFace s hs).symm y, by simp⟩
  refine ⟨x, ?_⟩
  have e : SupportTerm.along ((OrderEmbedding.subtype _).trans φ.symm.toOrderEmbedding) r =
      SupportTerm.along (d.incl (Finset.subset_univ s)) r' := by
    refine SupportTerm.ext_of_label_eq rfl (fun a => ?_)
    change φ.symm (r.pos a).val = d.incl (Finset.subset_univ s) (P a)
    rw [← hP a]
    simp
  rw [e, ← Tm.E.realize_along, ← hy, ← hx]
  exact (pY.comm _ _).symm

end
end AEC

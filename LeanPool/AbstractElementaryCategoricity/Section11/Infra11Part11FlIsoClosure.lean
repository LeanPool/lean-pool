/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma114
public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma114Support

/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:723-725
- step: a vertex-bijective arrow of G_L carries D_s(Y) onto D_s(V) and closure membership over it.
- excerpt: aec.tex 4656 "It carries every lower vertex onto its counterpart and preserves the
  pointed closure, so F_i[D_s(Y)] = D_s(V). Transporting the dependence witness gives a_i ∈ cl(c ∪
  D_s(V)) for every i."
- note: proved (Dec 15); bijectivity is not needed for this direction (any arrow of G_L preserves
  independence and point sets). Split (Dec 15), REPAIR OF STUB DECOMPOSITION: split of
  `infra_11_11_free_lift` by the paragraphs of the proof of Claim 11.11 (aec.tex 4648-4658). Route:
  independence is point independence (IsPointed.indep_eq), preserved by strong pointed maps
  (pointIndep_map_iff); RelativeSpan is carried by GeometricArrow.image_relativeSpan-style
  arguments with bijectivity at the lower vertices.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Transport of a dependence witness along a vertex-bijective arrow (aec.tex 4656). -/
theorem infra_11_11_fl_iso_closure (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {Y V : GeometricSystem K n L} (PY : Y.IsPointed D)
    (PV : V.IsPointed D) (E : PointedSystemMap PY PV) (_hbij : ∀ t,
      Function.Bijective (E.onVertex t))
    (s : Finset (Fin n)) (A : Set (Y.vertex s).carrier) (x : (Y.vertex s).carrier)
    (hx : InClosure (Y.indep s) (A ∪ RelativeSpan K Y s) x) :
    InClosure (V.indep s) (E.onVertex s '' A ∪ RelativeSpan K V s) (E.onVertex s x) := by
  classical
  have hY : Y.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PY.copy t).injective
  have hV : V.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PV.copy t).injective
  have hpres : ∀ t (S : Set (Y.vertex t).carrier),
      Y.indep t S ↔ V.indep t (E.onVertex t '' S) := fun t S => by
    rw [PY.indep_eq, PV.indep_eq]
    exact pointIndep_map_iff K D hD _ _ (PY.copy t) (PV.copy t) (E.onVertex t) (Y.inK t)
      (V.inK t) (PY.copy_strong t) (E.onVertex_strong t) (E.pointed t) (hY t) hls0 S
  have hinPV : ∀ r (z : (V.vertex r).carrier), V.indep r {z} → z ∈ V.inP r := fun r z h => by
    rw [← PV.mat_E hD hls0 hV r]
    exact ((PV.indep_iff hD hls0 hV r {z}).1 h).2.subset_ground (Set.mem_singleton z)
  have hinP : ∀ r (z : (Y.vertex r).carrier), z ∈ Y.inP r → E.onVertex r z ∈ V.inP r :=
    fun r z hz => by
      apply hinPV
      have h1 : Y.indep r {z} := by rw [Y.span r] at hz; exact hz.1
      simpa [Set.image_singleton] using (hpres r {z}).1 h1
  have hRS : E.onVertex s '' RelativeSpan K Y s ⊆ RelativeSpan K V s := by
    rintro _ ⟨y, hy, rfl⟩
    have h := PointClosureOf.image (E.onVertex s) (E.onVertex s).injective (hpres s) hy
    refine ⟨h.1, InClosure.mono ?_ h.2⟩
    rintro _ ⟨w, ⟨r, hrt, v, hv, rfl⟩, rfl⟩
    exact ⟨r, hrt, E.onVertex r v, hinP r v hv,
      (DFunLike.congr_fun (E.comm (le_of_lt hrt)) v).symm⟩
  have h := InClosure.image (E.onVertex s) (E.onVertex s).injective (hpres s) hx
  rw [Set.image_union] at h
  exact InClosure.mono (Set.union_subset_union_right _ hRS) h

end
end AEC

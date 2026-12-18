/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part4LowerSpan

/-!
- result: Claim 11.12, final assertion: the span identities in both directions
- source: source/openai-tex/build/sections/11-geometric-systems.tex:830-833
- step: "They span every union vertex over its old pieces ... Conversely the closed P-set of each
  union vertex contains all the indicated coordinates below its label. Thus the span identities hold
  in both directions."
- If new pieces `P` of a pointed system lie in the point sets, and every element of the named pieces
  at `s` is in the closure of the new pieces below `s`, then every `P(U_t)` is the closure of the
  new pieces below `t` (closures in the vertex pregeometry, Theorem 10.5, as matroids, Lemma 11.4).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_12_cu_span {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {U : GeometricSystem K n L} (PU : U.IsPointed D)
    (hU : U.LargeVertices D) (P : ∀ s, s ∈ L → Set (U.vertex s).carrier)
    (hP : ∀ s hs, P s hs ⊆ U.inP s)
    (hcl : ∀ s (hs : s ∈ L) z, z ∈ U.piece s hs → z ∈ PointClosureOf (U.indep s)
      {y | ∃ r, ∃ hr : r ∈ L, ∃ hrs : r ⊆ s, ∃ w, w ∈ P r hr ∧ U.le hrs w = y}) :
    ∀ t, U.inP t = PointClosureOf (U.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ P s hs ∧ U.le hst z = y} := by
  have pointMap : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) {x : (U.vertex s).carrier},
      x ∈ U.inP s → U.le hst x ∈ U.inP t := by
    intro s t hst x hx
    have hxPoint : InPointSet D (U.vertex s) (PU.copy s) x := by
      simpa only [PU.inP_eq s, Set.mem_ofPred_eq] using hx
    have hmap := point_image K D hD (U.vertex s) (U.vertex t) (PU.copy s) (PU.copy t)
      (U.le hst) (U.inK s) (U.inK t) (PU.copy_strong s) (U.le_strong hst)
      (PU.copy_comm hst) hxPoint
    simpa only [PU.inP_eq t, Set.mem_ofPred_eq] using hmap
  intro t
  let newPieces : Set (U.vertex t).carrier :=
    {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ P s hs ∧ U.le hst z = y}
  let oldPieces : Set (U.vertex t).carrier :=
    {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ U.piece s hs ∧ U.le hst z = y}
  have hNewPoint : newPieces ⊆ U.inP t := by
    rintro y ⟨s, hs, hst, z, hz, rfl⟩
    exact pointMap hst (hP s hs hz)
  have hOldPoint : oldPieces ⊆ U.inP t := by
    rintro y ⟨s, hs, hst, z, hz, rfl⟩
    have hzClosure := hcl s hs z hz
    have hzIndependent : U.indep s {z} := hzClosure.1
    have hzPoint : InPointSet D (U.vertex s) (PU.copy s) z :=
      (pointIndep_singleton_iff D hD (U.vertex s) (PU.copy s) (U.inK s) z).1
        ((PU.indep_eq s {z}).1 hzIndependent)
    have hzInP : z ∈ U.inP s := by
      simpa only [PU.inP_eq s, Set.mem_ofPred_eq] using hzPoint
    exact pointMap hst hzInP
  have hSpanOld : U.inP t = (PU.mat hD hls0 hU t).closure oldPieces := by
    calc
      U.inP t = PointClosureOf (U.indep t) oldPieces := by
        simpa only [oldPieces] using (PU.piece_witnessing.2.2 t)
      _ = (PU.mat hD hls0 hU t).closure oldPieces :=
        PU.pcl_eq hD hls0 hU t hOldPoint
  have hOldToNew : oldPieces ⊆ (PU.mat hD hls0 hU t).closure newPieces := by
    rintro y ⟨s, hs, hst, z, hz, rfl⟩
    let localPieces : Set (U.vertex s).carrier :=
      {x | ∃ r, ∃ hr : r ∈ L, ∃ hrs : r ⊆ s, ∃ w, w ∈ P r hr ∧ U.le hrs w = x}
    have hLocalPoint : localPieces ⊆ U.inP s := by
      rintro x ⟨r, hr, hrs, w, hw, rfl⟩
      exact pointMap hrs (hP r hr hw)
    have hzLocal : z ∈ (PU.mat hD hls0 hU s).closure localPieces := by
      rw [← PU.pcl_eq hD hls0 hU s hLocalPoint]
      exact hcl s hs z hz
    have hMapClosure :
        U.le hst '' (PU.mat hD hls0 hU s).closure localPieces ⊆
          (PU.mat hD hls0 hU t).closure (U.le hst '' localPieces) := by
      rw [PU.mat_le hD hls0 hU hst]
      exact Matroid.image_closure_comap _ _ _
    have hMapPieces : U.le hst '' localPieces ⊆ newPieces := by
      rintro x ⟨w, hw, rfl⟩
      obtain ⟨r, hr, hrs, v, hv, rfl⟩ := hw
      exact ⟨r, hr, hrs.trans hst, v, hv, (U.le_le_apply hrs hst (hrs.trans hst) v).symm⟩
    exact (PU.mat hD hls0 hU t).closure_subset_closure hMapPieces
      (hMapClosure ⟨z, hzLocal, rfl⟩)
  have hNewToOld : newPieces ⊆ (PU.mat hD hls0 hU t).closure oldPieces := by
    intro y hy
    rw [← hSpanOld]
    exact hNewPoint hy
  have hClosures :
      (PU.mat hD hls0 hU t).closure oldPieces =
        (PU.mat hD hls0 hU t).closure newPieces := by
    apply le_antisymm
    · exact (PU.mat hD hls0 hU t).closure_subset_closure_of_subset_closure hOldToNew
    · exact (PU.mat hD hls0 hU t).closure_subset_closure_of_subset_closure hNewToOld
  calc
    U.inP t = (PU.mat hD hls0 hU t).closure oldPieces := hSpanOld
    _ = (PU.mat hD hls0 hU t).closure newPieces := hClosures
    _ = PointClosureOf (U.indep t) newPieces :=
      (PU.pcl_eq hD hls0 hU t hNewPoint).symm

end
end AEC

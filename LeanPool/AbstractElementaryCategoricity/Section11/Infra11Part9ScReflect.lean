/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScDefs
public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma114
public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma114Support
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12ChUnion
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part10InPointDown

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:886-887
- step: an arrow of G_L carrying the pieces of U into the pieces of Y reflects them: an element
  sent into a piece of Y lies in the piece of U with that label.
- excerpt: aec.tex 4494 "The span identities show that its complementary pieces are exactly the
  specified images of the new pieces"
- note: Proved (Dec 15): the element is a point (Corollary 10.10's descent of points), so it lies
  in the closure of the lower pieces of U; its image is in the closure of their images, which lie
  among the lower pieces of Y, an independent set (the pieces of Y are independent at the top,
  Theorem 10.5 transfers that down); so it is one of them, and disjointness of the pieces at the
  top fixes its label. REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex
  4424 and 4492-4496 (Dec 15).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_9_sc_reflect {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {U Y : GeometricSystem K n L} {PU : U.IsPointed D}
    {PY : Y.IsPointed D} (h : PointedSystemMap PU PY) (hU : U.LargeVertices D)
    (hpiece : ∀ s hs, h.onVertex s '' U.piece s hs ⊆ Y.piece s hs) {s : Finset (Fin n)}
    (hs : s ∈ L) {x : (U.vertex s).carrier} (hx : h.onVertex s x ∈ Y.piece s hs) :
    x ∈ U.piece s hs := by
  classical
  have hY : Y.LargeVertices D := fun t =>
    (hU t).trans (Cardinal.mk_le_of_injective (h.onVertex t).injective)
  have hcomm : ∀ {r t : Finset (Fin n)} (hrt : r ⊆ t) (z : (U.vertex r).carrier),
      h.onVertex t (U.le hrt z) = Y.le hrt (h.onVertex r z) := fun hrt z => by
    simpa only [Language.Embedding.comp_apply] using DFunLike.congr_fun (h.comm hrt) z
  -- x is a point (its image is a point of a piece of Y)
  have hpt : InPointSet D (Y.vertex s) (PY.copy s) (h.onVertex s x) :=
    GeometricSystem.IsPointed.witnessing_inPoint hD hls0 PY PY.piece_witnessing hs hx
  obtain ⟨x', hx', hx'P⟩ := infra_10_10_inPoint_down hD hls0
    (A := ⟨U.vertex s, PU.copy s, PU.copy_strong s, PU.copy_delta s⟩)
    (B := ⟨Y.vertex s, PY.copy s, PY.copy_strong s, PY.copy_delta s⟩)
    (h.onVertex s) (h.onVertex_strong s) (h.pointed s) hpt ⟨x, rfl⟩
  obtain rfl : x' = x := (h.onVertex s).injective hx'
  have hxP : x' ∈ U.inP s := by rw [PU.inP_eq]; exact hx'P
  -- the lower pieces of U are points
  have hBsub : U.lower s ⊆ U.inP s := by
    rintro y ⟨r, hr, hrs, z, hz, rfl⟩
    rw [PU.inP_eq]
    exact point_image K D hD _ _ (PU.copy r) (PU.copy s) (U.le hrs) (U.inK r) (U.inK s)
      (PU.copy_strong r) (U.le_strong hrs) (PU.copy_comm hrs)
      (GeometricSystem.IsPointed.witnessing_inPoint hD hls0 PU PU.piece_witnessing hr hz)
  have hxcl : x' ∈ (PU.mat hD hls0 hU s).closure (U.lower s) := by
    rw [← PU.pcl_eq hD hls0 hU s hBsub, ← U.span_lower]
    exact hxP
  rw [h.toEmb.mat_comap hD hls0 hU hY s, Matroid.comap_closure_eq] at hxcl
  -- the lower pieces of Y are independent at s
  have hind : (PY.mat hD hls0 hY s).Indep (Y.lower s) := by
    rw [Matroid.indep_iff_forall_finite_subset_indep]
    intro J hJ hJfin
    have hJ' : pointIndep D (Y.vertex Finset.univ) (PY.copy Finset.univ)
        (Y.le (Finset.subset_univ s) '' J) := by
      refine PY.piece_indep _ (hJfin.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨r, hr, hrs, w, hw, rfl⟩ := hJ hy
      refine ⟨r, hr, w, hw, ?_⟩
      rw [show Y.le (Finset.subset_univ r) = (Y.le (Finset.subset_univ s)).comp (Y.le hrs) from
        Y.le_trans hrs (Finset.subset_univ s)]
      rfl
    have hJs : pointIndep D (Y.vertex s) (PY.copy s) J :=
      (pointIndep_map_iff K D hD _ _ (PY.copy s) (PY.copy Finset.univ)
        (Y.le (Finset.subset_univ s)) (Y.inK s) (Y.inK Finset.univ) (PY.copy_strong s)
        (Y.le_strong _) (PY.copy_comm _) (hY s) hls0 J).mpr hJ'
    exact ((PY.indep_iff hD hls0 hY s J).mp ((PY.indep_eq s J).mpr hJs)).2
  have himg : h.onVertex s '' U.lower s ⊆ Y.lower s := by
    rintro _ ⟨y, ⟨r, hr, hrs, z, hz, rfl⟩, rfl⟩
    exact ⟨r, hr, hrs, h.onVertex r z, hpiece r hr ⟨z, hz, rfl⟩, (hcomm hrs z).symm⟩
  have hxlow : h.onVertex s x' ∈ Y.lower s :=
    ⟨s, hs, Finset.Subset.refl s, _, hx, by rw [Y.le_refl]; rfl⟩
  -- so h x is the image of a lower piece element of U
  have hmem : h.onVertex s x' ∈ h.onVertex s '' U.lower s := by
    by_contra hnot
    refine hind.notMem_closure_sdiff_of_mem hxlow
      ((PY.mat hD hls0 hY s).closure_subset_closure ?_ hxcl)
    intro y hy
    exact ⟨himg hy, fun hyx => hnot (by rw [Set.mem_singleton_iff] at hyx; rw [← hyx]; exact hy)⟩
  obtain ⟨_, ⟨r, hr, hrs, z, hz, rfl⟩, hzx⟩ := hmem
  have hxz : U.le hrs z = x' := (h.onVertex s).injective hzx
  by_cases hrs' : r = s
  · subst hrs'
    rw [← hxz, show U.le hrs = U.le (Finset.Subset.refl r) from rfl, U.le_refl]
    exact hz
  · exfalso
    refine Set.disjoint_left.mp (PY.piece_disjoint r hr s hs hrs')
      ⟨h.onVertex r z, hpiece r hr ⟨z, hz, rfl⟩, ?_⟩ ⟨h.onVertex s x', hx, rfl⟩
    rw [← hxz, hcomm, show Y.le (Finset.subset_univ r) = (Y.le (Finset.subset_univ s)).comp (Y.le
      hrs) from
        Y.le_trans hrs (Finset.subset_univ s)]
    rfl

end
end AEC

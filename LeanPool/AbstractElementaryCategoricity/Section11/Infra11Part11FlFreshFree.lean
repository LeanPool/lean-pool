/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1111
public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma114
public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma114Support
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part4PieceRelbasis

/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:705-706
- step: a fresh coordinate is a point, independent over the image of any set of points of the base
  together with the lower span.
- excerpt: aec.tex 4454 "choose an m-tuple b jointly fresh over X ... and is consequently
  independent modulo D_s(X)"; 4608 "At a single label s, the corresponding condition is
  independence over cl(P(X_s) ∪ D_s(Y))."
- note: proved (Dec 15). Stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of
  `infra_11_11_fl_approx` (see HOLES-NOTES "infra_11_11_fl_approx split").
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A coordinate fresh over `X` at the active label `s` (in a complementary piece) is a point of
`Y_s` outside `cl(g[A] ∪ D_s(Y))` for every set `A` of points of `X_s` (aec.tex 4454, 4608). -/
theorem infra_11_11_fl_fresh_free (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} (PX : X.IsPointed D)
    (PY : Y.IsPointed D) (g : GeometricArrow K X Y) (_hg : g.IsPointed PX PY)
    (s : Finset (Fin n)) (hs : s ∈ L) (x : (Y.vertex s).carrier)
    (hx : JointlyFreshIndexed g (fun _ : PUnit.{u+1} => s) (fun _ => hs) (fun _ => x))
    (A : Set (X.vertex s).carrier) (hA : A ⊆ X.inP s) :
    x ∈ Y.inP s ∧ ¬ InClosure (Y.indep s) (g.onVertex s '' A ∪ RelativeSpan K Y s) x := by
  classical
  have hX : X.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PX.copy t).injective
  have hY : Y.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PY.copy t).injective
  obtain ⟨⟨extra, hdisj, hun, hmem⟩, -⟩ := hx
  have hxe : x ∈ extra s hs := hmem PUnit.unit
  have hRY := infra_11_4_piece_relbasis K D hD hls0 Y PY hY Y.piece PY.piece_witnessing s hs
  have hRX := infra_11_4_piece_relbasis K D hD hls0 X PX hX X.piece PX.piece_witnessing s hs
  have hxP : x ∈ Y.piece s hs := by rw [← hun s hs]; exact Or.inr hxe
  have hxinP : x ∈ Y.inP s := hRY.1.1 hxP
  refine ⟨hxinP, fun hcl => ?_⟩
  have hpres : ∀ t (S : Set (X.vertex t).carrier), X.indep t S ↔ Y.indep t (g.onVertex t '' S) :=
    g.indep_image
  have hinPY : ∀ r (z : (Y.vertex r).carrier), Y.indep r {z} → z ∈ Y.inP r := fun r z h => by
    rw [← PY.mat_E hD hls0 hY r]
    exact ((PY.indep_iff hD hls0 hY r {z}).1 h).2.subset_ground (Set.mem_singleton z)
  have hinP : ∀ r (z : (X.vertex r).carrier), z ∈ X.inP r → g.onVertex r z ∈ Y.inP r :=
    fun r z hz => by
      apply hinPY
      have h1 : X.indep r {z} := by rw [X.span r] at hz; exact hz.1
      simpa [Set.image_singleton] using (hpres r {z}).1 h1
  have hRS : g.onVertex s '' RelativeSpan K X s ⊆ RelativeSpan K Y s := by
    rintro _ ⟨y, hy, rfl⟩
    have h := PointClosureOf.image (g.onVertex s) (g.onVertex s).injective (hpres s) hy
    refine ⟨h.1, InClosure.mono ?_ h.2⟩
    rintro _ ⟨w, ⟨r, hrt, v, hv, rfl⟩, rfl⟩
    exact ⟨r, hrt, g.onVertex r v, hinP r v hv,
      (DFunLike.congr_fun (g.comm (le_of_lt hrt)) v).symm⟩
  have hRSP : RelativeSpan K Y s ⊆ Y.inP s := by
    rw [← PY.mat_E hD hls0 hY s]; exact PY.relativeSpan_subset_E hD hls0 hY s
  have hgP : g.onVertex s '' X.piece s hs ⊆ Y.piece s hs := by
    rw [← hun s hs]; exact Set.subset_union_left
  have hU1 : g.onVertex s '' X.piece s hs ∪ RelativeSpan K Y s ⊆ Y.inP s :=
    Set.union_subset (hgP.trans hRY.1.1) hRSP
  have hU2 : g.onVertex s '' A ∪ RelativeSpan K Y s ⊆ Y.inP s := by
    refine Set.union_subset ?_ hRSP
    rintro _ ⟨a, ha, rfl⟩
    exact hinP s a (hA ha)
  have hU1E : g.onVertex s '' X.piece s hs ∪ RelativeSpan K Y s ⊆ (PY.mat hD hls0 hY s).E := by
    rw [PY.mat_E hD hls0 hY s]; exact hU1
  have hAimg : g.onVertex s '' A ∪ RelativeSpan K Y s ⊆
      (PY.mat hD hls0 hY s).closure (g.onVertex s '' X.piece s hs ∪ RelativeSpan K Y s) := by
    refine Set.union_subset ?_ (fun y hy => (PY.mat hD hls0 hY s).subset_closure _ hU1E (Or.inr hy))
    rintro _ ⟨a, ha, rfl⟩
    have ha' : a ∈ PointClosureOf (X.indep s) (X.piece s hs ∪ RelativeSpan K X s) := by
      rw [← hRX.2]; exact hA ha
    have h := PointClosureOf.image (g.onVertex s) (g.onVertex s).injective (hpres s) ha'
    have hsub : g.onVertex s '' (X.piece s hs ∪ RelativeSpan K X s) ⊆
        g.onVertex s '' X.piece s hs ∪ RelativeSpan K Y s := by
      rw [Set.image_union]; exact Set.union_subset_union_right _ hRS
    have h' : g.onVertex s a ∈ PointClosureOf (Y.indep s)
        (g.onVertex s '' X.piece s hs ∪ RelativeSpan K Y s) := ⟨h.1, InClosure.mono hsub h.2⟩
    rwa [PY.pcl_eq hD hls0 hY s hU1] at h'
  have hxpt : Y.indep s {x} := by
    have h := hxinP
    rw [Y.span s] at h
    exact h.1
  have hxcl : x ∈ (PY.mat hD hls0 hY s).closure (g.onVertex s '' A ∪ RelativeSpan K Y s) := by
    rw [← PY.pcl_eq hD hls0 hY s hU2]; exact ⟨hxpt, hcl⟩
  have hx2 := (PY.mat hD hls0 hY s).closure_subset_closure_of_subset_closure hAimg hxcl
  have hMI := (PY.indepOver_iff hD hls0 hY s _).1 hRY.1
  have hxR : x ∉ RelativeSpan K Y s := fun h => Set.disjoint_left.1 hRY.1.2.1 hxP h
  have hx3 : x ∈ ((PY.mat hD hls0 hY s).contract (RelativeSpan K Y s)).closure
      (Y.piece s hs \ {x}) := by
    rw [Matroid.contract_closure_eq]
    refine ⟨(PY.mat hD hls0 hY s).closure_subset_closure
      (Set.union_subset_union_left _ ?_) hx2, hxR⟩
    intro y hy
    refine ⟨hgP hy, fun h => ?_⟩
    rw [Set.mem_singleton_iff] at h
    subst h
    exact Set.disjoint_left.1 (hdisj s hs) hy hxe
  exact hMI.notMem_closure_sdiff_of_mem hxP hx3

end
end AEC

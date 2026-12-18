/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.JointFreshSome
public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma114
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part4ExtendOfPreserves
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part4CriterionFwd

/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:521-527
- step: a coordinate independent over cl(P(X_s) ∪ D_s(Y)) is fresh for some extension of the pieces
  (Lemma 11.4).
- excerpt: aec.tex 4608 "At a single label s, the corresponding condition is independence over
  cl(P(X_s) ∪ D_s(Y)). For several labels these relative conditions assemble into joint freshness
  by Lemma 11.4."
- note: proved (Dec 15). Split (Dec 15), REPAIR OF STUB DECOMPOSITION: split of
  `infra_11_11_free_lift` by the paragraphs of the proof of Claim 11.11 (aec.tex 4648-4658). Route:
  at every label extend the image of the pieces of X to a relative basis over D_t(Y)
  (infra_11_4_extend_relbasis; arrows preserve relative independence, aec.tex 4280), at s also
  containing x; relative bases form a witnessing partition (Lemma114Replace / infra_11_4_assemble).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Single-label freshness gives Definition 11.8 freshness (aec.tex 4608, Lemma 11.4). -/
theorem infra_11_11_fl_some_of_indep (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} (PX : X.IsPointed D)
    (PY : Y.IsPointed D) (g : GeometricArrow K X Y) (hg : g.IsPointed PX PY)
    (s : Finset (Fin n)) (hs : s ∈ L) (x : (Y.vertex s).carrier) (hx : x ∈ Y.inP s)
    (hncl : ¬ InClosure (Y.indep s) (g.onVertex s '' X.inP s ∪ RelativeSpan K Y s) x) :
    JointlyFreshSome g (fun _ : PUnit.{u+1} => s) (fun _ => hs) (fun _ => x) := by
  classical
  have hX : X.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PX.copy t).injective
  have hY : Y.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PY.copy t).injective
  let fE : PointedSystemEmb PX PY :=
    { onVertex := g.onVertex, onVertex_strong := g.onVertex_strong, comm := g.comm, pointed := hg }
  have harrow : fE.IsArrow :=
    ⟨X.piece, Y.piece, PX.piece_witnessing, PY.piece_witnessing, g.extends_piece⟩
  have hf := infra_11_4_criterion_fwd K D hD hls0 X Y PX PY hX hY fE harrow
  have hrb := fun t (ht : t ∈ L) =>
    infra_11_4_piece_relbasis K D hD hls0 X PX hX X.piece PX.piece_witnessing t ht
  have hind : ∀ t (ht : t ∈ L), Y.IndepOver t (g.onVertex t '' X.piece t ht) := fun t ht =>
    hf.image (hrb t ht).1
  -- point sets are carried along the arrow
  have hinP : ∀ (z : (X.vertex s).carrier), z ∈ X.inP s → g.onVertex s z ∈ Y.inP s := by
    intro z hz
    have h1 : X.indep s {z} := by rw [X.span s] at hz; exact hz.1
    have h2 : Y.indep s {g.onVertex s z} := by
      simpa [Set.image_singleton] using (g.indep_image s {z}).1 h1
    rw [← PY.mat_E hD hls0 hY s]
    exact ((PY.indep_iff hD hls0 hY s _).1 h2).2.subset_ground (Set.mem_singleton _)
  set M := PY.mat hD hls0 hY s
  set A := g.onVertex s '' X.inP s ∪ RelativeSpan K Y s
  have hAP : A ⊆ Y.inP s := Set.union_subset (by rintro _ ⟨z, hz, rfl⟩; exact hinP z hz)
    ((PY.relativeSpan_subset_E hD hls0 hY s).trans (PY.mat_E hD hls0 hY s).le)
  have hAE : A ⊆ M.E := by rw [PY.mat_E hD hls0 hY s]; exact hAP
  have hxE : x ∈ M.E := by rw [PY.mat_E hD hls0 hY s]; exact hx
  have hnot : x ∉ M.closure A := by
    intro hc
    rw [← PY.pcl_eq hD hls0 hY s hAP] at hc
    exact hncl hc.2
  have hxA : x ∉ A := fun h => hnot (M.mem_closure_of_mem' h hxE)
  have hIA : g.onVertex s '' X.piece s hs ⊆ g.onVertex s '' X.inP s :=
    Set.image_mono (hrb s hs).1.1
  have hFind : Y.IndepOver s (insert x (g.onVertex s '' X.piece s hs)) := by
    have hI := (PY.indepOver_iff hD hls0 hY s _).1 (hind s hs)
    rw [PY.indepOver_iff hD hls0 hY s]
    refine hI.insert_indep_iff.2 (Or.inl ⟨?_, ?_⟩)
    · rw [Matroid.contract_ground]
      exact ⟨hxE, fun h => hxA (Or.inr h)⟩
    · rw [Matroid.contract_closure_eq]
      rintro ⟨h, -⟩
      exact hnot (M.closure_subset_closure (Set.union_subset_union_left _ hIA) h)
  have hall : ∀ t (ht : t ∈ L), ∃ B, g.onVertex t '' X.piece t ht ⊆ B ∧ Y.IsRelBasis t B ∧
      ∀ h : s = t, (h ▸ x) ∈ B := by
    intro t ht
    by_cases h : s = t
    · subst h
      obtain ⟨B, hFB, hB⟩ := infra_11_4_extend_relbasis K D hD hls0 Y PY hY s _ hFind
      exact ⟨B, (Set.subset_insert _ _).trans hFB, hB, fun _ => hFB (Set.mem_insert _ _)⟩
    · obtain ⟨B, hFB, hB⟩ := infra_11_4_extend_relbasis K D hD hls0 Y PY hY t _ (hind t ht)
      exact ⟨B, hFB, hB, fun h' => absurd h' h⟩
  choose Q hPQ hQ hxQ using hall
  refine ⟨⟨Q, infra_11_4_assemble K D hD hls0 Y PY hY Q hQ,
    fun t ht => Q t ht \ g.onVertex t '' X.piece t ht, fun t ht => Set.disjoint_sdiff_right,
    fun t ht => Set.union_sdiff_cancel (hPQ t ht), fun _ => ⟨hxQ s hs rfl, ?_⟩⟩,
    fun a b _ => Subsingleton.elim a b⟩
  exact fun h => hxA (Or.inl (hIA h))

end
end AEC

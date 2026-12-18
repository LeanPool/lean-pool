/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma115Union

/-!
- result: Lemma 11.5, unions of same-level chains in G_L: the union maps by an arrow into every
  common upper bound
- excerpt: aec.tex 4378 "If each stage maps by an arrow into Z, a finite tuple independent over the
  lower span of the union is independent over the lower span at any stage containing it. Its image
  is independent over D_t(Z). The componentwise AEC common-upper-bound axiom supplies the strong
  maps, so the union map is an arrow. This argument also permits a larger level for Z."
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_5_union_upper (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (_hL : Admissible n L) (μ : Cardinal.{u}) (hμ : D.lam0 ≤ μ)
    (I : Type u) [LinearOrder I] [Nonempty I]
    (X : I → GeometricSystem K n L) (P : ∀ i, (X i).IsPointed D) (hX : ∀ i, (X i).UniformAt μ)
    (f : ∀ {i j : I}, i ≤ j → PointedSystemMap (P i) (P j))
    (hf : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) t,
      (f (hij.trans hjk)).onVertex t = ((f hjk).onVertex t).comp ((f hij).onVertex t))
    (R : ∀ i s, s ∈ L → Set ((X i).vertex s).carrier) (hR : ∀ i, (X i).IsWitnessingPartition (R i))
    (_hRf : ∀ {i j : I} (hij : i ≤ j) s (hs : s ∈ L), (f hij).onVertex s '' R i s hs ⊆ R j s hs)
    (U : GeometricSystem K n L) (PU : U.IsPointed D) (g : ∀ i, PointedSystemMap (P i) PU)
    (hU : U.UniformAt μ)
    (hg : ∀ {i j : I} (hij : i ≤ j) t,
      ((g j).onVertex t).comp ((f hij).onVertex t) = (g i).onVertex t)
    (hcov : ∀ t (y : (U.vertex t).carrier), ∃ i x, (g i).onVertex t x = y)
    (hpiece : ∀ s (hs : s ∈ L), U.piece s hs = ⋃ i, (g i).onVertex s '' R i s hs) :
    ∀ ν, μ ≤ ν → ∀ (Z : GeometricSystem K n L) (PZ : Z.IsPointed D), Z.UniformAt ν →
      ∀ (h : ∀ i, PointedSystemMap (P i) PZ),
        (∀ {i j : I} (hij : i ≤ j) t,
          ((h j).onVertex t).comp ((f hij).onVertex t) = (h i).onVertex t) →
        ∃ v : PointedSystemMap PU PZ, ∀ i t,
          (v.onVertex t).comp ((g i).onVertex t) = (h i).onVertex t := by
  -- aec.tex 4378: "If each stage maps by an arrow into Z, a finite tuple independent over the
  -- lower span of the union is independent over the lower span at any stage containing it. Its
  -- image is independent over D_t(Z). The componentwise AEC common-upper-bound axiom supplies the
  -- strong maps, so the union map is an arrow. This argument also permits a larger level for Z."
  intro ν hν Z PZ hZ h hh
  classical
  have hLV : ∀ i, (X i).LargeVertices D := fun i => (hX i).largeVertices hμ
  have hUL : U.LargeVertices D := hU.largeVertices hμ
  have hZL : Z.LargeVertices D := hZ.largeVertices (hμ.trans hν)
  have hlift : ∀ t, ∃ v : Language.Embedding K.τ (U.vertex t).carrier (Z.vertex t).carrier,
      K.Strong v ∧ ∀ i, v.comp ((g i).onVertex t) = (h i).onVertex t := fun t =>
    chain_lift K (fun i => (X i).vertex t) (fun hij => (f hij).onVertex t)
      (fun i x => PointedSystemMap.chain_self f hf i t x) (fun hij hjk => hf hij hjk t)
      (fun i => (X i).inK t) (fun hij => (f hij).onVertex_strong t) (U.vertex t) (U.inK t)
      (fun i => (g i).onVertex t) (fun i => (g i).onVertex_strong t) (fun hij => hg hij t)
      (hcov t) (Z.vertex t) (Z.inK t) (fun i => (h i).onVertex t)
      (fun i => (h i).onVertex_strong t) (fun hij => hh hij t)
  choose v hvs hv using hlift
  have hv' : ∀ i t x, v t ((g i).onVertex t x) = (h i).onVertex t x := fun i t x =>
    DFunLike.congr_fun (hv t i) x
  obtain ⟨i0⟩ := ‹Nonempty I›
  let e : PointedSystemEmb PU PZ :=
    { onVertex := v
      onVertex_strong := hvs
      comm := fun {s t} hst => Language.Embedding.ext fun y => by
        obtain ⟨i, x, rfl⟩ := hcov s y
        have h1 := DFunLike.congr_fun ((g i).comm hst) x
        have h2 := DFunLike.congr_fun ((h i).comm hst) x
        simp only [Language.Embedding.comp_apply] at h1 h2 ⊢
        rw [← h1, hv', hv', h2]
      pointed := fun t => by
        rw [← (g i0).pointed t, ← (h i0).pointed t]
        exact Language.Embedding.ext fun m => hv' i0 t _ }
  have hrange : ∀ t {i k : I}, i ≤ k →
      Set.range ((g i).onVertex t) ⊆ Set.range ((g k).onVertex t) := by
    rintro t i k hik _ ⟨x, rfl⟩
    exact ⟨(f hik).onVertex t x, DFunLike.congr_fun (hg hik t) x⟩
  have hpres : e.PreservesRelIndep := by
    intro t F hFfin hF
    have hdir : Directed (· ⊆ ·) (fun i => Set.range ((g i).onVertex t)) := fun i j =>
      ⟨max i j, hrange t (le_max_left i j), hrange t (le_max_right i j)⟩
    obtain ⟨i, hi⟩ := hdir.exists_mem_subset_of_finset_subset_biUnion (s := hFfin.toFinset)
      (fun y _ => by obtain ⟨i, x, rfl⟩ := hcov t y; exact Set.mem_iUnion.2 ⟨i, x, rfl⟩)
    rw [Set.Finite.coe_toFinset] at hi
    have hFF' : (g i).onVertex t '' ((g i).onVertex t ⁻¹' F) = F :=
      Set.image_preimage_eq_of_subset hi
    have hF' : (X i).IndepOver t ((g i).onVertex t ⁻¹' F) :=
      PointedSystemEmb.indepOver_reflect hD hls0 (hLV i) hUL (g i).toEmb (hR i)
        PU.piece_witnessing (fun s hs => by
          rw [hpiece s hs]; exact Set.subset_iUnion (fun i => (g i).onVertex s '' R i s hs) i)
        t _ (by rw [show (g i).toEmb.onVertex t = (g i).onVertex t from rfl, hFF']; exact hF)
    have := (PointedSystemMap.preservesRelIndep K D hD hls0 (hLV i) hZL (h i)).image hF'
    rw [← hFF', Set.image_image]
    have heq : (fun x => e.onVertex t ((g i).onVertex t x)) = (h i).toEmb.onVertex t :=
      funext fun x => hv' i t x
    rw [heq]; exact this
  obtain ⟨Q, hQ, hRQ⟩ := infra_11_4_extend_of_preserves K D hD hls0 U Z PU PZ hUL hZL e hpres
    U.piece PU.piece_witnessing
  let w : PointedSystemMap PU PZ :=
    { onVertex := v
      onVertex_strong := hvs
      comm := e.comm
      pointed := e.pointed
      extends_witness := ⟨U.piece, Q, PU.piece_witnessing, hQ, hRQ⟩ }
  exact ⟨w, fun i t => hv t i⟩

end
end AEC

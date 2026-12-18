/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import Mathlib.Combinatorics.Matroid.Rank.Cardinal
public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma115
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part4CriterionFwd
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part4ExtendOfPreserves
public import LeanPool.AbstractElementaryCategoricity.Section2.ChainLift

/-!
# Lemma 11.5, unions of chains: support

Shared facts for the union clause of Lemma 11.5 (aec.tex 4362, proof 4376–4378): uniform systems
have large vertices (4316), directed unions of relatively independent sets, arrows preserve and
reflect relative independence (Lemma 11.4), the identity at a stage of a chain, and the lift out of
a componentwise union of a chain of strong embeddings (Lemma 2.1, `directLimit_in_class`).
No statement of the paper is changed here.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- Uniform systems at a level `µ ≥ λ₀` have all vertices of size at least `λ₀`: the root piece has
size `µ` and embeds in every vertex (aec.tex 4316 "All model sizes exceed the threshold"). -/
theorem GeometricSystem.UniformAt.largeVertices {K : AbstractElementaryClass.{u}}
    {D : MinimalData K}
    {n : ℕ} {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} {μ : Cardinal.{u}}
    (hX : X.UniformAt μ) (hμ : D.lam0 ≤ μ) : X.LargeVertices D := by
  intro t
  have h0 : ∅ ∈ L := X.admissible.empty_mem
  have hp : #(X.piece ∅ h0) = μ := (X.piece_card ∅ h0).trans (hX.2 ∅ h0)
  refine hμ.trans (hp ▸ ?_)
  change #(X.piece ∅ h0) ≤ #(X.vertex t).carrier
  exact (Cardinal.mk_subtype_le _).trans
    (Cardinal.mk_le_of_injective (X.le (Finset.empty_subset t)).injective)

/-- A directed union of relatively independent sets is relatively independent (relative
independence is finitary, aec.tex 4338 "each finite tuple"). -/
theorem GeometricSystem.IndepOver.iUnion {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} {t : Finset (Fin n)} {ι : Type*}
    {F : ι → Set (X.vertex t).carrier} (hdir : Directed (· ⊆ ·) F)
    (hF : ∀ a, X.IndepOver t (F a)) : X.IndepOver t (⋃ a, F a) := by
  classical
  refine ⟨Set.iUnion_subset fun a => (hF a).1,
    Set.disjoint_iUnion_left.2 fun a => (hF a).2.1, fun G hG hGfin J hJ hJfin hJi => ?_⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : G = ∅ := Set.subset_empty_iff.1 (hG.trans (by simp))
    subst this
    simpa using hJi
  · obtain ⟨a, ha⟩ := hdir.exists_mem_subset_of_finset_subset_biUnion
      (s := hGfin.toFinset) (by simpa using hG)
    exact (hF a).2.2 G (by simpa using ha) hGfin J hJ hJfin hJi

/-- The arrows of `G_L` preserve relative independence (Lemma 11.4, aec.tex 4356). -/
theorem PointedSystemMap.preservesRelIndep (K : AbstractElementaryClass.{u})
    [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} {PX : X.IsPointed D}
    {PY : Y.IsPointed D} (hX : X.LargeVertices D) (hY : Y.LargeVertices D)
    (f : PointedSystemMap PX PY) : f.toEmb.PreservesRelIndep := by
  refine infra_11_4_criterion_fwd K D hD hls0 X Y PX PY hX hY f.toEmb ?_
  obtain ⟨R0, Q0, hR0, hQ0, h0⟩ := f.extends_witness
  exact ⟨R0, Q0, hR0, hQ0, h0⟩

/-- Arrows reflect relative independence along partitions that extend (aec.tex 4378 "a finite
tuple independent over the lower span of the union is independent over the lower span at any
stage containing it"). -/
theorem PointedSystemEmb.indepOver_reflect {K : AbstractElementaryClass.{u}}
    [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} {PX : X.IsPointed D}
    {PY : Y.IsPointed D} (hX : X.LargeVertices D) (hY : Y.LargeVertices D)
    (f : PointedSystemEmb PX PY) {R : ∀ s, s ∈ L → Set (X.vertex s).carrier}
    {Q : ∀ s, s ∈ L → Set (Y.vertex s).carrier} (hR : X.IsWitnessingPartition R)
    (hQ : Y.IsWitnessingPartition Q) (hRQ : ∀ s (hs : s ∈ L), f.onVertex s '' R s hs ⊆ Q s hs)
    (t : Finset (Fin n)) (F : Set (X.vertex t).carrier)
    (hF : Y.IndepOver t (f.onVertex t '' F)) : X.IndepOver t F := by
  set Mx := PX.mat hD hls0 hX t
  set My := PY.mat hD hls0 hY t
  set g := f.onVertex t
  have hMx : Mx = My.comap g := f.mat_comap hD hls0 hX hY t
  set CX := X.piecesStrictBelow R t
  set CY := Y.piecesStrictBelow Q t
  have hAY : g '' CX ⊆ CY := by
    rintro _ ⟨_, ⟨u, hu, hut, z, hz, rfl⟩, rfl⟩
    exact ⟨u, hu, hut, f.onVertex u z, hRQ u hu ⟨z, hz, rfl⟩,
      (DFunLike.congr_fun (f.comm (le_of_lt hut)) z).symm⟩
  have hCXI : Mx.Indep CX := (PX.strictBelow_indep hD hls0 hX hR t).subset (X.strictBelow_subset
    R t)
  have hCYI : My.Indep CY := (PY.strictBelow_indep hD hls0 hY hQ t).subset (Y.strictBelow_subset
    Q t)
  rw [PY.indepOver_iff_strict hD hls0 hY hQ t] at hF
  rw [PX.indepOver_iff_strict hD hls0 hX hR t]
  obtain ⟨hdisj, hind⟩ := hCYI.contract_indep_iff.1 hF
  refine hCXI.contract_indep_iff.2 ⟨?_, ?_⟩
  · exact (Set.disjoint_image_iff g.injective).1 (Set.disjoint_of_subset_right hAY hdisj)
  · rw [hMx, Matroid.indep_comap_image g.injective, Set.image_union]
    exact hind.subset (Set.union_subset_union_right _ hAY)

/-- In a chain of arrows with `f (j ≤ k) ∘ f (i ≤ j) = f (i ≤ k)`, the map at `i ≤ i` is the
identity (it is idempotent and injective). -/
theorem PointedSystemMap.chain_self {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {I : Type u} [Preorder I] {X : I → GeometricSystem K n L}
    {P : ∀ i, (X i).IsPointed D} (f : ∀ {i j : I}, i ≤ j → PointedSystemMap (P i) (P j))
    (hf : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) t,
      (f (hij.trans hjk)).onVertex t = ((f hjk).onVertex t).comp ((f hij).onVertex t))
    (i : I) (t : Finset (Fin n)) (x : ((X i).vertex t).carrier) :
    (f (le_refl i)).onVertex t x = x := by
  have h := DFunLike.congr_fun (hf (le_refl i) (le_refl i) t) x
  exact ((f (le_refl i)).onVertex t).injective h.symm

/-- In a pointed system, a relative basis is a base of the matroid contracted by `D_t`. -/
theorem GeometricSystem.IsPointed.isRelBasis_isBase {K : AbstractElementaryClass.{u}}
    [CategoricalUnbounded K] {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (hX : X.LargeVertices D) {t : Finset (Fin n)} {B : Set (X.vertex t).carrier}
    (hB : X.IsRelBasis t B) :
    ((PX.mat hD hls0 hX t).contract (RelativeSpan K X t)).IsBase B := by
  set M := PX.mat hD hls0 hX t
  have hBi := (PX.indepOver_iff hD hls0 hX t B).1 hB.1
  refine hBi.isBase_of_ground_subset_closure ?_
  rw [Matroid.contract_closure_eq, Matroid.contract_ground]
  refine Set.sdiff_subset_sdiff_left ?_
  have hDE := PX.relativeSpan_subset_E hD hls0 hX t
  have hBE : B ⊆ M.E := hB.1.1.trans (by rw [PX.mat_E hD hls0 hX t])
  rw [← PX.pcl_eq hD hls0 hX t (by rw [← PX.mat_E hD hls0 hX t]; exact Set.union_subset hBE hDE),
    ← hB.2, PX.mat_E hD hls0 hX t]

/-- Relative bases at a vertex have the same cardinality (bases of a finitary matroid). -/
theorem GeometricSystem.IsPointed.isRelBasis_card {K : AbstractElementaryClass.{u}}
    [CategoricalUnbounded K] {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (hX : X.LargeVertices D) {t : Finset (Fin n)} {B B' : Set (X.vertex t).carrier}
    (hB : X.IsRelBasis t B) (hB' : X.IsRelBasis t B') : #B = #B' :=
  (PX.isRelBasis_isBase hD hls0 hX hB).cardinalMk_eq (PX.isRelBasis_isBase hD hls0 hX hB')

end
end AEC

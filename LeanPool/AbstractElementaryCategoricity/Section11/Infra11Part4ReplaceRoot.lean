/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma115
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part4ReplaceOne
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5Split

/-!
- result: Lemma 11.4 (Replacement and extension of relative bases), first assertion at the root
  label, for the image of a root basis under a root isomorphism of pointed systems
- excerpt: aec.tex 4354 "Suppose X is a geometric system. For each active s, choose any basis B_s of
  P(X_s) over D_s(X). Then the B_s form a witnessing partition for X." At the root, D_∅(X) is the
  closure of the empty set (4338 "For t = ∅ this is the closure of the empty set in the
  pregeometry"). Proof 4360 "Replacing H_s by any basis of the same flat over its lower span
  preserves both independence and the span of the union."
- use: Theorem 11.9, aec.tex 4480 "If an auxiliary root basis has been chosen, replace the target
  root basis by its image under the prescribed root isomorphism; Lemma 11.4 permits that
  replacement without changing any prescribed nonroot piece."
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The pieces of `Z` with the root piece replaced by `B`. -/
def GeometricSystem.rootReplaced {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} (Z : GeometricSystem K n L) (B : Set (Z.vertex ∅).carrier) :
    ∀ s, s ∈ L → Set (Z.vertex s).carrier :=
  fun s hs => if h : s = ∅ then (by subst h; exact B) else Z.piece s hs

theorem infra_11_4_replace_root (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ →
      ∀ (Z Z' : GeometricSystem K n L) (PZ : Z.IsPointed D) (PZ' : Z'.IsPointed D),
        Z.UniformAt μ → Z'.UniformAt μ →
      ∀ e0 : (Z.vertex ∅).carrier ≃[K.τ] (Z'.vertex ∅).carrier,
        (∀ a, e0 (PZ.copy ∅ a) = PZ'.copy ∅ a) →
        Z'.IsWitnessingPartition (Z'.rootReplaced (e0 '' Z.piece ∅ hL.empty_mem)) := by
  refine ⟨D.lam0, fun μ hμ Z Z' PZ PZ' hZ hZ' e0 he0 => ?_⟩
  have hXZ : Z.LargeVertices D := fun t => infra_11_5_card_vertex hL hZ hμ t
  have hXZ' : Z'.LargeVertices D := fun t => infra_11_5_card_vertex hL hZ' hμ t
  have h0 : (∅ : Finset (Fin n)) ∈ L := hL.empty_mem
  set A := Z.piece ∅ h0
  set B := e0 '' A
  set M := PZ.mat hD hls0 hXZ ∅
  set M' := PZ'.mat hD hls0 hXZ' ∅
  have hcomp : e0.toEmbedding.comp (PZ.copy ∅) = PZ'.copy ∅ := by
    ext a; exact he0 a
  have hMM : M = M'.comap e0.toEmbedding :=
    pointMatroid_comap K D hD hls0 _ _ _ _ _ (Z.inK ∅) (Z'.inK ∅) (PZ.copy_strong ∅)
      (PZ'.copy_strong ∅) (strong_of_equiv K e0 (Z.inK ∅)) hcomp (hXZ ∅) (hXZ' ∅)
  -- the root piece is a basis of P(Z_∅)
  have hbelow : Z.piecesBelow Z.piece ∅ = A := by
    ext y
    constructor
    · rintro ⟨w, hw, hw0, z, hz, rfl⟩
      obtain rfl := Finset.subset_empty.1 hw0
      rw [Z.le_refl]; exact hz
    · intro hy
      exact ⟨∅, h0, subset_rfl, y, hy, by rw [Z.le_refl]; rfl⟩
  have hAI : M.Indep A := by
    have hMt := PZ.mat_le hD hls0 hXZ (Finset.subset_univ (∅ : Finset (Fin n)))
    change (PZ.mat hD hls0 hXZ ∅).Indep A
    rw [hMt, Matroid.indep_comap_image (Z.le _).injective]
    refine Matroid.indep_of_forall_finite_subset_indep _ fun S hS hSf => ?_
    refine ((PZ.indep_iff hD hls0 hXZ _ S).1 (PZ.piece_witnessing.2.1 S hSf ?_)).2
    intro y hy
    obtain ⟨a, ha, rfl⟩ := hS hy
    exact ⟨∅, h0, a, ha, rfl⟩
  have hAspan : M.closure A = M.E := by
    rw [PZ.mat_E hD hls0 hXZ ∅, PZ.inP_eq_closure hD hls0 hXZ PZ.piece_witnessing ∅, hbelow]
  have hBI : M'.Indep B := by
    have := hAI
    rw [hMM, Matroid.indep_comap_image e0.toEmbedding.injective] at this; exact this
  have hBspan : M'.closure B = M'.E := by
    have h1 := hAspan
    rw [hMM, Matroid.comap_closure_eq, Matroid.comap_ground_eq] at h1
    exact Set.preimage_injective.2 e0.surjective h1
  -- the relative span at the root is the closure of the empty set
  have hrs : RelativeSpan K Z' ∅ = M'.closure ∅ := by
    have hg : {y : (Z'.vertex ∅).carrier | ∃ r, ∃ hrt : r ⊂ ∅, ∃ z, z ∈ Z'.inP r ∧
        Z'.le (le_of_lt hrt) z = y} = ∅ := by
      ext y; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨r, hrt, -⟩; exact Finset.not_ssubset_empty r hrt
    unfold RelativeSpan
    rw [hg]
    exact PZ'.pcl_eq hD hls0 hXZ' ∅ (Set.empty_subset _)
  have hrel : Z'.IsRelBasis ∅ B := by
    refine ⟨(PZ'.indepOver_iff hD hls0 hXZ' ∅ B).2 ?_, ?_⟩
    · rw [hrs, (M'.empty_indep.isBasis_closure).contract_indep_iff, Set.union_empty]
      exact ⟨hBI, hBI.disjoint_loops.symm⟩
    · rw [hrs, PZ'.pcl_eq hD hls0 hXZ' ∅, M'.closure_union_closure_right_eq, Set.union_empty,
        hBspan, PZ'.mat_E]
      exact Set.union_subset (by rw [← PZ'.mat_E hD hls0 hXZ' ∅]; exact hBI.subset_ground)
        (by rw [← PZ'.mat_E hD hls0 hXZ' ∅]; exact M'.closure_subset_ground _)
  have heq : Z'.rootReplaced B = Z'.replacePiece Z'.piece ∅ B := by
    funext w hw
    by_cases h : w = ∅
    · subst h; simp [GeometricSystem.rootReplaced, GeometricSystem.replacePiece]
    · simp [GeometricSystem.rootReplaced, GeometricSystem.replacePiece, h]
  rw [heq]
  exact infra_11_4_replace_one K D hD hls0 Z' PZ' hXZ' Z'.piece PZ'.piece_witnessing ∅ h0 B hrel

end
end AEC

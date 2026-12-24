/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5IndepSubset
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5Forces

/-!
# Bases of the point geometry

A set of points whose finite subsets are independent extends to a basis of `P(M)`: a set whose
finite subsets are independent and whose closure is the whole point set (Zorn; finite
character). Used for zero-axis geometric systems (aec.tex 4332 "a basis partition", Lemma 11.4
"choose any basis").
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- A singleton is independent exactly when it is a point. -/
theorem pointIndep_singleton_iff {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (hD : D.ProductAxioms) (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (x : M.carrier) :
    pointIndep D M incl {x} ↔ InPointSet D M incl x := by
  constructor
  · rintro ⟨ys, hI, hys⟩
    exact hI.inP x ((hys x).mp rfl)
  · intro hx
    exact ⟨[x], finiteIndependent_singleton D hD M incl hM hx, fun z => by simp⟩

/-- Every finitely independent set of points extends to a basis of the point geometry. -/
theorem exists_point_basis (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) (A : Set M.carrier)
    (hA : ∀ F : Set M.carrier, F.Finite → F ⊆ A → pointIndep D M incl F) :
    ∃ Q : Set M.carrier, A ⊆ Q ∧
      (∀ F : Set M.carrier, F.Finite → F ⊆ Q → pointIndep D M incl F) ∧
      {x | InPointSet D M incl x} = PointClosureOf (pointIndep D M incl) Q := by
  classical
  let S : Set (Set M.carrier) :=
    {Q | ∀ F : Set M.carrier, F.Finite → F ⊆ Q → pointIndep D M incl F}
  obtain ⟨Q, hAQ, hmax⟩ := zorn_subset_nonempty S (fun c hcS hc hne => by
    refine ⟨⋃₀ c, fun F hF hFc => ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    obtain ⟨t, htc, hFt⟩ :=
      DirectedOn.exists_mem_subset_of_finite_of_subset_sUnion hne hc.directedOn hF hFc
    exact hcS htc F hF hFt) A hA
  have hQ : Q ∈ S := hmax.prop
  refine ⟨Q, hAQ, hQ, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, PointClosureOf]
  constructor
  · intro hx
    have hx1 : pointIndep D M incl {x} := (pointIndep_singleton_iff D hD M incl hM x).mpr hx
    refine ⟨hx1, ?_⟩
    by_cases hxQ : x ∈ Q
    · refine ⟨{x}, by simpa using hxQ, Set.finite_singleton x, {x}, ⟨subset_rfl, hx1, ?_⟩, ?_⟩
      · intro y hy hext
        exact hext.1 hy
      · intro hext
        exact hext.1 rfl
    · -- maximality: some finite subset of `insert x Q` is dependent
      have hnot : insert x Q ∉ S := by
        intro hins
        exact hxQ (hmax.2 hins (Set.subset_insert x Q) (Set.mem_insert x Q))
      simp only [S, Set.mem_ofPred_eq, not_forall] at hnot
      obtain ⟨F, hF, hFsub, hdep⟩ := hnot
      let F' := F \ {x}
      have hF' : F'.Finite := hF.sdiff
      have hF'Q : F' ⊆ Q := by
        intro y hy
        rcases hFsub hy.1 with h | h
        · exact absurd h hy.2
        · exact h
      have hIF' : pointIndep D M incl F' := hQ F' hF' hF'Q
      refine ⟨F', hF'Q, hF', F', ⟨subset_rfl, hIF', fun y hy hext => hext.1 hy⟩, ?_⟩
      intro hext
      apply hdep
      refine infra_10_5_indep_subset K D hD M incl hM hstrong hcard hls0 ?_ hext.2
      intro y hy
      by_cases hyx : y = x
      · exact Or.inl hyx
      · exact Or.inr ⟨hy, hyx⟩
  · rintro ⟨hx1, -⟩
    exact (pointIndep_singleton_iff D hD M incl hM x).mp hx1

end
end AEC

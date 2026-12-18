/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma114Support

/-!
- result: Lemma 11.4 (Replacement and extension of relative bases), extending to a relative basis
- excerpt: aec.tex 4364 "Extend it to a relative basis B_s ∪ C_s of P(Y_s) over D_s(Y)."
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_4_extend_relbasis (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L) (PX : X.IsPointed D)
    (hX : X.LargeVertices D) (t : Finset (Fin n)) (F : Set (X.vertex t).carrier)
    (hF : X.IndepOver t F) :
    ∃ B, F ⊆ B ∧ X.IsRelBasis t B := by
  -- aec.tex 4364 "Extend it to a relative basis": relative independence is independence in the
  -- contraction by `D_t(X)` (`indepOver_iff`); extend to a base of the contraction.
  set M := PX.mat hD hls0 hX t
  set Dt := RelativeSpan K X t
  have hDE : Dt ⊆ M.E := PX.relativeSpan_subset_E hD hls0 hX t
  obtain ⟨B, hBase, hFB⟩ := ((PX.indepOver_iff hD hls0 hX t F).1 hF).exists_isBase_superset
  have hBind : X.IndepOver t B := (PX.indepOver_iff hD hls0 hX t B).2 hBase.indep
  refine ⟨B, hFB, hBind, ?_⟩
  have hBE : B ⊆ M.E := hBase.subset_ground.trans Set.sdiff_subset
  rw [PX.pcl_eq hD hls0 hX t (by rw [← PX.mat_E hD hls0 hX t]; exact Set.union_subset hBE hDE),
    ← PX.mat_E hD hls0 hX t]
  refine (M.closure_subset_ground _).antisymm' fun x hx => ?_
  by_cases hxD : x ∈ Dt
  · exact M.subset_closure _ (Set.union_subset hBE hDE) (Or.inr hxD)
  · have h1 : x ∈ (M.contract Dt).closure B := by
      rw [hBase.closure_eq]; exact ⟨hx, hxD⟩
    rw [Matroid.contract_closure_eq] at h1
    exact h1.1

end
end AEC

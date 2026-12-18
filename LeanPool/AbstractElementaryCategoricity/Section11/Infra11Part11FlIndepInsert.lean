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
- source: source/openai-tex/build/sections/11-geometric-systems.tex:725-727
- step: adding a point outside cl(A ∪ D_s) to a finite set independent over D_s keeps it
  independent over D_s.
- excerpt: aec.tex 4456 "The latter flat has relative rank at most |c|, whereas the tuple has
  relative rank m > |c|."; 4338 "each finite tuple from P(X_t) independent over D_t(X)"
- note: proved (Dec 15). Stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of
  `infra_11_11_fl_approx` (see HOLES-NOTES "infra_11_11_fl_approx split").
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Exchange step for relative independence (aec.tex 4338, 4456). -/
theorem infra_11_11_fl_indep_insert (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (s : Finset (Fin n)) (A : Set (X.vertex s).carrier) (_hA : A.Finite) (hind : X.IndepOver s A)
    (x : (X.vertex s).carrier) (hx : x ∈ X.inP s)
    (hncl : ¬ InClosure (X.indep s) (A ∪ RelativeSpan K X s) x) :
    x ∉ A ∧ X.IndepOver s (insert x A) := by
  classical
  have hX : X.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PX.copy t).injective
  have hRS := PX.relativeSpan_subset_E hD hls0 hX s
  have hAE : A ⊆ (PX.mat hD hls0 hX s).E := by rw [PX.mat_E hD hls0 hX s]; exact hind.1
  have hU : A ∪ RelativeSpan K X s ⊆ (PX.mat hD hls0 hX s).E := Set.union_subset hAE hRS
  have hcD : A ∪ RelativeSpan K X s ⊆ X.inP s := by
    rw [← PX.mat_E hD hls0 hX s]; exact hU
  have hnot : x ∉ (PX.mat hD hls0 hX s).closure (A ∪ RelativeSpan K X s) := by
    intro h
    rw [← PX.pcl_eq hD hls0 hX s hcD] at h
    exact hncl h.2
  have hxA : x ∉ A := fun h => hnot ((PX.mat hD hls0 hX s).subset_closure _ hU (Or.inl h))
  have hxR : x ∉ RelativeSpan K X s :=
    fun h => hnot ((PX.mat hD hls0 hX s).subset_closure _ hU (Or.inr h))
  refine ⟨hxA, ?_⟩
  have hMA := (PX.indepOver_iff hD hls0 hX s A).1 hind
  rw [PX.indepOver_iff hD hls0 hX s, hMA.insert_indep_iff_of_notMem hxA]
  refine ⟨?_, ?_⟩
  · rw [Matroid.contract_ground, PX.mat_E hD hls0 hX s]; exact ⟨hx, hxR⟩
  · rw [Matroid.contract_closure_eq]; exact fun h => hnot h.1

end
end AEC

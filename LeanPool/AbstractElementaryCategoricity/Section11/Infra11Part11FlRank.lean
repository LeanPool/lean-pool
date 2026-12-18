/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma114
public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma114Support

/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:725-728
- step: rank: |c|+1 distinct coordinates independent over D_s(V) cannot all lie in cl(c ∪ D_s(V)).
- excerpt: aec.tex 4656 "The latter flat has relative rank at most |c|, whereas the tuple has
  relative rank m > |c|. This contradiction proves that the free lift is fresh."
- note: proved (Dec 15); takes `hc` (c ⊆ P(V_s), as in aec.tex 4650 "c ⊆ P(V_s)"). Split (Dec 15),
  REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_free_lift` by the paragraphs of the proof of
  Claim 11.11 (aec.tex 4648-4658). Route: the point matroid of the vertex contracted by D_s(V)
  (IsPointed.mat, indepOver_iff); an independent set inside the closure of c has at most |c|
  elements.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The relative-rank contradiction (aec.tex 4656). -/
theorem infra_11_11_fl_rank (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {V : GeometricSystem K n L} (PV : V.IsPointed D)
    (s : Finset (Fin n)) (j : ℕ) (c : Fin j → (V.vertex s).carrier)
    (a : Fin (j + 1) → (V.vertex s).carrier) (hinj : Function.Injective a)
    (hind : V.IndepOver s (Set.range a))
    (hc : ∀ l, c l ∈ V.inP s)
    (hcl : ∀ i, InClosure (V.indep s) (Set.range c ∪ RelativeSpan K V s) (a i)) : False := by
  classical
  have hV : V.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PV.copy t).injective
  have hMC := (PV.indepOver_iff hD hls0 hV s (Set.range a)).1 hind
  have hsub : Set.range a ⊆
      ((PV.mat hD hls0 hV s).contract (RelativeSpan K V s)).closure (Set.range c) := by
    rintro _ ⟨i, rfl⟩
    rw [Matroid.contract_closure_eq]
    refine ⟨?_, fun hD' => Set.disjoint_left.1 hind.2.1 ⟨i, rfl⟩ hD'⟩
    have hpt : a i ∈ V.inP s := hind.1 ⟨i, rfl⟩
    have hsing : V.indep s {a i} := by
      rw [V.span s] at hpt
      exact hpt.1
    have hcD : Set.range c ∪ RelativeSpan K V s ⊆ V.inP s :=
      Set.union_subset
        (by
          rintro _ ⟨l, rfl⟩
          exact hc l)
        ((PV.relativeSpan_subset_E hD hls0 hV s).trans (PV.mat_E hD hls0 hV s).le)
    rw [← PV.pcl_eq hD hls0 hV s hcD]
    exact ⟨hsing, hcl i⟩
  have h1 := hMC.encard_le_eRk_of_subset hsub
  rw [Matroid.eRk_closure_eq] at h1
  have h2 := h1.trans (Matroid.eRk_le_encard _ _)
  have h3 : (Set.range a).encard = ((j + 1 : ℕ) : ℕ∞) := by
    rw [hinj.encard_range]
    simp
  have h4 : (Set.range c).encard ≤ (j : ℕ∞) := by
    rw [← Set.image_univ]
    refine (Set.encard_image_le c _).trans ?_
    simp
  rw [h3] at h2
  have h5 := h2.trans h4
  norm_cast at h5
  omega

end
end AEC

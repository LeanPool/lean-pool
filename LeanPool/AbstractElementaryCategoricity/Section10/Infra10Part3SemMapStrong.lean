/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.SemProduct
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part3SemTransferBwd
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part3SemTransferFwd
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:112-113
- step: product clause (map_strong): strong embeddings over M₀ preserve and reflect products.
- excerpt: aec.tex 3963 "The embeddings into that section preserve their types over $ M_{0}.$ ...
  Strong embeddings over $ M_{0}$ preserve and reflect both membership in P and finite
  independence."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): one of the six product clauses of Definition 10.3
  (`MinimalData.ProductAxioms`), proved for the products `MinimalData.SemProduct` built as in
  Proposition 6.12, so that Theorem 14.5 has minimal data with the product clauses
  (`infra_14_5_point_data`).
- note: proof: preservation reads the same section inside the larger model; reflection takes a
  Löwenheim-Skolem section of the smaller model around M₀ and the entries, puts both sections in a
  third section of size λ₀ (aec.tex 3963 "Two sections lie in a third section of size \(λ_{0},\) by
  the Löwenheim--Skolem axiom and coherence"), and moves the product through it
  (`infra_10_3_sem_transfer_fwd`, `infra_10_3_sem_transfer_bwd`).
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): takes `hreal : D.RealizesStrong` (realization of p₀
  does not depend on the section, aec.tex 3963), supplied by `infra_10_3_data`; without it the
  clause fails for arbitrary minimal data.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_3_sem_map_strong (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (M N : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier M.carrier)
      (g : Language.Embedding K.τ M.carrier N.carrier) (xs : List M.carrier),
      K.Mem M → K.Mem N → K.Strong f → K.Strong g →
      (D.SemProduct M f xs ↔ D.SemProduct N (g.comp f) (xs.map g)) := by
  intro M N f g xs hM hN hf hg
  have hcl := hD0.closedLevel
  constructor
  · rintro (rfl | ⟨S, s, fS, ys, hS, hs, hfS, hSc, hsf, hp, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨S, g.comp s, fS, ys, hS, K.strong_trans _ _ hs hg, hfS, hSc, fun m => ?_,
        hp, ?_⟩
      · change g (s (fS m)) = g (f m)
        rw [hsf]
      · rw [List.map_map]
        rfl
  · rintro (h0 | ⟨S, s, fS, ys, hS, hs, hfS, hSc, hsf, hp, hys⟩)
    · exact Or.inl (List.map_eq_nil_iff.mp h0)
    · have hMc : D.lam0 ≤ Model.card M := by
        rw [← D.card_eq]
        exact Cardinal.mk_le_of_injective f.injective
      obtain ⟨S', s', hS', hs', hS'c, hcov⟩ := exists_strong_hull_exact_card K D.lam0
        hcl.ls_lt.le hcl.inf M hM hMc (Set.range f ∪ {x | x ∈ xs}) (by
          refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hcl.inf ?_ ?_)
          · exact Cardinal.mk_range_le.trans D.card_eq.le
          · exact (Set.Finite.mk_lt_aleph0 (List.finite_toSet xs)).le.trans hcl.inf)
      have c1 : ∀ m, ∃ y, s' y = f m := fun m => hcov _ (Or.inl ⟨m, rfl⟩)
      have c2 : ∀ x ∈ xs, ∃ y, s' y = x := fun x hx => hcov _ (Or.inr hx)
      have hf'' : ∀ m, s' (factorEmbedding f s' c1 m) = f m :=
        fun m => congrArg (fun e => e m) (factorEmbedding_comp f s' c1)
      have hf''s : K.Strong (factorEmbedding f s' c1) := strongFactorEmbedding f s' hf hs' c1
      have lift : ∀ l : List M.carrier, (∀ x ∈ l, ∃ y, s' y = x) →
          ∃ zs : List S'.carrier, zs.map s' = l := by
        intro l
        induction l with
        | nil => exact fun _ => ⟨[], rfl⟩
        | cons x t ih =>
          intro hl
          obtain ⟨y, hy⟩ := hl x (by simp)
          obtain ⟨zs, hzs⟩ := ih (fun z hz => hl z (by simp [hz]))
          exact ⟨y :: zs, by simp [hy, hzs]⟩
      obtain ⟨zs, hzs⟩ := lift xs c2
      obtain ⟨Tm, u, a, b, hTm, hu, ha, hb, hTmc, eu1, eu2⟩ :=
        exists_section_two K D.lam0 hcl.ls_lt.le hcl.inf hN s (g.comp s') hs
          (K.strong_trans _ _ hs' hg) hSc hS'c
      have hp1 := infra_10_3_sem_transfer_fwd K D hD0 hreal S Tm fS a ys hS hTm hfS ha hSc
        hTmc hp
      have hab : a.comp fS = b.comp (factorEmbedding f s' c1) := by
        ext m
        apply u.injective
        change u (a (fS m)) = u (b (factorEmbedding f s' c1 m))
        rw [eu1, eu2, hsf]
        change g (f m) = g (s' (factorEmbedding f s' c1 m))
        rw [hf'']
      have e1 : (ys.map a).map u = xs.map g := by
        rw [List.map_map, ← hys]
        congr 1
        funext x
        exact eu1 x
      have e2 : (zs.map b).map u = xs.map g := by
        rw [List.map_map, ← hzs, List.map_map]
        congr 1
        funext x
        exact eu2 x
      have hlist : ys.map a = zs.map b := List.map_injective_iff.mpr u.injective (e1.trans e2.symm)
      rw [hab, hlist] at hp1
      have hp2 := infra_10_3_sem_transfer_bwd K D hD0 hreal S' Tm (factorEmbedding f s' c1) b zs
        hS' hTm hf''s hb hp1
      exact Or.inr ⟨S', s', factorEmbedding f s' c1, zs, hS', hs', hf''s, hS'c, hf'', hp2, hzs⟩

end
end AEC

/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sIdTesting

/-!
- result: Proposition 7.5 (3), arbitrary working scheme
- step: type-identifying amalgamation at one level
- excerpt: aec.tex 2904 "Type-identifying amalgamation brings W and the actual coupling into a
  common extension, identifying x and b over X."
- note: piece of `infra_75s_pf_product`; scheme form of `infra_78_same_level_type_amalgam` (the
  Galois witness compressed into one level-κ object by the mixed downward clause, as in
  `exists_level_copy`). Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Type-identifying amalgamation at one level (any scheme).** Two tuples over `A` hosted at the
level `κ` of `A` with the same Galois type have a level-`κ` amalgam identifying them. -/
theorem infra_75s_type_amalgam {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {κ : Cardinal.{u}} {hκ : κ ∈ W.eligible}
    {A : W.Object κ hκ} {idx : Type u}
    (t1 t2 : TupleOver K S W hκ A) (e1 : t1.idx ≃ idx) (e2 : t2.idx ≃ idx)
    (h1 : t1.ν = κ) (h2 : t2.ν = κ) (hS : SameGaloisType t1 t2 e1 e2) :
    ∃ (top : W.Object κ hκ)
      (f1 : SystemArrow K S (W.asSystem t1.hν t1.host) (W.asSystem hκ top))
      (f2 : SystemArrow K S (W.asSystem t2.hν t2.host) (W.asSystem hκ top)),
      W.permitted (X := t1.host) (Y := top) f1 ∧
      W.permitted (X := t2.host) (Y := top) f2 ∧
      (∀ v, (f1.onVertex v).comp (t1.incl.onVertex v) =
        (f2.onVertex v).comp (t2.incl.onVertex v)) ∧
      ∀ i : idx,
        (⟨(t1.val (e1.symm i)).1,
            f1.onVertex (t1.val (e1.symm i)).1 (t1.val (e1.symm i)).2⟩ :
          Occurrence K S (W.asSystem hκ top)) =
        ⟨(t2.val (e2.symm i)).1,
            f2.onVertex (t2.val (e2.symm i)).1 (t2.val (e2.symm i)).2⟩ := by
  classical
  rcases t1 with ⟨ν1, hν1, H1, i1, hi1, x1, v1⟩
  rcases t2 with ⟨ν2, hν2, H2, i2, hi2, x2, v2⟩
  simp only at h1 h2
  subst h1 h2
  obtain ⟨ρ, hρ, H, g1, g2, hg1, hg2, hc, hv⟩ := hS
  by_cases hV : Nonempty S.Vertex
  · obtain ⟨v0⟩ := hV
    have hle : ν2 ≤ ρ := by
      have a := W.vertex_card hκ H1 v0
      have b := W.vertex_card hρ H v0
      exact a.symm.le.trans
        ((Cardinal.mk_le_of_injective (g1.onVertex v0).injective).trans b.le)
    let xs := Sum.elim g1.mapOcc g2.mapOcc
    have hb : #(Occurrence K S (W.asSystem hν1 H1) ⊕ Occurrence K S (W.asSystem hν2 H2)) ≤ ν2 := by
      rw [mk_sum, lift_id, lift_id]
      exact (add_le_add (General.cardOcc H1) (General.cardOcc H2)).trans
        (add_eq_self (W.eligible_infinite _ hκ)).le
    obtain ⟨D, j, hj, hjr⟩ := hW.2.1.downward hρ hκ H _ xs hle hb
    obtain ⟨f1, hf1, hf1c⟩ := infra_79s_factorImage g1 j hg1 hj (fun a => by
      obtain ⟨y, hy⟩ := hjr (.inl a); exact ⟨y, hy⟩)
    obtain ⟨f2, hf2, hf2c⟩ := infra_79s_factorImage g2 j hg2 hj (fun a => by
      obtain ⟨y, hy⟩ := hjr (.inr a); exact ⟨y, hy⟩)
    refine ⟨D, f1, f2, hf1, hf2, fun v => ?_, fun i => ?_⟩
    · ext a
      apply (j.onVertex v).injective
      have h := DFunLike.congr_fun (hc v) a
      have e1 := DFunLike.congr_fun (congrArg (fun g => g.onVertex v) hf1c) (i1.onVertex v a)
      have e2 := DFunLike.congr_fun (congrArg (fun g => g.onVertex v) hf2c) (i2.onVertex v a)
      simp only [SystemArrow.comp, Language.Embedding.comp_apply] at h e1 e2 ⊢
      rw [e1, e2]
      exact h
    · have hinj : ∀ a b : Occurrence K S (W.asSystem hκ D), j.mapOcc a = j.mapOcc b → a = b := by
        rintro ⟨wa, ya⟩ ⟨wb, yb⟩ h
        simp only [SystemArrow.mapOcc, Sigma.mk.inj_iff] at h
        obtain ⟨rfl, h2⟩ := h
        exact congrArg (Sigma.mk wa) ((j.onVertex wa).injective (eq_of_heq h2))
      apply hinj
      have c1 := DFunLike.congr_fun (congrArg (fun g => g.onVertex (v1 (e1.symm i)).1) hf1c)
        (v1 (e1.symm i)).2
      have c2 := DFunLike.congr_fun (congrArg (fun g => g.onVertex (v2 (e2.symm i)).1) hf2c)
        (v2 (e2.symm i)).2
      simp only [SystemArrow.comp, Language.Embedding.comp_apply] at c1 c2
      simp only [SystemArrow.mapOcc]
      rw [c1, c2]
      exact hv i
  · have h0 : #PEmpty.{u + 1} < ν2 := by
      rw [mk_eq_zero]; exact aleph0_pos.trans_le (W.eligible_infinite _ hκ)
    obtain ⟨ψ, hψ, -⟩ := (W.diagram_iso H2 H1 _ _ h0).1 (W.diagram_empty H2 H1)
    exact ⟨H1, SystemArrow.refl _, ψ, W.structural_iso _ _ _ (W.isStructIso_refl _),
      W.structural_iso _ _ ψ hψ, fun v => (hV ⟨v⟩).elim,
      fun i => (hV ⟨(v1 (e1.symm i)).1⟩).elim⟩

end
end AEC

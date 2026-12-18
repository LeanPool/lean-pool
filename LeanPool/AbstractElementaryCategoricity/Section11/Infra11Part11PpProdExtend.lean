/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11TypeBridge

/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:730-731
- step: Realize a finite product successively by free lifts: one more factor of the tied product.
- excerpt: aec.tex 4462 "Realize a finite product successively by free lifts along a chain of
  extensions."; Proposition 6.12 (aec.tex 2733) "realize p in an extension B ≥ A and then realize
  q^B in a further extension. The joint type of (x, y) over A, denoted p ⊗ q".
- note: route: `IsFiniteProductTied (k+1)` unfolds with `left` the old tuple of `c` over `X` (host
  `Y'`, by `hprev`), `IsProductTied` with `x := left` (SameGaloisType.refl) and `y` the lifted
  coordinate (`hlift`); the joint `x.join y` and the new tuple of `Fin.lastCases d (geo'' ∘ c)`
  have the same host `Y''` and the same values (`infra_11_11_occ_map` for the old coordinates), so
  they have one type by the identity arrows. Indices are matched by `finSumFinEquiv`-style
  equivalences through simp lemmas.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_11_pp_prod_extend (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (X Y Y' Y'' : W.Object μ hμ)
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf)
    (sf' : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y'))
    (hsf' : W.permitted (X := X) (Y := Y') sf')
    (g : SystemArrow K S (W.asSystem _ Y') (W.asSystem _ Y''))
    (hg : W.permitted (X := Y') (Y := Y'') g)
    (geo'' : GeometricArrow K (Gd.G Y') (Gd.G Y''))
    (hface'' : SchemeFacesAgree geo'' g (Gd.F Y') (Gd.F Y''))
    (k : ℕ) (labs : Fin (k + 1) → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b : ∀ i, ((Gd.G Y).vertex (labs i)).carrier)
    (c : ∀ i : Fin k, ((Gd.G Y').vertex (labs i.castSucc)).carrier)
    (d : ((Gd.G Y'').vertex (labs (Fin.last k))).carrier)
    (hprev : General.IsFiniteProductTied k
      (fun i => (freshList sf hsf (Gd.F Y) (fun j : ULift.{u} (Fin k) => (fun i =>
        labs (Fin.castSucc i)) j.down)
          (fun j => (fun i => hlabs (Fin.castSucc i)) j.down) (fun j => (fun i =>
            b (Fin.castSucc i)) j.down)).one (ULift.up i))
      ((freshList sf' hsf' (Gd.F Y') (fun j : ULift.{u} (Fin k) => (fun i =>
        labs (Fin.castSucc i)) j.down)
          (fun j => (fun i => hlabs (Fin.castSucc i)) j.down) (fun j =>
            c j.down)).subConcat k ULift.up)
      (Equiv.refl _))
    (hlift : General.IsTiedFree sf'
      (asTuple sf hsf (fun _ : PUnit.{u+1} => (Gd.F Y).toOccurrence (⟨labs (Fin.last k),
        hlabs (Fin.last k), b (Fin.last k)⟩ : Coordinate (Gd.G Y))))
      (asTuple g hg (fun _ : PUnit.{u+1} => (Gd.F Y'').toOccurrence (⟨labs (Fin.last k),
        hlabs (Fin.last k), d⟩ : Coordinate (Gd.G Y''))))
      (Equiv.refl _)) :
    General.IsFiniteProductTied (k + 1)
      (fun i => (freshList sf hsf (Gd.F Y) (fun j : ULift.{u} (Fin (k + 1)) => labs j.down)
          (fun j => hlabs j.down) (fun j => b j.down)).one (ULift.up i))
      ((freshList (SystemArrow.comp sf' g) (W.comp sf' g hsf' hg) (Gd.F Y'') (fun j : ULift.{u}
        (Fin (k + 1)) => labs j.down)
          (fun j => hlabs j.down) (fun j => (Fin.lastCases (motive := fun i =>
            ((Gd.G Y'').vertex (labs i)).carrier) d (fun i =>
            geo''.onVertex (labs (Fin.castSucc i)) (c i))) j.down)).subConcat (k + 1) ULift.up)
      (Equiv.refl _) := by
  let e : (Σ _ : Fin k, PUnit.{u+1}) ⊕ PUnit.{u+1} ≃ (Σ _ : Fin (k + 1), PUnit.{u+1}) :=
    { toFun := Sum.elim (fun p => ⟨p.1.castSucc, PUnit.unit⟩) (fun _ => ⟨Fin.last k, PUnit.unit⟩)
      invFun := fun p => Fin.lastCases (motive := fun _ => (Σ _ : Fin k, PUnit.{u+1}) ⊕ PUnit.{u+1})
        (Sum.inr PUnit.unit) (fun j => Sum.inl ⟨j, PUnit.unit⟩) p.1
      left_inv := by rintro (⟨j, ⟨⟩⟩ | ⟨⟩) <;> simp
      right_inv := by
        rintro ⟨j, ⟨⟩⟩
        induction j using Fin.lastCases <;> simp }
  have hperm : W.permitted (X := Y'') (Y := Y'') (SystemArrow.refl (W.asSystem hμ Y'')) :=
    W.structural_iso Y'' Y'' (SystemArrow.refl _) (W.isStructIso_refl Y'')
  let tc := (freshList sf' hsf' (Gd.F Y') (fun j : ULift.{u} (Fin k) => labs j.down.castSucc)
      (fun j => hlabs j.down.castSucc) (fun j => c j.down)).subConcat k ULift.up
  refine ⟨tc, Equiv.refl _, hprev, e, ?_, ?_, ?_⟩
  rotate_left
  · intro i k'
    cases k'
    rfl
  · intro k'
    cases k'
    rfl
  refine ⟨tc, Equiv.refl _, SameGaloisType.refl tc, ?_⟩
  refine ⟨asTuple g hg (fun _ : PUnit.{u+1} => (Gd.F Y'').toOccurrence (⟨labs (Fin.last k),
    hlabs (Fin.last k), d⟩ : Coordinate (Gd.G Y''))), Equiv.refl _, hlift, ?_⟩
  refine ⟨μ, hμ, Y'', SystemArrow.refl _, SystemArrow.refl _, hperm, hperm, fun v => rfl, ?_⟩
  rintro (⟨j, ⟨⟩⟩ | ⟨⟩)
  · change ((Gd.F Y'').toOccurrence (⟨labs j.castSucc, hlabs j.castSucc,
        Fin.lastCases (motive := fun i => ((Gd.G Y'').vertex (labs i)).carrier) d
        (fun i => geo''.onVertex (labs (Fin.castSucc i)) (c i))
          (Fin.castSucc j)⟩ : Coordinate (Gd.G Y'')) : Occurrence K S (W.asSystem hμ Y'')) =
      ⟨((Gd.F Y').toOccurrence (⟨labs j.castSucc, hlabs j.castSucc, c j⟩ : Coordinate (Gd.G Y'))).1,
        g.onVertex _ ((Gd.F Y').toOccurrence
          (⟨labs j.castSucc, hlabs j.castSucc, c j⟩ : Coordinate (Gd.G Y'))).2⟩
    rw [Fin.lastCases_castSucc]
    exact (infra_11_11_occ_map (Gd.F Y') (Gd.F Y'') g (fun t => geo''.onVertex t) hface''
      (⟨labs j.castSucc, hlabs j.castSucc, c j⟩ : Coordinate (Gd.G Y'))).symm
  · change ((Gd.F Y'').toOccurrence (⟨labs (Fin.last k), hlabs (Fin.last k),
        Fin.lastCases (motive := fun i => ((Gd.G Y'').vertex (labs i)).carrier) d
        (fun i => geo''.onVertex (labs (Fin.castSucc i)) (c i))
          (Fin.last k)⟩ : Coordinate (Gd.G Y'')) : Occurrence K S (W.asSystem hμ Y'')) =
      (Gd.F Y'').toOccurrence (⟨labs (Fin.last k), hlabs (Fin.last k), d⟩ : Coordinate (Gd.G Y''))
    rw [Fin.lastCases_last]

end
end AEC

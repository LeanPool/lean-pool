/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbStage
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbFreshStack
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11TypeBridge

/-!
- result: Claim 11.10, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:634-636
- step: the rich leaf: a further rich extension of the end of the branch.
- excerpt: aec.tex 4496 "At every leaf make a further rich extension by Proposition 11.6, so that
  the root has complementary rank µ over the original X_∅."
- note: stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its
  smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The rich leaf (aec.tex 4496): from a stage that has passed every level, a root-rich extension
of `X` with all marked tuples jointly fresh and the diagrams of every level. -/
theorem infra_11_10_tb_leaf_rich {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S}
    {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))} {Gb : GLSchemeBase W D n L}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ} {k : ℕ}
    {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i,
      labs i ∈ L} {w : TbWitness Gb hμ X labs hlabs} {β : Type u} {f : β →
      Occurrence K S (W.asSystem hμ X)}
    {J : Type u} {b : J → Bool}
    (_hD : D.ProductAxioms) (_hls0 : ls K ≤ D.lam0) (hrich : RichExtensionsAt D n L μ)
    (hβ : #β < μ) (a : TbStage w f b) (hdone : a.done = Set.univ) :
    ∃ (V : W.Object μ hμ) (sfV : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ V))
      (gV : GeometricArrow K (Gb.G X) (Gb.G V))
      (mV : ∀ p : J × ULift.{u} (Fin k), ((Gb.G V).vertex (labs p.2.down)).carrier),
      W.permitted (X := X) (Y := V) sfV ∧ gV.IsPointed (Gb.P X) (Gb.P V) ∧ gV.RootRich μ ∧
      JointlyFreshIndexed gV (fun p : J × ULift.{u} (Fin k) => labs p.2.down)
        (fun p => hlabs p.2.down) mV ∧
      ∀ η c, b η = c → TbDiag w f c V sfV (fun i => mV (η, i)) := by
  classical
  have hμinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hlen : #(ULift.{u} (Fin k) ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt hμinf ((by simp : #(ULift.{u} (Fin k)) < ℵ₀).trans_le hμinf) hβ
  -- "At every leaf make a further rich extension by Proposition 11.6" (aec.tex 4496)
  obtain ⟨Y, PY, g0, hY, hgp0, hgr0⟩ := hrich (Gb.G a.V) (Gb.P a.V) (Gb.uniform μ hμ a.V)
  obtain ⟨V, φ, hφp, -, honto⟩ := Gb.realize μ hμ Y PY hY
  obtain ⟨kg, hkg⟩ := GeometricArrow.exists_comp K (Gb.G a.V) Y (Gb.G V) g0 φ
  have hkp : kg.IsPointed (Gb.P a.V) (Gb.P V) := by
    intro t
    rw [hkg, Language.Embedding.comp_assoc, hgp0 t, hφp t]
  have hkr : kg.IsRichExtension μ := GeometricArrow.isRichExtension_comp_iso g0 φ kg hkg honto hgr0
  obtain ⟨sk, hag⟩ := Gb.arrow_exists μ μ hμ hμ a.V V (kg.toPointedSystemMap hkp)
  have hsk : W.permitted (X := a.V) (Y := V) sk :=
    (Gb.permitted_iff μ μ hμ hμ a.V V sk).2 ⟨_, hag⟩
  obtain ⟨gV, hgV⟩ := GeometricArrow.exists_comp K (Gb.G X) (Gb.G a.V) (Gb.G V) a.g kg
  have hgVp : gV.IsPointed (Gb.P X) (Gb.P V) := by
    intro t
    rw [hgV, Language.Embedding.comp_assoc, a.hg t, hkp t]
  -- complementary pieces over X: the old ones carried forward and the new rich ones
  have hpe : IsPieceExtension kg (fun s hs => kg.complementaryPiece s hs) := by
    intro s hs
    refine ⟨Set.disjoint_sdiff_right, ?_⟩
    exact Set.union_sdiff_cancel (kg.extends_piece s hs)
  obtain ⟨hst, -⟩ := infra_11_10_tb_fresh_stack a.g kg gV (fun t => (hgV t).symm) a.extra
    (fun s hs => kg.complementaryPiece s hs) a.hextra hpe
  have sig : ∀ {s t : Finset (Fin n)} (x : ((Gb.G a.V).vertex s).carrier)
      (y : ((Gb.G a.V).vertex t).carrier),
      (⟨s, kg.onVertex s x⟩ : Σ r, ((Gb.G V).vertex r).carrier) = ⟨t, kg.onVertex t y⟩ →
      (⟨s, x⟩ : Σ r, ((Gb.G a.V).vertex r).carrier) = ⟨t, y⟩ := by
    intro s t x y h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
    rw [(kg.onVertex s).injective (eq_of_heq h2)]
  have hpiece : ∀ (Z : W.Object μ hμ) s (hs : s ∈ L), #((Gb.G Z).piece s hs) = μ :=
    fun Z s hs => ((Gb.G Z).piece_card s hs).trans ((Gb.uniform μ hμ Z).2 s hs)
  refine ⟨V, SystemArrow.comp a.sf sk, gV, fun p => kg.onVertex _ (a.m p),
    W.comp _ _ a.hsf hsk, hgVp, ?_, ⟨⟨_, fun s hs => (hst s hs).1, fun s hs => (hst s hs).2,
      fun p => Or.inl ⟨_, a.hm_extra p (hdone ▸ Set.mem_univ _), rfl⟩⟩, fun p q hpq =>
      a.hm_inj p q (hdone ▸ Set.mem_univ _) (hdone ▸ Set.mem_univ _) (sig _ _ hpq)⟩, ?_⟩
  · -- root rich over X_∅ (aec.tex 4496)
    have he := (Gb.G X).admissible.empty_mem
    apply le_antisymm
    · exact (Cardinal.mk_le_mk_of_subset Set.sdiff_subset).trans (hpiece V ∅ he).le
    · calc μ = #(kg.complementaryPiece ∅ he) := (hkr ∅ he).symm
        _ ≤ #(gV.complementaryPiece ∅ he) := Cardinal.mk_le_mk_of_subset (by
          rintro y ⟨hy, hyn⟩
          refine ⟨hy, fun ⟨x, hx, hxy⟩ => hyn ⟨a.g.onVertex ∅ x, a.g.extends_piece ∅ he ⟨x, hx,
            rfl⟩, ?_⟩⟩
          rw [← hxy, hgV]
          rfl)
  · intro η c hc
    have hd := a.hdiag η (hdone ▸ Set.mem_univ _) c hc
    have hpres := W.diagram_preserved a.V V sk hsk
      (Sum.elim (fun i : ULift.{u} (Fin k) => (Gb.F a.V).toOccurrence
        (⟨labs i.down, hlabs i.down, a.m (η, i)⟩ : Coordinate (Gb.G a.V)))
        (fun j => a.sf.mapOcc (f j))) hlen hlen
    have heq : (fun t => (⟨(Sum.elim (fun i : ULift.{u} (Fin k) => (Gb.F a.V).toOccurrence
        (⟨labs i.down, hlabs i.down, a.m (η, i)⟩ : Coordinate (Gb.G a.V)))
        (fun j => a.sf.mapOcc (f j)) t).1, sk.onVertex _ (Sum.elim
        (fun i : ULift.{u} (Fin k) => (Gb.F a.V).toOccurrence
        (⟨labs i.down, hlabs i.down, a.m (η, i)⟩ : Coordinate (Gb.G a.V)))
        (fun j => a.sf.mapOcc (f j)) t).2⟩ : Occurrence K S (W.asSystem hμ V))) =
        Sum.elim (fun i : ULift.{u} (Fin k) => (Gb.F V).toOccurrence
          (⟨labs i.down, hlabs i.down, kg.onVertex _ (a.m (η, i))⟩ : Coordinate (Gb.G V)))
          (fun j => (SystemArrow.comp a.sf sk).mapOcc (f j)) := by
      funext t
      rcases t with i | j
      · exact infra_11_11_occ_map (Gb.F a.V) (Gb.F V) sk (fun t => kg.onVertex t) hag
          ⟨labs i.down, hlabs i.down, a.m (η, i)⟩
      · rfl
    rw [heq] at hpres
    exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hpres) hd

end
end AEC

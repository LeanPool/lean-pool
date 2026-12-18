/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPresentationF
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the presentation arrow `X → X_0` to a larger level
- excerpt: aec.tex 2942 "Extend X by a presentation arrow to a level-κ object X_0"; eventual.pdf
  p.30 (Definition 5.2(2)) "Substitution of positions along an order embedding induces an arrow,
  including when the source and target levels differ".
- proof: chart `X ≅ G(λ)` (all level-`λ` objects are isomorphic: the empty diagram), followed by
  the presentation arrow of the initial-segment embedding `λ ↪ κ` of the level orders.
- note: piece of `infra_78s_en_seed`; general-scheme counterpart of `infra_78_presentation_arrow`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **A presentation arrow to a larger level.** -/
theorem infra_78s_es_present {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) {μ κ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible) (hμκ : μ ≤ κ) (X : W.Object μ hμ) :
    ∃ (X0 : W.Object κ hκ) (ι0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hκ X0)),
      W.permitted (X := X) (Y := X0) ι0 := by
  classical
  obtain ⟨fs, ⟨N⟩⟩ := General.general_presentationData_F W hW
  have hμinf := W.eligible_infinite μ hμ
  have hJμ : #(lvlOrder μ) = μ := mk_lvlOrder hμinf
  have hJκ : #(lvlOrder κ) = κ := mk_lvlOrder (W.eligible_infinite κ hκ)
  have : Fact (IsPadded (lvlOrder μ)) := ⟨ret_padded _⟩
  have : Fact (IsPadded (lvlOrder κ)) := ⟨ret_padded _⟩
  have : Nonempty (lvlOrder μ) := mk_ne_zero_iff.mp (by rw [hJμ]; exact (aleph0_pos.trans_le
    hμinf).ne')
  have : Nonempty (lvlOrder κ) := mk_ne_zero_iff.mp (by
    rw [hJκ]; exact (aleph0_pos.trans_le (W.eligible_infinite κ hκ)).ne')
  let P := N.pres hμ (lvlOrder μ) hJμ
  have h0 : #PEmpty.{u + 1} < μ := by rw [mk_eq_zero]; exact aleph0_pos.trans_le hμinf
  -- "In a chart": all level-`λ` objects are isomorphic
  obtain ⟨φ, hφ, -⟩ := (W.diagram_iso X P _ _ h0).1 (W.diagram_empty X P)
  -- "use the presentation arrow" of `λ ↪ κ`
  let emb : lvlOrder μ ↪o lvlOrder κ :=
    (Ordinal.ToType.mk.symm.toOrderEmbedding.trans
      (OrderEmbedding.ofStrictMono (Set.inclusion (Set.Iio_subset_Iio
        (Cardinal.ord_le_ord.2 (max_le_max hμκ le_rfl)))) (fun _ _ h => h))).trans
      Ordinal.ToType.mk.toOrderEmbedding
  obtain ⟨arr, harr, -⟩ := N.arrow hμ hκ (lvlOrder μ) (lvlOrder κ) emb hJμ hJκ
  exact ⟨_, φ.comp arr, W.comp _ _ (W.structural_iso X P φ hφ) harr⟩

end
end AEC

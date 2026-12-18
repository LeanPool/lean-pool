/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.SplitLastAxis
public import LeanPool.AbstractElementaryCategoricity.Section12.StepOfShape
public import LeanPool.AbstractElementaryCategoricity.Section11.Results
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5Split

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:81-83
- step: (b1) the minus child: splitting off the last axis of X gives the pointed uniform lower
  layer X⁻, the pointed uniform upper layer Y⁻ and the layer arrow X⁻ → Y⁻, a step of shape Q whose
  complementary pieces are the upper pieces.
- excerpt: aec.tex 4682 "Split off the last axis k. The lower layer X⁻ and the upper layer Y⁻ form
  an arrow X⁻ → Y⁻ of G_L"; 4684 "The extension adds rank µ at a fixed upward closed Q ⊆ L and add
  no rank at the other labels. Call such a step a step of shape Q."; 4372 "put X_s = Z_s and Y_s =
  Z_{s∪{k}}".
- note: proved (Dec 15) from `infra_11_5_split` (Lemma 11.5 split); the complementary pieces are
  the upper pieces. Split (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_failing`
  (split into minus child, image witness, plus child, reindexing, failing lists and assembly); no
  hypothesis beyond `infra_12_3_up_failing`'s own.
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_3_fail_minus (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {m : ℕ}
    {L Q : Set (Finset (Fin m))} (hL : Admissible m L) (hQ : Q ⊆ L) (hup : UpwardClosed L Q) :
    ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ →
      ∀ (X : GeometricSystem K (m + 1) (extendFamily m L Q)) (PX : X.IsPointed D), X.UniformAt μ →
        ∃ (PXm : (X.lowerLayer hL).IsPointed D) (PXp : (X.upperLayer hL hQ).IsPointed D),
          (∀ t, PXm.copy t = PX.copy (castUp m t)) ∧ (∀ t, PXp.copy t = PX.copy (withLast m t)) ∧
          (X.lowerLayer hL).UniformAt μ ∧ (X.upperLayer hL hQ).UniformAt μ ∧
          ∃ g : GeometricArrow K (X.lowerLayer hL) (X.upperLayer hL hQ),
            (∀ s, g.onVertex s = X.layerMap hL hQ s) ∧ g.IsPointed PXm PXp ∧
            g.IsStepOfShape Q μ ∧ IsPieceExtension g (fun s hs => X.upperComplement s hs) := by
  obtain ⟨θ, hθ⟩ := infra_11_5_split K D hD hls0 hL
  refine ⟨θ, fun μ hμ X PX hX => ?_⟩
  obtain ⟨PXm, PXp, hcm, hcp, hXm, hXp, g, hg, hgp, hpe, hQc, hnQ⟩ := hθ μ hμ Q hQ hup X PX hX
  have e : ∀ s (hs : s ∈ L), g.complementaryPiece s hs = X.upperComplement s hs := by
    intro s hs
    obtain ⟨hd, hu⟩ := hpe s hs
    change (X.upperLayer hL hQ).piece s hs \ _ = _
    rw [← hu]
    exact Set.union_sdiff_cancel_left (Set.disjoint_iff.mp hd)
  refine ⟨PXm, PXp, hcm, hcp, hXm, hXp, g, hg, hgp, ⟨hQ, hup, fun s hs hq => ?_, fun s hs hq =>
    ?_⟩, hpe⟩
  · rw [GeometricArrow.complementaryRank, e s hs]
    exact hQc s hs hq
  · rw [GeometricArrow.complementaryRank, e s hs, hnQ s hs hq]
    simp

end
end AEC

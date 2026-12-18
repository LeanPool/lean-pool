/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83XYEmbedGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83XYStrongGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83XYNaturalGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83XYLamGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the inclusions X_H → Y_H → L_H on the values of the old template.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R}

/-- English (Lemma 8.3 proof, 3364-3368): "The evaluation and representation functions give both
directions of generation: X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H). Representation equalities
concern fixed finite tuples of terms and therefore hold in actual homogeneous samples. ... The
vertex LS witnesses prove X_H → Y_H → L_H componentwise strong over X_H → L_H." The any-scheme
form of `infra_83_XY_incl_transport`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`,
proved from the pieces (a) `infra_83_XY_embed_general`, (b) `infra_83_XY_strong_general`,
(c) `infra_83_XY_natural_general`, (d) `infra_83_XY_lam_general`.
interpretation: the transports are stated on every nonempty order (a template is defined on all
of them, Definition 5.2); they are term-defined, so the witness covers apply on any order.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the transports are stated together with
their defining relations (`IsXYι`, `IsXYlam`: 3364 "The evaluation and representation functions
give both directions of generation"), since the retraction, support and chart leaves of the
evaluation are statements about these term-defined maps, not about arbitrary ones. -/
theorem infra_83_XY_transport_general (Hc : Hulls83G SL) :
    ∃ XY : XYTrans83G Hc, IsXYι Hc XY.ι ∧ IsXYlam Hc XY.lam := by
  obtain ⟨ι, lam, hι, hlam⟩ := infra_83_XY_embed_general Hc
  obtain ⟨hsι, hsl⟩ := infra_83_XY_strong_general Hc ι lam hι hlam
  obtain ⟨heι, hel, hn⟩ := infra_83_XY_natural_general Hc ι lam hι hlam
  exact ⟨⟨ι, lam, hsι, hsl, heι, hel, hn, infra_83_XY_lam_general Hc ι lam hι hlam⟩, hι, hlam⟩

end Charts83G
end AEC

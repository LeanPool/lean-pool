/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83XYNaturalGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the composite X_H → Y_H → L_H is F of the inclusion J_H → J_H + W_H.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R}

/-- English (Lemma 8.3 proof, 3364-3368): "L_H = F(J_H + W_H) ... X_H → Y_H → L_H componentwise
strong over X_H → L_H": the composite of the transports is `F(inl)` (in the samples,
`Sample83G.overX`): at each finite level, `λ_k ∘ ι_k = F(inl)` in the witness sample.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_XY_transport_general`. -/
theorem infra_83_XY_lam_general (Hc : Hulls83G SL) (ι : XYιT Hc) (lam : XYlamT Hc)
    (hι : IsXYι Hc ι) (hlam : IsXYlam Hc lam) :
    ∀ (I : Type u) [LinearOrder I] [Nonempty I] v x,
      lam I v (ι I v x) =
        (W.template.onOrder (sumLexEmbedLeftIncl (Ch Hc 0 I) (Ch Hc 2 I))).onVertex v x := by
  obtain ⟨-, -, -, -, -, -, tot, -⟩ := xy_glued Hc
  intro I _ _ v x
  obtain ⟨y, hy⟩ := tot I v x
  rw [hι I v x y hy]
  obtain ⟨u, ρ, ρ', hR, rfl, rfl⟩ := relJZ_to Hc I v x y hy
  obtain ⟨θ0, θ1, h0, h1, hc⟩ := level_emb2 Hc u.val.card.pred
  obtain rfl := (h0.2.2.1 v ρ ρ' hR).symm
  rw [hlam I v _ _ (relZL_of Hc I v u _ _ (h1.2.1 v (θ0 v ρ))), hc, ← W.template.onOrder_comp,
    ← W.template.onOrder_comp]
  rfl

end Charts83G
end AEC

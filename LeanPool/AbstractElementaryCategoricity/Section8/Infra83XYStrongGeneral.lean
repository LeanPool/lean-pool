/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83XYEmbedGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the transports are strong.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R}

/-- English (Lemma 8.3 proof, 3368-3370): "The vertex LS witnesses prove X_H → Y_H → L_H
componentwise strong over X_H → L_H. ... Each witness model is an isomorphic copy of its sample
model, and the full component map is a directed union of these strong maps." The maps are the
glued ones of `xy_glued` (every point has a related image), whose finite levels are strong by
coherence over the strong sample maps `X → Y → L`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_XY_transport_general`. -/
theorem infra_83_XY_strong_general (Hc : Hulls83G SL) (ι : XYιT Hc) (lam : XYlamT Hc)
    (hι : IsXYι Hc ι) (hlam : IsXYlam Hc lam) :
    (∀ (I : Type u) [LinearOrder I] [Nonempty I] v, K.Strong (ι I v)) ∧
      ∀ (I : Type u) [LinearOrder I] [Nonempty I] v, K.Strong (lam I v) := by
  obtain ⟨ι', lam', hι', hlam', hs, hsl, tot, totl⟩ := xy_glued Hc
  refine ⟨fun I _ _ v => ?_, fun I _ _ v => ?_⟩
  · have e : ι I v = ι' I v := Language.Embedding.ext fun x => by
      obtain ⟨y, hy⟩ := tot I v x
      exact (hι I v x y hy).trans (hι' I v x y hy).symm
    rw [e]
    exact hs I v
  · have e : lam I v = lam' I v := Language.Embedding.ext fun y => by
      obtain ⟨w, hw⟩ := totl I v y
      exact (hlam I v y w hw).trans (hlam' I v y w hw).symm
    rw [e]
    exact hsl I v

end Charts83G
end AEC

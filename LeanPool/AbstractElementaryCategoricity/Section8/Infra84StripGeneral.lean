/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma84Route
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra67sStripEmbed

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:413-414
- step: Append a universal strip to H, retaining size ν, to obtain H'.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.4 proof, aec.tex 3407): "Append a universal strip to H, retaining size ν, to
obtain H'." -/
theorem infra_84_strip_general : Infra84Strip.{u} := by
  intro J _ _ ν hν hJ
  exact ⟨stripAppend J (RetFiber ν), inferInstance, stripAppend_nonempty J (RetFiber ν),
    stripInl J (RetFiber ν), stripAppend_card hν hJ⟩

end
end AEC

/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma84Layout
public import LeanPool.AbstractElementaryCategoricity.Section7.AllDominated
public import LeanPool.AbstractElementaryCategoricity.Section6.ApproximationSequence

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:428-429
- step: A bounded tuple of U, together with b, is isolated over A.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (aec.tex 3412): "each bounded tuple of U, together with b, is isolated over A".
The marked pair's `dominated` field is Definition 7.4: `tp(b, u / A)` is isolated relative to
`b`. The index order is `(b, u)`, the mark first. This is one isolated type, not the joint
type with a tuple of `A_{H'}`. -/
theorem infra_84_iso_over_A {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} (F : Infra84Frame W P)
    {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y)) (hu : #ι < F.ν) :
    IsRelativelyIsolated (uIdx := F.M.bIdx) (cIdx := ι)
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u)) (Equiv.refl (F.M.bIdx ⊕ ι)) :=
  F.M.dominated ι u (F.hM.symm ▸ hu)

end
end AEC

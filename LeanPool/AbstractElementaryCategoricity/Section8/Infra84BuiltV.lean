/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma84Layout

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:411-412
- step: Include the questioned tuple from C over A in a level-ν subobject V ≤ C.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (aec.tex 3407): "Given a questioned bounded tuple from C, include it over A in a
level-ν subobject V ≤ C." `iAV` then `jVC` is `A → C`, and every entry of the questioned
`C`-tuple is in the image of `jVC`. This is `infra_84_subobject_general`, not the joint-type
comparison. -/
theorem infra_84_built_V {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (hsub : Infra84Subobject W) (F : Infra84Frame W P) : Nonempty (Infra84Hull F) := by
  have hle : F.M.μ ≤ F.μ := F.hM.symm ▸ F.hνμ.le
  have hlt : #F.questC < F.ν := by
    refine lt_of_le_of_lt ?_ F.hquest
    exact le_add_self
  have hcard : #F.questC ≤ F.M.μ := (F.hM.symm ▸ hlt).le
  obtain ⟨V, i, j, hi, hj, hcomp, hcov⟩ :=
    hsub hle F.C F.M.X F.aC F.haC F.ZC hcard
  refine ⟨{
    V := V, iAV := i, hiAV := hi, jVC := j, hjVC := hj, hcomp := hcomp
    hcover := ?_
  }⟩
  intro a
  obtain ⟨y, hy⟩ := hcov a
  exact ⟨y, hy⟩

end
end AEC

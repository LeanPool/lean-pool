/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma84Route

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:448-460
- step: A witness of size at most k(σ) is a joint test of size < ν.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A joint test of size at most `k`, with `k < ν`, is a joint test of size `< ν`.
Closing `ν` under `k` (aec.tex 3417) keeps the witness inside the tests the lemma
quantifies. This is not Lemma 8.4. -/
theorem infra_84_thin_scheme_general {c k ν : Cardinal.{u}} (hle : c ≤ k) (hk : k < ν) :
    c < ν :=
  hle.trans_lt hk

end
end AEC

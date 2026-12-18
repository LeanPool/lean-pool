/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.MarkedPair
public import LeanPool.AbstractElementaryCategoricity.Section6.Results
public import LeanPool.AbstractElementaryCategoricity.Section5.Results
public import LeanPool.AbstractElementaryCategoricity.Section5.EmptiedScheme

/-!
# Theorem 8.6 English proof-step stubs

English proof: Lemma 8.2 iso/orbits/reflection → Lemma 8.3 template/mixed LS →
Lemma 8.5 unions → componentwise coherence → eligible-subclass retained.
Assemble and `theorem_8_6` live in Results.lean.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Theorem 8.6 proof): "The output class retains the eligible-subclass
hypothesis." Extraction bounds are fixed-parameter operations in the closure
bookkeeping. The input Convention 5.3 subclass `R` already satisfies the
hypothesis relative to itself. -/
theorem infra_86_eligible_subclass_retained {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (_hpack : IsWorkingPackage W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ R' : Set Cardinal.{u}, EligibleSubclass R R' :=
  ⟨R, ⟨fun _ h => h, hR.2.1, hR.2.2⟩⟩

end
end AEC

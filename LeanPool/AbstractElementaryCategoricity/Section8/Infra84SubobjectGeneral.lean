/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma84Route
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralIsolation
public import LeanPool.AbstractElementaryCategoricity.Section5.NamedWorkingScheme

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:411-412
- step: Include a questioned bounded tuple from C over A in a level-ν subobject V ≤ C.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.4 proof, aec.tex 3407): "Given a questioned bounded tuple from C, include it
over A in a level-ν subobject V ≤ C." -/
theorem infra_84_subobject_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) : Infra84Subobject W := by
  classical
  intro μ ν hμ hν hνμ C A f hf ι t hι
  have hinf : ℵ₀ ≤ ν := W.eligible_infinite ν hν
  let joint : Occurrence K S (W.asSystem hν A) ⊕ ι → Occurrence K S (W.asSystem hμ C) :=
    Sum.elim f.mapOcc t
  have hcard : #(Occurrence K S (W.asSystem hν A) ⊕ ι) ≤ ν := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact (add_le_add (General.cardOcc A) hι).trans (add_eq_self hinf).le
  obtain ⟨V, j, hj, hcov⟩ := hpack.2.1.downward hμ hν C
    (Occurrence K S (W.asSystem hν A) ⊕ ι) joint hνμ hcard
  have hr : ∀ a, ∃ b, f.mapOcc a = j.mapOcc b := by
    intro a
    obtain ⟨y, hy⟩ := hcov (Sum.inl a)
    exact ⟨y, hy⟩
  obtain ⟨i, hi, hic⟩ := General.factorImage f j hf hj hr
  refine ⟨V, i, j, hi, hj, hic, ?_⟩
  intro a
  obtain ⟨y, hy⟩ := hcov (Sum.inr a)
  exact ⟨y, hy⟩

end
end AEC

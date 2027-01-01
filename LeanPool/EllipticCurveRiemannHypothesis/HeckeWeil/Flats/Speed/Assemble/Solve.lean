/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Assemble.Representation
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Sort

/-!
# Small-height calls and signs by deterministic circuits
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

variable {n w : ℕ}

open scoped Classical in
/-- Verify payload by comparing the sorted source array with the target. -/
lemma valid_test (q : Query n w) :
    (called q).Valid ↔
      reorder (called q).dst (called q).dst = id ∧
      reorder (called q).dst (called q).src = (called q).tgt := by
  generalize called q = a
  unfold reorder
  constructor
  · rintro ⟨bij, payload⟩
    let σ := Equiv.ofBijective a.dst bij
    have h : a.dst ∘ σ.symm = id := funext σ.apply_symm_apply
    have e := Tuple.comp_sort_eq_comp_iff_monotone.mpr
      (show Monotone (a.dst ∘ σ.symm) by rw [h]; exact monotone_id)
    have d := e.symm.trans h
    refine ⟨d, funext fun i => ?_⟩
    exact (payload _).symm.trans (congrArg a.tgt (congrFun d i))
  · rintro ⟨d, p⟩
    constructor
    · exact (Function.Bijective.of_comp_iff _ (Tuple.sort a.dst).bijective).mp
        (by rw [d]; exact Function.bijective_id)
    · intro i
      obtain ⟨j, rfl⟩ := (Tuple.sort a.dst).surjective i
      exact (congrArg a.tgt (congrFun d j)).trans (congrFun p j).symm

open scoped Classical in
/-- The sign `1` if the called query satisfies the stated `reorder` identities on source,
destination and target, and `0` otherwise. -/
def evalSign (q : Query n w) : SignType :=
  let a := called q
  if reorder a.dst a.dst = id ∧ reorder a.dst a.src = a.tgt then 1 else 0

open scoped Classical in
lemma evalSign_cast (q : Query n w) : (evalSign q : ℚ) = valid q := by
  simp [valid, Call.eval, valid_test, evalSign, apply_ite (fun s : SignType => (s : ℚ))]

variable {c : Scale} (l : Level c)

open scoped Classical in
/-- Solve every call in a finish. Using `reorder`; the squared-log overhead
for sorting will be affordable at final height. -/
def settle (x : Finish l.n l.w (Fin l.calls)) : SignType :=
  x.1 * ∏ i, evalSign (x.2 i)

open scoped Classical in
lemma settle_cast (x : Finish l.n l.w (Fin l.calls)) :
    (settle l x : ℚ) = weight x := by
  simp only [settle, SignType.coe_mul, cast_sign_prod, evalSign_cast, weight]

open scoped Classical in
lemma settle_gates (short : l.d = c.s) : Gates (settle l) l.cost := by
  wire [settle, evalSign]
  oom

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

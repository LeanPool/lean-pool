/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Radar.Spray
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Basic

/-! # Cleared and mixed values -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Wind Set Filter
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {A : Problem ι}
variable {S : Scene} {a : Chart S ι} {B : Beacon A a} {g : B.Good} {C : B.Coast}

variable {K α : Type} [Field K]

open Mist
namespace Beacon
open scoped Pointwise

open scoped Classical in
lemma cleared {n : ℤ} (h : (n : ZMod 2) = 0) : High (Real.log 2) (n : Cp two) := by
  obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).mp h
  change n = (two.val:ℤ) * z at hz
  rw [hz,High,Int.cast_mul,Int.cast_natCast,norm_mul,cp_norm_p,cp_norm_int,
    Real.exp_neg,Real.exp_log (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one z)).trans_eq
    (by norm_num [two])

namespace Cabin

variable [Fintype A.Wire]

open scoped Classical in
/-- Binary identity lifts modulo log 2. -/
lemma mixed (P : Cabin C α) {M : Model.{1} S (Cp two)} (x : M.Symbol α) (j) :
    High (Real.log 2) (chord (B.joins j) (x.val ∘ P.pin) -
      (x.val (val ∘ P.air j) + ∑ k, x.val (val ∘ P.echo j k))) := by
  simp only [chord,Function.comp_apply,← map_mul,← map_sum,← map_add,← map_sub]
  refine High.value x (fun i => ?_)
  let z : ℤ := chord (B.joins j) (fun w => ((P.wire w i).val:ℤ)) -
    ((P.air j i).val + ∑ k, ((P.echo j k i).val : ℤ))
  have hz : (z : ZMod 2) = 0 := by
    unfold z chord
    push_cast
    simp [air,chord]
  convert cleared hz using 1
  simp [z,chord,pin,val]

end Cabin
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
